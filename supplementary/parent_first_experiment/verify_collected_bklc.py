"""Verify selected residuals with Magma or exact invariants of stored matrices."""
from bklc_range import MAX_LENGTH

import argparse
import json
from pathlib import Path
import shutil
import subprocess
from xml.etree import ElementTree as ET

from collect_bklc import CalculatorUnavailable, HERE, run_magma


def source_for(n, results):
    entries = ",".join(
        f"<{r['k']},{r['d']},{r['weight']},{r['message']},{r['score']},"
        f"{sum(1 << (j - 1) for j in r['deletion'])}>"
        for r in results
    )
    return f"""F := GF(2);
for entry in [{entries}] do
    k,d,w,msg,score,mask := Explode(entry);
    C, found := BestKnownLinearCode(F,{n},k); assert found;
    G := GeneratorMatrix(C);
    assert MinimumWeight(C) eq d;
    c := Vector(F,Intseq(mask,2,{n}));
    m := Vector(F,Intseq(msg,2,k));
    assert m*G eq c and Weight(c) eq w;
    keep := [j : j in [1..{n}] | IsZero(c[j])];
    R := LinearCode(Submatrix(G,[1..k],keep));
    started := Realtime();
    actual := MinimumWeight(R);
    assert Dimension(R) eq k-1;
    upper := BKLCUpperBound(F,{n}-w,k-1);
    assert score le actual and actual le upper;
    B, found := BestKnownLinearCode(F,{n}-w,k-1); assert found;
    same := IsEquivalent(R,B) select "yes" else "inc";
    printf "VERIFY %o %o %o %o %o %o\\n", {n}, k, actual, upper, same, Realtime(started);
end for;
"""


def verify_length(path, magma, batch):
    results = json.loads(path.read_text())
    pending = [row for row in results if row["status"] == "hit" and "equivalent" not in row]

    def verify(group):
        n = group[0]["n"]
        try:
            lines, version = run_magma(source_for(n, group), magma)
            values = [line.split() for line in lines if line.startswith("VERIFY ")]
            if any("error" in line.lower() for line in lines) or len(values) != len(group):
                raise ValueError("incomplete Magma verification")
            updates = {}
            for row, (_, length, k, distance, upper, same, elapsed) in zip(group, values, strict=True):
                distance, upper = int(distance), int(upper)
                if (int(length), int(k)) != (n, row["k"]) or same not in ("yes", "inc"):
                    raise ValueError("unexpected verification record")
                if not row["score"] <= distance <= upper or ("distance" in row and row["distance"] != distance):
                    raise ValueError("distance disagrees with local verification")
                updates[row["k"]] = dict(distance=distance, upper=upper,
                    residual=[n - row["weight"], row["k"] - 1, distance],
                    equivalent=(same == "yes"), magma_verify_elapsed=float(elapsed),
                    verification_version=version)
            for row in group:
                row.update(updates[row["k"]])
        except (OSError, ValueError, ET.ParseError, subprocess.SubprocessError) as error:
            if len(group) == 1:
                print(f"Verification deferred n={n} k={group[0]['k']}: {error}", flush=True)
                return 0
            middle = len(group) // 2
            return verify(group[:middle]) + verify(group[middle:])
        temporary = path.with_suffix(".tmp")
        temporary.write_text(json.dumps(results, separators=(",", ":")) + "\n")
        temporary.replace(path)
        return len(group)

    count = sum(verify(pending[j:j + batch]) for j in range(0, len(pending), batch))
    if pending:
        print(f"Length {results[0]['n']}: verified {count}/{len(pending)} pending residuals", flush=True)
    return count



def echelon(rows):
    basis = {}
    for row in rows:
        while row:
            pivot = (row & -row).bit_length() - 1
            if pivot not in basis:
                basis[pivot] = row
                break
            row ^= basis[pivot]
    pivots = sorted(basis)
    for j in reversed(pivots):
        for i in pivots:
            if i == j:
                break
            if basis[i] & (1 << j):
                basis[i] ^= basis[j]
    return basis


def weight_distribution(basis, n, use_dual):
    if use_dual:
        basis = [sum(1 << i for i, r in basis.items() if r & (1 << j)) | (1 << j)
                 for j in range(n) if j not in basis]
    else:
        basis = list(basis.values())
    counts = [1] + [0] * n
    word = 0
    for i in range(1, 1 << len(basis)):
        word ^= basis[(i & -i).bit_length() - 1]
        counts[word.bit_count()] += 1
    return counts


def verify_invariants(path, parents):
    results = json.loads(path.read_text())
    verified = 0
    for row in results:
        if row["status"] != "hit" or "equivalent" in row or "residual" not in row:
            continue
        length, dimension, _ = row["residual"]
        parent = parents.get((row["n"], row["k"]))
        target = parents.get((length, dimension))
        if not parent or not target or parent.get("unavailable") or target.get("unavailable"):
            continue
        keep = [j - 1 for j in range(1, row["n"] + 1) if j not in row["deletion"]]
        projected = echelon(
            (sum(((word >> j) & 1) << i for i, j in enumerate(keep)) for word in parent["rows"]),
        )
        representative = echelon(target["rows"])
        if len(projected) != len(representative) or len(projected) != dimension:
            raise ValueError(f"Incorrect dimension in comparison for {(row['n'], row['k'])}")
        if projected == representative:
            row.update(equivalent=True, equivalence_method="identical reduced row spaces")
        else:
            use_dual = length - dimension < dimension
            if min(dimension, length - dimension) > 20:
                continue
            actual = weight_distribution(projected, length, use_dual)
            reference = weight_distribution(representative, length, use_dual)
            if actual == reference:
                continue
            weight = next(i for i, (x, y) in enumerate(zip(actual, reference)) if x != y)
            row.update(equivalent=False,
                       equivalence_method="different dual weight spectra" if use_dual else "different weight spectra",
                       equivalence_witness={"weight": weight, "residual_count": actual[weight],
                                            "representative_count": reference[weight]})
        verified += 1
    if verified:
        temporary = path.with_suffix(".tmp")
        temporary.write_text(json.dumps(results, separators=(",", ":")) + "\n")
        temporary.replace(path)
        print(f"Length {results[0]['n']}: resolved {verified} equivalence comparisons", flush=True)
    return verified


def load_parent_bank(folder):
    return {(row["n"], row["k"]): row for path in folder.glob("n*.json")
            for row in json.loads(path.read_text())}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--start", type=int, default=1)
    parser.add_argument("--end", type=int, default=MAX_LENGTH)
    parser.add_argument("--batch", type=int, default=20)
    parser.add_argument("--results", type=Path, default=HERE / "bklc_scan")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--online", action="store_true")
    mode.add_argument("--local-invariants", action="store_true")
    parser.add_argument("--parents", type=Path, default=HERE / "bklc_parents")
    args = parser.parse_args()
    if not 1 <= args.start <= args.end <= MAX_LENGTH or args.batch < 1:
        parser.error("invalid range or batch size")
    parents = load_parent_bank(args.parents) if args.local_invariants else None
    magma = None if args.online or args.local_invariants else shutil.which("magma")
    if not magma and not (args.online or args.local_invariants):
        parser.error("Magma was not found. Install Magma or specify --online.")
    count = 0
    try:
        for n in range(args.start, args.end + 1):
            path = args.results / f"n{n:03}.json"
            if path.exists():
                if args.local_invariants:
                    count += verify_invariants(path, parents)
                else:
                    count += verify_length(path, magma, args.batch)
    except CalculatorUnavailable as error:
        print(f"Verification paused by the Magma calculator: {error}", flush=True)
        return 2
    print(f"Verified residuals this run: {count}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
