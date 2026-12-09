"""Build the coverage figure and result tables from a BKLC snapshot ZIP."""

import argparse
import csv
import hashlib
import io
from itertools import combinations
import json
from collections import Counter
from pathlib import Path
from zipfile import ZipFile

import matplotlib.pyplot as plt
from matplotlib.colors import BoundaryNorm, ListedColormap
from matplotlib.patches import Patch
import numpy as np

from verify_collected_bklc import echelon, load_parent_bank


def csv_rows(archive, filename):
    return list(csv.DictReader(io.StringIO(archive.read(filename).decode("utf-8-sig"))))


def coverage(status, optimal_parents, max_n, destination):
    labels = ["Optimal", "Other strict improvements", "Best recorded bound equals classical bound"]
    colors = ["#c61e32", "#91b4cb", "#dce0e3"]
    if "bounded-unresolved" in status.values():
        labels.append("Unresolved after bounded search")
        colors.append("#dfb879")
    cells = np.full((max_n - 1, max_n - 1), np.nan)
    outcome_colors = {"hit": 1, "no-improvement": 2,
                      "bounded-unresolved": 3}
    for (n, k), outcome in status.items():
        if k < 2:
            continue
        cells[k - 2, n - 2] = 0 if (n, k) in optimal_parents else outcome_colors[outcome]
    color_count = len(colors)
    fig, ax = plt.subplots(figsize=(6.8, 5.05), layout="constrained")
    ax.imshow(cells, origin="lower", extent=(1.5, max_n + .5, 1.5, max_n + .5),
              cmap=ListedColormap(colors), norm=BoundaryNorm(np.arange(color_count + 1) - .5, color_count),
              interpolation="nearest")
    ax.plot([1.5, max_n + .5, max_n + .5, 1.5],
            [1.5, 1.5, max_n + .5, 1.5], color="#717c85", linewidth=.5, clip_on=False)
    ticks = [2, *range(20, max_n + 1, 20)]
    ax.set(xticks=ticks, yticks=ticks, xlabel="Parent length $n$", ylabel="Parent dimension $k$")
    ax.spines[["top", "right"]].set_visible(False)
    ax.legend(handles=[Patch(facecolor=c, label=t) for t, c in zip(labels, colors)],
              loc="upper left", bbox_to_anchor=(.01, .99), frameon=False, fontsize=9)
    fig.savefig(destination)
    plt.close(fig)


def short_distance_improvements(data_dir, max_n, bounds):
    """Verify stored improvements of distance below the server search floor."""
    parents = load_parent_bank(data_dir / "bklc_parents")
    improvements = {}
    for key, row in load_parent_bank(data_dir / "bklc_scan").items():
        if key[0] > max_n or row["status"] != "hit" or row.get("distance", 3) >= 3:
            continue
        n, k = key
        N, K, distance = row["residual"]
        parent = parents[key]
        removed = {j - 1 for j in row["deletion"]}
        keep = [j for j in range(n) if j not in removed]
        assert len(removed) == row["weight"] and (N, K) == (len(keep), k - 1)
        assert row["d"] == parent["d"] and distance > row["classical"] == parent["d"] - len(removed) // 2
        deletion_word = 0
        for i, word in enumerate(parent["rows"]):
            if row["message"] & (1 << i):
                deletion_word ^= word
        assert deletion_word == sum(1 << j for j in removed)
        basis = echelon(
            sum(((word >> j) & 1) << i for i, j in enumerate(keep))
            for word in parent["rows"]
        )
        assert len(basis) == K
        assert any(g.bit_count() % 2 for g in basis.values()), "Expected an odd-weight residual word"
        # The unit-vector syndromes detect all codewords of weight one or two.
        syndromes = [basis[j] ^ (1 << j) if j in basis else 1 << j for j in range(N)]
        actual_distance = 1 if 0 in syndromes else 2 if len(set(syndromes)) < N else 3
        assert distance == actual_distance <= bounds[N, K][1]
        improvements[key] = distance == bounds[N, K][1]
    return improvements


def dual_weight_counts(basis, length):
    words = [0]
    for j in range(length):
        if j not in basis:
            row = (1 << j) | sum(1 << i for i, g in basis.items() if g >> j & 1)
            words += [x ^ row for x in words]
    return Counter(x.bit_count() for x in words)


def verified_witnesses(path, parents, bounds, unresolved):
    improved, optimal, inequivalent = set(), [], []
    for record in json.loads(path.read_text()):
        n, k, d = (record[key] for key in ("n", "k", "d"))
        assert (n, k) in unresolved and (n, k) not in improved
        parent = parents[n, k]
        message = record["message"]
        assert parent["d"] == d and 0 < message < 1 << k
        deletion = 0
        for i, row in enumerate(parent["rows"]):
            if message >> i & 1:
                deletion ^= row
        assert record["deletion"] == [j+1 for j in range(n) if deletion >> j & 1]
        keep = [j for j in range(n) if not (deletion >> j & 1)]
        w = deletion.bit_count()
        N, K, distance = residual = tuple(record["residual"])
        assert (N, K) == (len(keep), k-1) and w < 2*d and distance in (3, 4)
        basis = echelon(sum(((g >> j) & 1) << i for i, j in enumerate(keep))
                        for g in parent["rows"])
        assert len(basis) == K
        synd = [(1 << j) ^ basis.get(j, 0) for j in range(N)]
        singles = set(synd)
        assert 0 not in singles and len(singles) == N
        if distance == 4:
            assert all((a ^ b) not in singles for a, b in combinations(synd, 2))
        support = record["minimum_word_parent_coordinates"]
        assert len(support) == len(set(support)) == distance
        syndrome = 0
        for j in support:
            syndrome ^= synd[keep.index(j-1)]
        assert syndrome == 0
        h = 2 if all(g.bit_count() % 2 == 0 for g in basis.values()) else 1
        classical = h * ((2*d - w + 2*h-1) // (2*h))
        assert distance > 2*((2*d-w+3)//4) and distance <= bounds[N, K][1]
        improved.add((n, k))
        if distance == bounds[N, K][1]:
            row = ((n, k, d), w, classical, residual)
            optimal.append(row)
            reference = echelon(parents[N, K]["rows"])
            if dual_weight_counts(basis, N) != dual_weight_counts(reference, N):
                inequivalent.append(row)
    return improved, optimal, inequivalent


def print_table(path, optimal):
    lines = [
        r"\begingroup\small",
        r"\renewcommand{\arraystretch}{1.08}",
        r"\begin{longtable}{@{\extracolsep{\fill}}rlrrlrc@{}}",
        r"\caption{Optimal residuals with $d_R\ge3$, ordered by parent length and dimension. Each is inequivalent to the code in the BKLC database at $(N,K)$.}\label{tab:first-optimal}\\",
        r"\toprule",
        r"No. & Parent $[n,k,d]$ & $w$ & $d_{\rm cl}$ & Residual $[N,K,d_R]$ & $d_{\rm opt}$ & Equivalent\\\midrule",
        r"\endfirsthead",
        r"\multicolumn{7}{l}{\textbf{Table~\ref{tab:first-optimal} (continued)}}\\",
        r"\toprule",
        r"No. & Parent $[n,k,d]$ & $w$ & $d_{\rm cl}$ & Residual $[N,K,d_R]$ & $d_{\rm opt}$ & Equivalent\\\midrule",
        r"\endhead",
        r"\bottomrule\endfoot",
    ]
    for number, (parent, weight, classical, residual) in enumerate(optimal, 1):
        triples = [",".join(map(str, entry)) for entry in (parent, residual)]
        lines.append(fr"{number} & $[{triples[0]}]$ & {weight} & {classical} & $[{triples[1]}]$ & {residual[2]} & Ineq \\")
    lines.append(r"\end{longtable}\endgroup")
    path.write_text("\n".join(lines), encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("snapshot", type=Path)
    parser.add_argument("--output", type=Path, default=Path(__file__).resolve().parents[2])
    parser.add_argument("--figure-only", action="store_true", help="update the figure and its counts without rebuilding the equivalence table")
    parser.add_argument("--bounded-report", type=Path,
                        help="classify remaining cells using the matching final server report")
    parser.add_argument("--witnesses", type=Path, help="verified deletions for bounded-search cases")
    args = parser.parse_args()
    if args.witnesses and not args.bounded_report:
        parser.error("--witnesses requires the matching --bounded-report")
    with ZipFile(args.snapshot) as archive:
        for line in archive.read("manifest.sha256").decode().splitlines():
            checksum, entry = line.split(maxsplit=1)
            assert hashlib.sha256(archive.read(entry)).hexdigest() == checksum, entry
        summary = json.loads(archive.read("summary.json"))
        completed = csv_rows(archive, "completed_results.csv")
        hits = csv_rows(archive, "improvements.csv")
        progress = csv_rows(archive, "progress_by_length.csv")
        bounds = {(n, k): (lo, hi) for n, k, lo, hi in json.loads(
            archive.read("source_reference/grassl_binary_bounds.json"))["bounds"]}

    max_n = summary["max_n"]
    status = {(int(r["n"]), int(r["k"])): r["status"] for r in completed}
    assert len(status) == len(completed) == summary["resolved"]
    assert all(1 <= k <= n <= max_n for n, k in status)
    assert max_n * (max_n + 1) // 2 - len(status) == summary["unresolved"]
    assert {key: count for key, count in Counter(status.values()).items()} == {
        key: value for key, value in summary["statuses"].items() if key != "deferred"
    }
    assert hits == [r for r in completed if r["status"] == "hit"]
    assert len(hits) == summary["improvements"]
    per_length = {int(r["n"]): r for r in progress}
    assert set(per_length) == set(range(1, max_n + 1))
    for n, row in per_length.items():
        tally = Counter(status.get((n, k), "deferred") for k in range(1, n + 1))
        assert [int(row[k]) for k in ("improvements", "no_improvement", "dimension_zero", "remaining")] == [
            tally[k] for k in ("hit", "no-improvement", "dimension-zero-residual", "deferred")]
        assert int(row["total"]) == n and int(row["resolved"]) == n - tally["deferred"]

    if args.bounded_report:
        report = json.loads(args.bounded_report.read_text())
        if report["campaign_status"] not in {"complete", "needs_algorithm_or_more_resources"}:
            raise ValueError("The bounded search has no terminal campaign state")
        if report["archive"]["sha256"] != hashlib.sha256(args.snapshot.read_bytes()).hexdigest():
            raise ValueError("The bounded report belongs to a different snapshot")
        unresolved = {(row["n"], row["k"]) for row in report["unresolved"]}
        grid = {(n, k) for n in range(1, max_n + 1) for k in range(1, n + 1)}
        if (report["resolved"] != len(status) or len(unresolved) != len(report["unresolved"])
                or unresolved != grid - status.keys()):
            raise ValueError("The report does not account for each remaining parent pair")
        status.update(dict.fromkeys(unresolved, "bounded-unresolved"))

    optimal, gains, other = [], Counter(), Counter()
    for row in hits:
        parent = tuple(int(row[key]) for key in ("n", "k", "d"))
        weight, classical, distance = (int(row[key]) for key in ("weight", "classical", "distance"))
        N, K, d = residual = tuple(json.loads(row["residual"]))
        lo, hi = bounds[N, K]
        assert (N, K, d) == (parent[0] - weight, parent[1] - 1, distance)
        assert weight == len(json.loads(row["deletion"])) and d >= max(3, classical + 1)
        assert d <= hi <= int(row["upper"])
        gains[d - classical] += 1
        if d == hi:
            optimal.append((parent, weight, classical, residual))
        else:
            other["below known lower bound" if d < lo else "optimality unsettled"] += 1
    optimal.sort()

    short = short_distance_improvements(Path(__file__).parent, max_n, bounds)
    extra_optimal, extra_inequivalent = [], []
    if args.witnesses:
        extra, extra_optimal, extra_inequivalent = verified_witnesses(
            args.witnesses, load_parent_bank(Path(__file__).parent / "bklc_parents"), bounds, unresolved)
        status.update(dict.fromkeys(extra, "hit"))
    bounded_unresolved = sum(value == "bounded-unresolved" for value in status.values())
    status.update(dict.fromkeys(short, "hit"))
    optimal_parents = {row[0][:2] for row in optimal} | {key for key, is_optimal in short.items() if is_optimal}
    optimal_parents.update(parent[:2] for parent, *_ in extra_optimal)
    improved_count = sum(outcome == "hit" for outcome in status.values())

    def write_figure():
        coverage(status, optimal_parents, max_n, args.output / "bklc_scan_coverage.pdf")
        counts_path = args.output / "supplementary/parent_first_experiment/bklc_n100_figure_counts.tex"
        counts_path.write_text(
            fr"\newcommand{{\BklcImprovementCount}}{{{improved_count:,}}}" + "\n"
            + fr"\newcommand{{\BklcOptimalCount}}{{{len(optimal_parents):,}}}" + "\n"
            + fr"\newcommand{{\BklcResolvedCount}}{{{summary['resolved']:,}}}" + "\n"
            + fr"\newcommand{{\BklcBoundedUnresolvedCount}}{{{bounded_unresolved}}}" + "\n"
            + fr"\newcommand{{\BklcRemainingCount}}{{{summary['unresolved']:,}}}" + "\n",
            encoding="utf-8",
        )
        print(f"Figure counts: {improved_count} improvements, {len(optimal_parents)} optimal")

    if args.figure_only:
        write_figure()
        return

    checks_path = Path(__file__).with_name("bklc_n100_magma_equivalence.json")
    checks = json.loads(checks_path.read_text())
    if checks["snapshot_sha256"] != hashlib.sha256(args.snapshot.read_bytes()).hexdigest():
        raise ValueError("Magma comparison results belong to a different snapshot")
    equivalent = checks["equivalent_by_parent"]
    keys = {f"{n},{k}" for (n, k, _), *_ in optimal}
    if set(equivalent) != keys or any(type(v) is not bool for v in equivalent.values()):
        raise ValueError("Incomplete Magma comparisons for the optimal residuals")
    inequivalent = [row for row in optimal if row[-1][2] >= 3
                    and not equivalent[f"{row[0][0]},{row[0][1]}"]]
    inequivalent = sorted(inequivalent + extra_inequivalent)
    write_figure()
    print_table(args.output / "supplementary/parent_first_experiment/bklc_n100_paper_tables.tex",
                inequivalent)
    counts_path = args.output / "supplementary/parent_first_experiment/bklc_n100_table_counts.tex"
    counts_path.write_text(
        fr"\newcommand{{\BklcIneqCount}}{{{len(inequivalent):,}}}" + "\n"
        + fr"\newcommand{{\BklcIneqTriples}}{{{len({row[-1] for row in inequivalent}):,}}}" + "\n",
        encoding="utf-8",
    )
    print("Gain counts:", dict(sorted(gains.items())), "Other comparisons:", dict(other))
    print("Optimal outputs:", len(optimal), "Distinct triples:", len({row[-1] for row in optimal}))


if __name__ == "__main__":
    main()
