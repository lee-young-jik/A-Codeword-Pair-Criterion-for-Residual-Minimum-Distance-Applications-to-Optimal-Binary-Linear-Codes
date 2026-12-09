"""Rebuild the binary residual generator catalog from the survey witnesses."""
import json
import re
from pathlib import Path
from zipfile import ZipFile

from verify_collected_bklc import echelon, load_parent_bank

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def export():
    parents = load_parent_bank(HERE / "bklc_parents")
    short = load_parent_bank(HERE / "bklc_scan")
    records = {key: row for key, row in short.items()
               if key[0] <= 100 and row["status"] == "hit" and row.get("distance", 3) < 3}
    with ZipFile(ROOT / "bklc-n100-completed-20261208-132851.zip") as archive:
        for line in archive.read("improvements.jsonl").splitlines():
            row = json.loads(line)
            records[row["n"], row["k"]] = row
    for row in json.loads((HERE / "bklc_n100_additional_improvement_witnesses.json").read_text()):
        key = row["n"], row["k"]
        assert key not in records
        records[key] = row

    table = {}
    for line in (HERE / "bklc_n100_paper_tables.tex").read_text().splitlines():
        if re.match(r"^\d+ &", line):
            index, n, k, d, weight, classical, N, K, distance, upper = map(int, re.findall(r"\d+", line))
            table[n, k] = (index, d, weight, [N, K, distance])
    assert table.keys() <= records.keys()
    for (n, k), row in sorted(records.items()):
        p = parents[n, k]
        cut = set(row["deletion"])
        word = 0
        for i, g in enumerate(p["rows"]):
            if row["message"] >> i & 1:
                word ^= g
        assert sorted(cut) == [j+1 for j in range(n) if word >> j & 1]
        keep = [j for j in range(n) if j+1 not in cut]
        basis = echelon(sum(((g >> j) & 1) << i for i, j in enumerate(keep)) for g in p["rows"])
        N, K, distance = row["residual"]
        assert (N, K) == (len(keep), len(basis)) and K == k-1
        index = None
        if (n,k) in table:
            index, d, w, params = table[n,k]
            assert (d,w,params) == (p["d"],len(cut),row["residual"])
        yield dict(parent=[n,k,p["d"]], deleted=sorted(cut), output=row["residual"],
                   table1_row=index, generator=[format(basis[i], f"0{N}b")[::-1] for i in sorted(basis)])


if __name__ == "__main__":
    rows = list(export())
    out = ROOT / "codes" / "residuals.jsonl"
    out.parent.mkdir(exist_ok=True)
    out.write_text("".join(json.dumps(r,separators=(",",":"))+"\n" for r in rows))
    listed = sorted((r for r in rows if r["table1_row"]), key=lambda r: r["table1_row"])
    assert [r["table1_row"] for r in listed] == list(range(1,len(listed)+1))
    (out.parent / "table1.jsonl").write_text("".join(json.dumps(r,separators=(",",":"))+"\n" for r in listed))
    examples = []
    parents = load_parent_bank(HERE / "bklc_parents")
    for n,k,msg,expected in [(30,12,1,3), (30,12,31,4), (143,16,65535,23)]:
        p = parents[n,k]
        cut = 0
        for i,g in enumerate(p["rows"]):
            if msg >> i & 1:
                cut ^= g
        kept = [j for j in range(n) if not (cut >> j & 1)]
        basis = echelon(sum(((g >> j) & 1) << i for i,j in enumerate(kept)) for g in p["rows"])
        words = [0]
        for g in basis.values():
            words += [w ^ g for w in words]
        assert len(basis) == k-1 and min(w.bit_count() for w in words[1:]) == expected
        N = len(kept)
        examples.append(dict(parent=[n,k,p["d"]], message=msg, deleted=[j+1 for j in range(n) if cut >> j & 1],
                             output=[N,k-1,expected], generator=[format(basis[i],f"0{N}b")[::-1] for i in sorted(basis)]))
    (out.parent / "examples.json").write_text(json.dumps(examples,indent=2)+"\n")
    print(len(rows), "residual generators;", sum(r["table1_row"] is not None for r in rows), "table rows")
