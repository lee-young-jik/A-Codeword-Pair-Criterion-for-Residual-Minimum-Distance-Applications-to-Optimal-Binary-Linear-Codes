"""Collect binary Magma BKLC generators, distances, and target upper bounds."""
from bklc_bounds import load_grassl_bounds
from bklc_range import MAX_LENGTH

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
from pathlib import Path
import shutil
import subprocess
import time
from threading import Lock
from urllib.error import HTTPError
from urllib.parse import urlencode
from urllib.request import urlopen
from xml.etree import ElementTree as ET

HERE = Path(__file__).resolve().parent
CALCULATOR = "https://magma.maths.usyd.edu.au/xml/calculator.xml"
ROW_ALPHABET = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz+-"
ONLINE_REQUEST_LOCK = Lock()
online_next_request = 0.0


class CalculatorUnavailable(RuntimeError):
    pass


def program(n, first, last, compact=False, exact_distance=True, systematic=False, include_bounds=True):
    if compact:
        alphabet = f'alphabet := "{ROW_ALPHABET}";'
        row_output = ('print "H", Join([alphabet[i+1] : i in '
                      'Intseq(Seqint([Integers()!x : x in Eltseq(r)],2),64)],"");')
    else:
        alphabet = ""
        row_output = 'print "G", Seqint([Integers()!x : x in Eltseq(r)],2);'
    rows_output = f"""for r in Rows(GeneratorMatrix(C)) do
            {row_output}
        end for;"""
    if compact and systematic:
        rows_output = f"""G := GeneratorMatrix(C);
        columnMasks := [Seqint([Integers()!G[i,j] : i in [1..k]],2) : j in [1..{n}]];
        pivots := [Index(columnMasks, 2^(i-1)) : i in [1..k]];
        if 0 in pivots then
            {rows_output}
        else
            free := [j : j in [1..{n}] | j notin Seqset(pivots)];
            for start in [1..k by 24] do
                block := pivots[start..Min(k,start+23)];
                print "I", Join([alphabet[((j-1) mod 64)+1] cat
                                 alphabet[((j-1) div 64)+1] : j in block],"");
            end for;
            checksum := 0;
            for r in Rows(G) do
                packed := IsEmpty(free) select 0 else Seqint([Integers()!r[j] : j in free],2);
                print "S", (packed eq 0 select "0" else Join([alphabet[i+1] : i in Intseq(packed,64)],""));
                checksum := (65537 * checksum + Seqint([Integers()!x : x in Eltseq(r)],2)) mod 2147483647;
            end for;
            print "C", checksum;
        end if;"""
    distance = "MinimumWeight(C)" if exact_distance else f"BKLCLowerBound(F,{n},k)"
    bounds_output = f"""if k gt 1 then
            for w in [d..Min(2*d-1,{n}-k+1)] do
                print "U", w, BKLCUpperBound(F,{n}-w,k-1);
            end for;
        end if;""" if include_bounds else ""
    return f"""F := GF(2);
{alphabet}
for k in [{first}..{last}] do
    C, found := BestKnownLinearCode(F,{n},k);
    if found then
        d := {distance};
        print "P", {n}, k, d;
        {rows_output}
        {bounds_output}
    else
        print "UNAVAILABLE", {n}, k;
    end if;
    print "END", {n}, k;
end for;
"""


def run_magma(source, magma):
    if magma:
        result = subprocess.run(
            [magma, "-b"], input=source, text=True, capture_output=True, check=True, timeout=120
        )
        return result.stdout.splitlines(), "local"
    data = urlencode({"input": source}).encode()
    global online_next_request
    with ONLINE_REQUEST_LOCK:
        time.sleep(max(0, online_next_request - time.monotonic()))
        online_next_request = time.monotonic() + 3.5
        try:
            with urlopen(CALCULATOR, data, timeout=66) as response:
                root = ET.fromstring(response.read())
        except HTTPError as error:
            if error.code == 429:
                raise CalculatorUnavailable(str(error)) from error
            raise
        unavailable = root.findtext("./offline")
        if unavailable:
            raise CalculatorUnavailable(unavailable)
    return [entry.text or "" for entry in root.findall("./results/line")], root.findtext("./headers/version")


def parse(lines, n, first, last, known_bounds=None):
    records = {}
    active = None
    pivots, free, checksum = [], None, None
    for line in lines:
        tokens = line.split()
        if not tokens:
            continue
        tag, *fields = tokens
        if tag == "P":
            length, k, d = map(int, fields)
            if active or length != n or not 1 <= d <= n:
                raise ValueError(f"Unexpected parent header {line}")
            active = dict(n=n, k=k, d=d, rows=[], upper={})
            pivots, free, checksum = [], None, None
        elif tag == "UNAVAILABLE":
            length, k = map(int, fields)
            if active or length != n:
                raise ValueError(f"Unexpected unavailable parent {line}")
            active = dict(n=n, k=k, unavailable=True)
        elif tag == "I" and active:
            if active["rows"] or len(fields) != 1 or len(fields[0]) % 2:
                raise ValueError(f"Invalid identity columns {line}")
            digits = [ROW_ALPHABET.index(letter) for letter in fields[0]]
            pivots.extend(lo + 64 * hi for lo, hi in zip(digits[::2], digits[1::2]))
        elif tag in ("G", "H", "S") and active:
            if len(fields) != 1 or (tag != "S" and pivots):
                raise ValueError(f"Invalid generator encoding {line}")
            encoded = fields[0]
            row = int(encoded) if tag == "G" else sum(
                ROW_ALPHABET.index(letter) << (6 * i) for i, letter in enumerate(encoded)
            )
            if tag == "S":
                if free is None:
                    k = active["k"]
                    if len(pivots) != k or len(set(pivots)) != k or not all(0 <= j < n for j in pivots):
                        raise ValueError(f"Invalid identity columns for {(n, k)}")
                    positions = set(pivots)
                    free = [j for j in range(n) if j not in positions]
                i = len(active["rows"])
                if i >= len(pivots) or row >= 1 << len(free):
                    raise ValueError(f"Invalid systematic row {line}")
                row = (1 << pivots[i]) | sum(((row >> bit) & 1) << j for bit, j in enumerate(free))
            if not 0 < row < 1 << n:
                raise ValueError(f"Invalid generator row {line}")
            active["rows"].append(row)
        elif tag == "C" and active:
            checksum = int(fields[0])
        elif tag == "U" and active:
            w, upper = map(int, fields)
            active["upper"][str(w)] = upper
        elif tag == "END" and active:
            length, k = map(int, fields)
            if length != n or k != active["k"] or k in records:
                raise ValueError(f"Unexpected end marker {line}")
            if not active.get("unavailable"):
                d = active["d"]
                expected = {str(w) for w in range(d, min(2 * d - 1, n - k + 1) + 1)} if k > 1 else set()
                if expected and not active["upper"] and known_bounds:
                    active["upper"] = {w: known_bounds[n - int(w), k - 1][1] for w in sorted(expected, key=int)}
                    active["upper_source"] = "Grassl CodeTables"
                if len(active["rows"]) != k or active["upper"].keys() != expected:
                    raise ValueError(f"Incomplete generator or upper bounds for {(n, k)}")
                if pivots:
                    rolling = 0
                    for row in active["rows"]:
                        rolling = (65537 * rolling + row) % 2147483647
                    if rolling != checksum:
                        raise ValueError(f"Generator checksum mismatch for {(n, k)}")
            records[k] = active
            active = None
        elif "error" in line.lower():
            raise ValueError(line)
    if active or records.keys() != set(range(first, last + 1)):
        raise ValueError(f"Missing parent records for {(n, first, last)}")
    return records


def griesmer_upper(n, k):
    low, high = 1, n - k + 1
    while low < high:
        d = (low + high + 1) // 2
        required = sum((d + (1 << j) - 1) >> j for j in range(k))
        if required <= n:
            low = d
        else:
            high = d - 1
    return low


def import_archive(output, start, end):
    patterns = (
        "fresh_grid_*.xml",
        "expanded/parents_*.xml",
        "strict_extension/parents_*.xml",
        "open_targets/fresh_parents_*.xml",
    )
    grouped = {}
    for pattern in patterns:
        for log in sorted(HERE.glob(pattern)):
            root = ET.parse(log).getroot()
            version = root.findtext("./headers/version")
            records = []
            for element in root.findall("./results/line"):
                line = element.text or ""
                if line.startswith("PARENT "):
                    records.append((list(map(int, line.split()[1:])), []))
                elif records and line.startswith("ROW "):
                    records[-1][1].append(line[4:].rstrip(chr(92)))
                elif records and line and set(line.rstrip(chr(92))) <= {"0", "1"}:
                    records[-1][1][-1] += line.rstrip(chr(92))
            for (n, k, d), rows in records:
                if not start <= n <= end or len(rows) != k or any(len(row) != n for row in rows):
                    continue
                index = grouped.setdefault(n, {})
                row = dict(n=n, k=k, d=d, rows=[int(bits[::-1], 2) for bits in rows],
                           source=str(log.relative_to(HERE)), magma_version=version)
                row["upper"] = {str(w): griesmer_upper(n - w, k - 1)
                                for w in range(d, min(2*d-1, n-k+1)+1)} if k > 1 else {}
                row["upper_source"] = "Griesmer"
                index.setdefault(k, row)
    added = 0
    for n, archive in grouped.items():
        path = output / f"n{n:03}.json"
        records = {row["k"]: row for row in json.loads(path.read_text())} if path.exists() else {}
        additions = archive.keys() - records.keys()
        if additions:
            records.update((k, archive[k]) for k in additions)
            temporary = path.with_suffix(".tmp")
            temporary.write_text(json.dumps([records[k] for k in sorted(records)], separators=(",", ":")) + "\n")
            temporary.replace(path)
            added += len(additions)
    print(f"Imported {added} distinct parent generators from saved Magma logs.", flush=True)


def collect_length(n, output, magma, batch):
    path = output / f"n{n:03}.json"
    records = {row["k"]: row for row in json.loads(path.read_text())} if path.exists() else {}

    def fetch(first, last):
        missing = [k for k in range(first, last + 1) if k not in records]
        if not missing:
            return
        first, last = missing[0], missing[-1]
        try:
            started = time.perf_counter()
            lines, version = run_magma(program(n, first, last), magma)
            received = parse(lines, n, first, last)
            elapsed = time.perf_counter() - started
        except (OSError, ValueError, ET.ParseError, subprocess.SubprocessError) as error:
            if first == last:
                print(f"Collection deferred n={n} k={first}: {error}", flush=True)
                return
            middle = (first + last) // 2
            fetch(first, middle)
            fetch(middle + 1, last)
            return
        for row in received.values():
            row["magma_version"] = version
        records.update(received)
        temporary = path.with_suffix(".tmp")
        temporary.write_text(json.dumps([records[k] for k in sorted(records)], separators=(",", ":")) + "\n")
        temporary.replace(path)
        print(f"Collected n={n} k={first}–{last}, {elapsed:.2f}s", flush=True)

    for first in range(1, n + 1, batch):
        fetch(first, min(n, first + batch - 1))
    print(f"Length {n}: {len(records)}/{n} BKLC queries recorded", flush=True)
    return len(records)



def collect_grid(start, end, output, on_length, budget=22000, exact_distance=True):
    """Collect compact multi-length packets and checkpoint every complete batch."""
    records = {}
    for n in range(start, end + 1):
        path = output / f"n{n:03}.json"
        records[n] = {row["k"]: row for row in json.loads(path.read_text())} if path.exists() else {}

    use_systematic = True
    known_bounds = load_grassl_bounds()

    def query(packet):
        nonlocal use_systematic
        systematic_packet = use_systematic and packet[-1][0] > 100
        started = time.perf_counter()
        job = []
        first = last = packet[0]
        for n, k in packet[1:]:
            if n == last[0] and k == last[1] + 1:
                last = n, k
            else:
                job.append(program(first[0], first[1], last[1], compact=True, exact_distance=exact_distance,
                                   systematic=systematic_packet and first[0] > 100, include_bounds=not known_bounds))
                first = last = n, k
        job.append(program(first[0], first[1], last[1], compact=True, exact_distance=exact_distance,
                                   systematic=systematic_packet and first[0] > 100, include_bounds=not known_bounds))
        source = "\n".join(job)
        try:
            lines, version = run_magma(source, None)
        except (OSError, ET.ParseError) as error:
            if len(packet) == 1:
                print(f"Collection deferred n={first[0]} k={first[1]}: {error}", flush=True)
                return
            lines, version = [], None
        wanted = set(packet)
        fresh = {}
        block = []
        for line in lines:
            fields = line.split()
            if not fields:
                continue
            tag = fields[0]
            if tag in ("P", "UNAVAILABLE"):
                block = [line]
            elif block and tag in ("G", "H", "I", "S", "C", "U", "END"):
                block.append(line)
                if tag == "END":
                    if len(fields) != 3 or not all(v.isdecimal() for v in fields[1:]):
                        block = []
                        continue
                    n, k = map(int, fields[1:])
                    if (n, k) in wanted:
                        try:
                            row = parse(block, n, k, k, known_bounds)[k]
                        except ValueError:
                            pass
                        else:
                            row["magma_version"] = version
                            if not exact_distance and not row.get("unavailable"):
                                row["distance_source"] = "BKLC lower bound, pending exact confirmation"
                            fresh[n, k] = row
                    block = []
        affected = sorted({n for n, _ in fresh})
        for (n, k), row in fresh.items():
            records[n][k] = row
        for n in affected:
            path = output / f"n{n:03}.json"
            temporary = path.with_suffix(".tmp")
            temporary.write_text(json.dumps([records[n][k] for k in sorted(records[n])],
                                            separators=(",", ":")) + "\n")
            temporary.replace(path)
            if len(records[n]) == n:
                on_length(n)
        print(f"Collected {len(fresh)}/{len(packet)} queries across n={packet[0][0]}–{packet[-1][0]} "
              f"in {time.perf_counter() - started:.2f}s", flush=True)
        missing = [key for key in packet if key not in fresh]
        if not missing:
            return
        if fresh:
            query(missing)
        elif systematic_packet and lines:
            print("Systematic transport returned no complete records. Retrying the original transport.", flush=True)
            use_systematic = False
            query(missing)
        elif len(missing) > 1:
            middle = len(missing) // 2
            query(missing[:middle])
            query(missing[middle:])
        else:
            print(f"Collection deferred n={missing[0][0]} k={missing[0][1]}: no complete record", flush=True)

    packet, size = [], 0
    for n in range(start, end + 1):
        for k in range(1, n + 1):
            if k in records[n]:
                continue
            row_bytes = (n + 5) // 6
            if use_systematic and n > 100:
                row_bytes = min(row_bytes, (n - k + 5) // 6 + 2)
            estimate = 48 + k * (row_bytes + 3)
            if not known_bounds:
                estimate += 9 * min((n + 3) // 4, n - k + 1)
            if packet and (size + estimate > budget or len(packet) >= 140):
                query(packet)
                packet, size = [], 0
            packet.append((n, k))
            size += estimate
    if packet:
        query(packet)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--start", type=int, default=1)
    parser.add_argument("--end", type=int, default=MAX_LENGTH)
    parser.add_argument("--output", type=Path, default=Path(__file__).resolve().parent / "bklc_parents")
    parser.add_argument("--batch", type=int, default=24)
    parser.add_argument("--workers", type=int, default=3)
    parser.add_argument("--online", action="store_true", help="use the public Magma calculator")
    parser.add_argument("--import-archive", action="store_true", help="import saved Magma BKLC transcripts without a new request")
    args = parser.parse_args()
    if not 1 <= args.start <= args.end <= MAX_LENGTH or args.batch < 1 or args.workers < 1:
        parser.error("invalid range or batch size")
    if args.import_archive:
        args.output.mkdir(parents=True, exist_ok=True)
        import_archive(args.output, args.start, args.end)
        return 0
    magma = None if args.online else shutil.which("magma")
    if not magma and not args.online:
        parser.error("Magma was not found. Install Magma or specify --online.")
    args.output.mkdir(parents=True, exist_ok=True)
    lengths = range(args.start, args.end + 1)
    if args.online:
        try:
            count = sum(collect_length(n, args.output, magma, args.batch) for n in lengths)
        except CalculatorUnavailable as error:
            print(f"Collection paused by the Magma calculator: {error}", flush=True)
            return 2
    else:
        with ThreadPoolExecutor(max_workers=args.workers) as pool:
            futures = [pool.submit(collect_length, n, args.output, magma, args.batch) for n in lengths]
            count = sum(future.result() for future in as_completed(futures))
    expected = sum(range(args.start, args.end + 1))
    print(f"Total BKLC queries recorded: {count}/{expected}", flush=True)
    return int(count != expected)


if __name__ == "__main__":
    raise SystemExit(main())
