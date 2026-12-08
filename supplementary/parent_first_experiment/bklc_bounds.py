"""Read the published Grassl bounds for the full binary BKLC grid."""
import argparse
from functools import lru_cache
from html.parser import HTMLParser
import json
from pathlib import Path
import re
from tempfile import NamedTemporaryFile
from urllib.parse import parse_qs, urlsplit

from bklc_range import MAX_LENGTH

BANK = Path(__file__).resolve().parent / "grassl_binary_bounds.json"
SOURCE = f"https://www.codetables.de/BKLC/Tables_color.php?q=2&n0=1&n1={MAX_LENGTH}&k0=1&k1={MAX_LENGTH}"


class BoundTable(HTMLParser):
    def __init__(self):
        super().__init__()
        self.entries = {}
        self.key = None
        self.value = []

    def handle_starttag(self, tag, attrs):
        if tag != "a":
            return
        link = urlsplit(dict(attrs).get("href", ""))
        if link.path.rsplit("/", 1)[-1].lower() != "bklc.php":
            return
        params = parse_qs(link.query)
        if params.get("q") == ["2"] and "n" in params and "k" in params:
            self.key = int(params["n"][0]), int(params["k"][0])
            self.value = []

    def handle_data(self, data):
        if self.key is not None:
            self.value.append(data)

    def handle_endtag(self, tag):
        if tag != "a" or self.key is None:
            return
        text = "".join(self.value).strip()
        match = re.fullmatch(r"(\d+)(?:\s*[-–]\s*(\d+))?", text)
        if not match:
            raise ValueError(f"Unrecognized Grassl entry for {self.key}: {text!r}")
        lower, upper = int(match[1]), int(match[2] or match[1])
        n, k = self.key
        if not 1 <= k <= n <= MAX_LENGTH or not 1 <= lower <= upper <= n - k + 1:
            raise ValueError(f"Out-of-range Grassl bounds for {self.key}")
        if self.key in self.entries and self.entries[self.key] != (lower, upper):
            raise ValueError(f"Conflicting Grassl entries for {self.key}")
        self.entries[self.key] = lower, upper
        self.key = None


def expected_keys():
    return {(n, k) for n in range(1, MAX_LENGTH + 1) for k in range(1, n + 1)}


@lru_cache(maxsize=1)
def load_grassl_bounds():
    if not BANK.exists():
        return {}
    raw = json.loads(BANK.read_text())
    bounds = {(n, k): (lower, upper) for n, k, lower, upper in raw["bounds"]}
    if len(bounds) != len(raw["bounds"]) or bounds.keys() != expected_keys():
        raise ValueError("The saved Grassl table does not cover the full binary grid")
    return bounds


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("html", type=Path, help="downloaded complete binary table from Grassl CodeTables")
    args = parser.parse_args()
    table = BoundTable()
    table.feed(args.html.read_text(encoding="latin-1"))
    table.close()
    if table.entries.keys() != expected_keys():
        raise ValueError(f"Incomplete binary table with {len(table.entries)} parameter pairs")
    payload = {"source": SOURCE, "bounds": [[n, k, *table.entries[n, k]] for n, k in sorted(table.entries)]}
    with NamedTemporaryFile(mode="w", encoding="utf-8", dir=BANK.parent, delete=False) as file:
        temporary = Path(file.name)
        json.dump(payload, file, separators=(",", ":"))
        file.write("\n")
    temporary.replace(BANK)
    print(f"Saved {len(table.entries)} Grassl bound pairs.")


if __name__ == "__main__":
    main()
