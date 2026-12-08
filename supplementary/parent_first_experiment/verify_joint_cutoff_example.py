"""Replay the joint cutoff bound for the saved [143,16,58] Magma parent."""
import json
from pathlib import Path


def main():
    here = Path(__file__).resolve().parent
    n, k, d, message = 143, 16, 58, 65535
    records = json.loads((here / "bklc_parents" / f"n{n:03}.json").read_text())
    parent = next(record for record in records if record["k"] == k)
    rows = parent["rows"]
    words = [0]
    for row in rows:
        words += [word ^ row for word in words]
    assert len(set(words)) == 1 << k
    weights = {word: word.bit_count() for word in words}
    assert min(weights[word] for word in words[1:]) == d
    c = words[message]
    w = weights[c]
    assert w == 76 and 0 < w < 2 * d
    lifts = [word for word in words if word not in (0, c)]
    pairs = {tuple(sorted((weights[word], weights[word ^ c]))) for word in lifts}

    cutoffs = ((60, 64), (61, 62))
    for a, b in cutoffs:
        assert all(p >= a or q >= b for p, q in pairs), (a, b)
    (a1, b1), (a2, b2) = cutoffs
    single_sum = min(max(2 * p, d + q) for p, q in pairs)
    joint_sum = min(d + b1, a1 + b2, 2 * a2)
    residual = {word & ~c for word in words}
    actual = min(word.bit_count() for word in residual if word)
    classical = (2 * d - w + 1) // 2
    single = (single_sum - w + 1) // 2
    joint = (joint_sum - w + 1) // 2
    assert len(residual) == 1 << (k - 1)
    assert (single_sum, joint_sum) == (120, 122)
    assert (classical, single, joint, actual) == (20, 22, 23, 23)
    print(f"Parent [{n},{k},{d}], message {message}, deletion weight {w}")
    print(f"Classical {classical}; single pair {single}; joint {joint}; exact {actual}")
    print(f"Residual [{n-w},{k-1},{actual}]")

if __name__ == "__main__":
    main()
