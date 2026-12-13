"""Independent finite replay of OEIS A355008; standard library only."""
from __future__ import annotations
from hashlib import sha256
from pathlib import Path

ROOT = Path(__file__).resolve().parent
LIMIT = 765
LAST_ROW = 3 * LIMIT + 2


def source_terms() -> list[int]:
    terms = []
    for line in (ROOT / "sources" / "A355008-b.txt").read_text(encoding="utf-8").splitlines():
        if line and line[0].isdigit():
            index, value = map(int, line.split())
            assert index == len(terms) + 1
            terms.append(value)
    return terms


def replay(limit: int, last_row: int) -> list[set[int]]:
    factors = [()] + [tuple((d, x // d) for d in range(1, x + 1) if x % d == 0)
                       for x in range(1, limit + 1)]
    rows = [set(), {1}]
    for n in range(2, last_row + 1):
        left, right = rows[n - 2], rows[n - 1]
        admissible = []
        for x in range(1, limit + 1):
            forbidden = any(a in left and b in right for a, b in factors[x])
            if not forbidden:
                admissible.append(x)
        # A row of length n includes every admissible number <= limit when n >= limit.
        rows.append(set(admissible if n >= limit else admissible[:n]))
    return rows


def main() -> None:
    terms = source_terms()
    rows = replay(LIMIT, LAST_ROW)
    flattened = [x for n in range(1, 142) for x in sorted(rows[n])]
    assert len(terms) == 10011 == len(flattened)
    assert flattened == terms

    red, blue = rows[3 * LIMIT], rows[3 * LIMIT + 1]
    assert {15} <= red and {3} <= red
    assert {2, 9, 51, 85} <= blue
    assert 765 == 15 * 51 == 9 * 85
    assert 765 not in red | blue

    stable_r, stable_s = set(), set()
    for x in range(1, LIMIT + 1):
        in_r = x in rows[3 * x]
        in_s = x in rows[3 * x + 1]
        assert (x in rows[3 * x + 2]) == in_s
        (stable_r if in_r else set()).add(x)
        (stable_s if in_s else set()).add(x)
        for n in range(3 * x, LAST_ROW + 1):
            expected = in_r if n % 3 == 0 else in_s
            assert (x in rows[n]) == expected
    assert stable_r.isdisjoint(stable_s)
    gaps = sorted(set(range(1, LIMIT + 1)) - stable_r - stable_s)
    assert gaps == [765]

    pairs_rr_ss = {
        a * b for a in stable_s for b in stable_s if a * b <= LIMIT
    }
    pairs_rs = {
        a * b for a in stable_r for b in stable_s if a * b <= LIMIT
    }
    assert not (pairs_rr_ss & stable_r)
    assert not (pairs_rs & stable_s)

    source_hash = sha256((ROOT / "sources" / "A355008-b.txt").read_bytes()).hexdigest()
    print("OEIS b-file terms verified:", len(terms))
    print("b-file SHA256:", source_hash)
    print("Rows replayed:", LAST_ROW + 1, "(including T(0))")
    print("First missing limit value:", gaps[0])
    print("Witnesses:", "15*51=765", "9*85=765")
    print("Both multiplicative exclusions hold through", LIMIT)
    print("Independent finite replay: PASS")


if __name__ == "__main__":
    main()
