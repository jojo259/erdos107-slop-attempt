"""Exact six-cup exchange checks for planar sets in increasing horizontal order."""

import argparse
import json
from functools import cmp_to_key
from itertools import combinations
from pathlib import Path
from zipfile import ZipFile


ORIGINALS = Path(__file__).resolve().parents[1] / "ES7_research_handover" / "original_files"
WITNESSES = Path(__file__).with_name("witnesses.json")
COORDINATE_ARCHIVES = (
    ORIGINALS / "ES7_boundary_coupling_audit.zip",
    ORIGINALS / "ES7_piercing_diagnostics.zip",
)
EXTREMAL_ARCHIVE = ORIGINALS / "ES7_extremal_pivots_and_chain_interiors.zip"


def det(a, b, c):
    return ((b[0] - a[0]) * (c[1] - a[1])
            - (b[1] - a[1]) * (c[0] - a[0]))


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


class Order:
    """Triple signs are positive for cups. Indices follow the horizontal order."""

    def __init__(self, points, orientation=det):
        self.n = len(points)
        self.above = [[0] * self.n for _ in points]
        for i, j, k in combinations(range(self.n), 3):
            sign = orientation(points[i], points[j], points[k])
            if not sign:
                raise ValueError(f"Collinear triple {i, j, k}")
            if sign > 0:
                self.above[i][j] |= 1 << k

    def capacities(self):
        """Longest cup, cap and convex polygon via paths with common endpoints."""
        best = [2, 2, 2]
        for _, _, cup, cap in self.endpoint_capacities():
            best = [max(best[0], cup), max(best[1], cap), max(best[2], cup+cap-2)]
        return tuple(best)

    def endpoint_capacities(self):
        """Yield the two endpoints and longest cup and cap on each such pair."""
        for start in range(self.n - 1):
            cup = [[0] * self.n for _ in range(self.n)]
            cap = [[0] * self.n for _ in range(self.n)]
            for end in range(start + 1, self.n):
                cup[start][end] = cap[start][end] = 2
                pos = neg = 2
                for mid in range(start + 1, end):
                    c = d = 0
                    for prev in range(start, mid):
                        if self.above[prev][mid] & (1 << end):
                            if cup[prev][mid]:
                                c = max(c, cup[prev][mid] + 1)
                        elif cap[prev][mid]:
                            d = max(d, cap[prev][mid] + 1)
                    cup[mid][end], cap[mid][end] = c, d
                    if c > 2:
                        pos = max(pos, c)
                    if d > 2:
                        neg = max(neg, d)
                yield start, end, pos, neg

    def cups(self):
        return self.chains(6,True)

    def chains(self, size, cup):
        """List all chains of the given length as vertex masks."""
        assert size>=3
        result = []
        successors = [((1<<self.n)-1)^((1<<(b+1))-1) for b in range(self.n)]

        def extend(a, b, mask, length):
            choices = self.above[a][b]
            if not cup:
                choices = successors[b]^choices
            for c in indices(choices):
                updated = mask | (1 << c)
                if length+1 == size:
                    result.append(updated)
                else:
                    extend(b, c, updated, length + 1)
        for i, j in combinations(range(self.n), 2):
            extend(i, j, (1 << i) | (1 << j), 2)
        return result


def greedy(n, cups, right_to_left):
    at = [[] for _ in range(n)]
    for c in cups:
        first = (c & -c).bit_length() - 1 if right_to_left else c.bit_length() - 1
        at[first].append(c)
    marked = 0
    for i in (reversed(range(n)) if right_to_left else range(n)):
        if any(c & marked == 0 for c in at[i]):
            marked |= 1 << i
    return marked


def pair_exchanges(n, cups, marked):
    """Every pair and all its valid replacements, including interior occurrences."""
    free = ((1 << n) - 1) ^ marked
    single = {i: free for i in indices(marked)}
    mixed = {}
    for cup in cups:
        marks = cup & marked
        if not marks:
            raise ValueError("Input is not a transversal")
        if marks.bit_count() == 1:
            single[marks.bit_length() - 1] &= cup
        if marks.bit_count() == 2:
            mixed[marks] = mixed.get(marks, free) & cup
    swaps = {}
    for a, b in combinations(indices(marked), 2):
        key = (1 << a) | (1 << b)
        options = single[a] & single[b] & mixed.get(key, free)
        if options:
            swaps[a, b] = tuple(indices(options))
    return swaps


def supports(points):
    """Hull vertices, using only orientation tests."""
    result = set()
    for a, b in combinations(range(len(points)), 2):
        signs = {det(points[a], points[b], p) > 0
                 for i, p in enumerate(points) if i not in (a, b)}
        if len(signs) == 1:
            result.update((a, b))
    return sorted(result)


def at_root(points, root):
    """The positive-denominator hull chart preserves determinants.

    In its increasing order orient(i,j,root) < 0. Return original point
    labels in that order so every reported cup can be translated back.
    """
    def compare(i, j):
        sign = det(points[i], points[j], points[root])
        return (sign > 0) - (sign < 0)
    return sorted((i for i in range(len(points)) if i != root), key=cmp_to_key(compare))


def fixtures():
    with WITNESSES.open(encoding="utf-8") as file:
        yield from json.load(file).items()
    for archive in COORDINATE_ARCHIVES:
        with ZipFile(archive) as z:
            for name in sorted(z.namelist()):
                if name.startswith("coordinates/") and name.endswith(".xy"):
                    ps = [tuple(map(int, row.split())) for row in z.read(name).splitlines()]
                    if any(a[0] >= b[0] for a, b in zip(ps, ps[1:])):
                        raise ValueError("Unordered points")
                    yield Path(name).stem, ps
    with ZipFile(EXTREMAL_ARCHIVE) as z:
        for name in ("no_pivot", "joint25"):
            ps = json.loads(z.read(f"witnesses/{name}.json"))["points"]
            for root in supports(ps):
                labels = at_root(ps, root)
                yield f"{name}/root-{root}", [ps[i] for i in labels]


def describe(n, cups, marked, rtl):
    swaps = pair_exchanges(n, cups, marked)
    prefix = marked
    if marked:
        last = 1 << (marked.bit_length() - 1) if rtl else marked & -marked
        prefix ^= last
    endpoints = {c.bit_length() - 1 if rtl else (c & -c).bit_length() - 1
                 for c in cups if c & prefix == c}
    return {"selected": list(indices(marked)), "endpoints": sorted(endpoints),
            "swaps": [[a, b, list(options)] for (a, b), options in swaps.items()]}


def main():
    if not all(path.is_file() for path in (WITNESSES, *COORDINATE_ARCHIVES, EXTREMAL_ARCHIVE)):
        raise SystemExit("The standalone exchange check requires the original coordinate fixtures.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--detail", help="print all labelled swaps for the named example")
    args = parser.parse_args()
    names = set()
    for name, ps in fixtures():
        if args.detail and name != args.detail:
            continue
        names.add(name)
        order = Order(ps)
        capacities = order.capacities()
        if capacities[1] >= 6 or capacities[2] >= 7:
            raise ValueError(f"{name}: invalid reduced configuration {capacities}")
        cups = order.cups()
        r = greedy(len(ps), cups, True)
        l = greedy(len(ps), cups, False)
        result = [describe(len(ps), cups, r, True), describe(len(ps), cups, l, False)]
        if args.detail:
            print(json.dumps({"name": name, "n": len(ps), "cups": len(cups),
                              "right_to_left": result[0], "left_to_right": result[1]}, indent=2))
        else:
            print(f"{name:24s} n={len(ps):2} cups={len(cups):4} "
                  f"greedy={r.bit_count():2}/{l.bit_count():2} shared={(r & l).bit_count():2} "
                  f"swappable_pairs={len(result[0]['swaps']):2}/{len(result[1]['swaps']):2}")
    if not names:
        parser.error("unknown example")


if __name__ == "__main__":
    main()
