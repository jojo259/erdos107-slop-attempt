"""Exact checks for the two-ended word labels and extremal nonfork points."""

from fractions import Fraction
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from exchange_78.exchanges import Order, det
from hull_edge_splits.verify import cup_cap, ideals, outgoing_labels, require


def dual(shape, width, height):
    return frozenset((r, b) for r in range(1, width + 1)
                     for b in range(1, height + 1)
                     if (width + 1 - r, height + 1 - b) not in shape)


def word(shape, width):
    return tuple(j + sum(r == width - j for r, b in shape) for j in range(width))


def mirror(points):
    return [(-x, y) for x, y in reversed(points)]


def edges(points):
    result = {}
    for i in reversed(range(len(points))):
        for j in range(i + 1, len(points)):
            rank = [1, 1]
            for k in range(j + 1, len(points)):
                sign = det(points[i], points[j], points[k])
                require(sign != 0, "Collinear triple in rank recurrence")
                c = int(sign < 0)
                rank[c] = max(rank[c], 1 + result[j, k][c])
            result[i, j] = tuple(rank)
    return result


def independent_intervals(n, width, height, labels, one_capacity):
    floors, ceilings = [], []
    for p in range(n):
        arriving = [labels[q, p] for q in range(p)]
        leaving = [labels[p, q] for q in range(p + 1, n)]
        floor, ceiling = set(), set()
        for r in range(1, width + 1):
            for b in range(1, height + 1):
                if any(r <= a and b <= c for a, c in leaving):
                    floor.add((r, b))
                if all(r < a or b < c for a, c in arriving):
                    ceiling.add((r, b))
        require(floor <= ceiling, "Incident edge intervals collide")
        floors.append(floor)
        ceilings.append(ceiling)
    if one_capacity is None:
        return
    grid = list(ideals(width, height))
    used = set()
    for f, g in zip(floors, ceilings):
        words = [set(word(s, width)) for s in grid if f <= s <= g]
        variable = set.union(*words) - set.intersection(*words)
        require(not used & variable, "Two vertices vary the same word position")
        used.update(variable)
    for j in range(width + height):
        forced = possible = 0
        for f, g in zip(floors, ceilings):
            bits = [j in word(s, width) for s in grid if f <= s <= g]
            forced += all(bits)
            possible += any(bits)
        require(one_capacity - 1 <= forced <= possible <= one_capacity,
                "Independent extremal counts")


def mixed_cuts(points, width, height, one_capacity=None):
    n = len(points)
    require(all(p[0] < q[0] for p, q in zip(points, points[1:])), "Horizontal order")
    outgoing = outgoing_labels(points)
    incoming = outgoing_labels(mirror(points))[::-1]
    upper_shapes = [dual(s, width, height) for s in incoming]
    require(all(o <= t for o, t in zip(outgoing, upper_shapes)), "Complement containment")
    lower = edges(points)
    reverse_edges = edges(mirror(points))
    upper = {}
    for i, j in lower:
        r, b = reverse_edges[n - 1 - j, n - 1 - i]
        upper[i, j] = (width + 1 - r, height + 1 - b)
        require(all(a <= b for a, b in zip(lower[i, j], upper[i, j])), "Edge interval")

    turns = [(i, j, k, int(det(points[i], points[j], points[k]) < 0))
             for i, j, k in combinations(range(n), 3)]
    high_sets = []
    for cut in range(n + 1):
        shapes = upper_shapes[:cut] + outgoing[cut:]
        require(len(set(shapes)) == n, "A mixed cut has repeated ideals")
        labels = {e: (upper[e] if e[1] < cut else lower[e]) for e in lower}
        for (i, j), cell in labels.items():
            require(cell in shapes[i] and cell not in shapes[j], "Mixed edge difference")
        for i, j, k, c in turns:
            require(labels[i, j][c] > labels[j, k][c], "Mixed turn recurrence")
        if one_capacity is not None:
            words = [word(s, width) for s in shapes]
            counts = [sum(pos in w for w in words) for pos in range(width + height)]
            require(set(counts) <= {one_capacity - 1, one_capacity}, "Position counts")
            high_sets.append(tuple(i for i, count in enumerate(counts) if count == one_capacity))
    if high_sets:
        for i, (before, after) in enumerate(zip(high_sets, high_sets[1:])):
            require(len(before) == len(after) and all(a <= b for a, b in zip(before, after)),
                    "A high position moved left")
            require(sum(after) - sum(before) == len(upper_shapes[i]) - len(outgoing[i]),
                    "Area increment")
        for cup_cut in range(n + 1):
            for cap_cut in range(n + 1):
                labels = {e: ((upper if e[1] < cup_cut else lower)[e][0],
                              (upper if e[1] < cap_cut else lower)[e][1]) for e in lower}
                independent_intervals(n, width, height, labels, one_capacity)
    else:
        independent_intervals(n, width, height, lower, one_capacity)
        independent_intervals(n, width, height, upper, one_capacity)
    return outgoing, incoming


def sharp_construction(width, height, k):
    slopes = []
    for i in reversed(range(1, min(width, k - 2) + 1)):
        size = min(height, k - 1 - i)
        slopes.extend(range(len(slopes) + size, len(slopes), -1))
    base = 4 * len(slopes) + 4
    xs = [-base ** i for i in reversed(range(len(slopes)))]
    return [(x, t * x) for x, t in zip(xs, slopes)] + [(0, 0)]


def balanced_example():
    blocks = [cup_cap(i + 1, 6 - i) for i in range(1, 5)]
    unit = 1 + max(abs(y) for block in blocks for x, y in block)
    points = [(-10_000 * i - x, (i * i + 10 * i) * 100_000 * unit + y)
              for i, block in enumerate(blocks) for x, y in block]
    return list(reversed(points))


def verify_nonfork_order(points, outgoing, incoming):
    outgoing_plain = {i for i, s in enumerate(outgoing) if (2, 2) not in s}
    incoming_plain = {i for i, s in enumerate(incoming) if (2, 2) not in s}
    ordered_pairs = sum(i < j for i in outgoing_plain for j in incoming_plain)
    require(ordered_pairs <= 15, "Too many ordered nonfork pairs")
    for pivot in range(len(points)):
        left = sorted(i for i in outgoing_plain if i < pivot)
        right = sorted(j for j in incoming_plain if j > pivot)
        if left and right:
            chosen = left + [pivot] + right
            require(len(chosen) <= 6, "Nonfork cut is too large")
            for a, b, c in combinations(chosen, 3):
                sign = det(points[a], points[b], points[c])
                fixed = det(points[chosen[0]], points[b], points[chosen[-1]])
                require(sign * fixed > 0, "Middle point has two signs in a nonfork cut")
    return ordered_pairs


def count_maximal_class_orders():
    cells = [(a, b) for a in range(1, 5) for b in range(1, 5) if a+b <= 6]
    def count(reverse_second):
        prerequisites = []
        for c, d in cells:
            previous = [i for i, (a, b) in enumerate(cells) if (a, b) != (c, d)
                        and a >= c and (b <= d if reverse_second else b >= d)]
            prerequisites.append(sum(1 << i for i in previous))
        ways = [0] * (1 << len(cells))
        ways[0] = 1
        for mask, multiplicity in enumerate(ways):
            if not multiplicity:
                continue
            for i, required in enumerate(prerequisites):
                if not mask & (1 << i) and not required & ~mask:
                    ways[mask | (1 << i)] += multiplicity
        return ways[-1]
    require((count(False), count(True)) == (8580, 286), "Maximal nonfork order counts")
    print("Verified 8,580 horizontal orders and 286 radial orders for each maximal nonfork class.")


def check_separated_28():
    source = Path(__file__).resolve().parents[2] / "triangular_groups/sharp_32.xy"
    points = []
    for i, line in enumerate(source.read_text().splitlines()):
        if i in (0, 18, 30, 31):
            continue
        x, y = map(int, line.split())
        h = 28069 - 14 * y
        require(h > 0, "Projective denominator")
        points.append((Fraction(14 * x, h), Fraction(14, h), i))
    points.sort()
    labels = [i for _, _, i in points]
    expected = [*range(1, 13), 29, 28, 27, 25, 26, 24, 23, 22, 21, 20, 19, 17, 16, 15, 14, 13]
    require(labels == expected, "Incorrect order of the 28 witnesses")
    pts = [(x, y) for x, y, _ in points]
    require(all(p[0] < q[0] for p, q in zip(pts, pts[1:])), "Horizontal tie")
    require(Order(pts).capacities() == (5, 5, 6), "Incorrect 28-point capacities")
    outgoing = outgoing_labels(pts)
    incoming = outgoing_labels(mirror(pts))[::-1]
    for i, (o, g) in enumerate(zip(outgoing, incoming)):
        require(((2, 2) in o) == (i < 14) and ((2, 2) in g) == (i >= 14),
                "The two 14-point classes must be disjoint and separated")
    print("Verified 28 rational points with no central point. The first and last 14 lack"
          " incoming and outgoing forks, respectively. Exact maxima are (5, 5, 6).")


def main():
    count_maximal_class_orders()
    check_separated_28()
    for s in ideals(4, 4):
        reflected = dual(s, 4, 4)
        require(word(reflected, 4) == tuple(7 - i for i in reversed(word(s, 4))),
                "Word duality")
        durfee = sum((j, j) in s for j in range(1, 5))
        require(sum(i < 4 for i in word(s, 4)) == 4 - durfee, "Middle cut")
    tested = 0
    for width in range(1, 5):
        for height in range(1, 5):
            for k in range(3, 8):
                points = sharp_construction(width, height, k)
                expected = 1 + sum(a + b < k for a in range(1, width + 1)
                                   for b in range(1, height + 1))
                require(len(points) == expected, "Sharp count")
                max_cup, max_cap, max_convex = Order(points).capacities()
                require(max_cup <= width + 1 and max_cap <= height + 1 and max_convex < k,
                        "Sharp construction fails avoidance")
                require(all((2, 2) not in s for s in outgoing_labels(points)), "Outgoing fork")
                tested += 1
    print(f"Verified {tested} exact integer constructions attaining the nonfork bound.")

    six = cup_cap(3, 3)
    for deleted in range(len(six)):
        mixed_cuts(six[:deleted] + six[deleted + 1:], 2, 2, one_capacity=3)
    print("Verified high-position movements and 216 independent-interval systems"
          " on six five-point examples.")

    points = balanced_example()
    require(len(points) == 30 and Order(points).capacities() == (5, 5, 6),
            "Balanced 30-point example")
    out, inc = mixed_cuts(points, 4, 4)
    verify_nonfork_order(points, out, inc)
    no_out = {i for i, s in enumerate(out) if (2, 2) not in s}
    no_in = {i for i, s in enumerate(inc) if (2, 2) not in s}
    require((len(no_out), len(no_in), len(points) - len(no_out | no_in)) == (14, 9, 9),
            "Balanced example has unexpected fork counts")
    print("Verified all 31 cuts on the balanced 30-point set. Nonfork counts 14 outgoing,"
          " 9 incoming. Nine points have forks in both directions.")
    slopes = (3, 4, 5, 2, 1)
    record_set = [(-24**i, -t * 24**i) for i, t in zip(range(4, -1, -1), slopes)] + [(0, 0)]
    require(Order(record_set).capacities() == (4, 4, 6), "Middle-sign control")
    out, inc = mixed_cuts(record_set, 4, 4)
    require(verify_nonfork_order(record_set, out, inc) == 15, "Sharp ordered-pair count")
    print("Verified the six-point example attaining all 15 ordered nonfork pairs.")


if __name__ == "__main__":
    main()
