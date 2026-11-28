"""Check the clipped-ideal construction and two exact boundary examples."""

from itertools import combinations_with_replacement
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from exchange_78.exchanges import Order, det


def require(condition, message):
    if not condition:
        raise ValueError(message)


def ideals(width, height):
    for cols in combinations_with_replacement(range(height + 1), width):
        yield frozenset((i, j) for i, h in enumerate(reversed(cols), 1) for j in range(1, h + 1))


def dimensions(shape):
    return tuple(max((cell[d] for cell in shape), default=0) for d in (0, 1))


def clip(shape, w, h):
    return frozenset((i, j) for i, j in shape if i <= w and j <= h)


def transpose(shape):
    return frozenset((j, i) for i, j in shape)


def peel_columns(shape):
    path = [shape]
    width, _ = dimensions(shape)
    for i in range(width, 0, -1):
        next_height = max((b for r, b in shape if r == i + 1), default=1)
        path.append(frozenset((r, b) for r, b in path[-1] if r != i or b < next_height))
    return path


def check_chain(path, coord):
    differences = [a - b for a, b in zip(path, path[1:])]
    require(all(b < a for a, b in zip(path, path[1:])), "A step fails strict inclusion")
    require(all(max(x[coord] for x in a) <= min(x[coord] for x in b)
                for a, b in zip(differences, differences[1:])), "A turn is unforced")


def check_shape(k, shape):
    w, h = dimensions(shape)
    first = k - 1 - h
    cups, caps = {}, {}
    support = set()
    for i in range(first, w):
        j = k - 1 - i
        y = clip(shape, i + 1, j)
        cup = peel_columns(y)
        cap = [transpose(a) for a in peel_columns(transpose(y))]
        check_chain(cup, 1)
        check_chain(cap, 0)
        diagonal = frozenset((r - 1, b - 1) for r, b in y if min(r, b) >= 2)
        require(cup[-1] == cap[-1] == diagonal, "Different ends")
        require(len(cup) + len(cap) - 2 == k, "Incorrect polygon size")
        require(all(sum(dimensions(a)) < k for a in cup[1:] + cap[1:]), "Oversized intermediate")
        support.update(cup[1:] + cap[1:])
        cups[i] = cup[1:3]
        caps[i + 1] = cap[1:3]

    for i in range(first, w + 1):
        a = clip(shape, i, k - 1 - i)
        for r, b in shape - a:
            cup = i < w and b <= min(t[1] for t in cups[i][0] - cups[i][1])
            cap = i > first and r <= min(t[0] for t in caps[i][0] - caps[i][1])
            common_turn = i in cups and i in caps and cups[i] == caps[i]
            require(cup or cap or common_turn, "Uncovered direction of attachment")
        require(a in support, "Diagonal label missing from clipping support")
    return frozenset(support)


def verify_lattice():
    tested = 0
    for k in range(4, 9):
        for shape in ideals(k - 2, k - 2):
            if sum(dimensions(shape)) >= k:
                check_shape(k, shape)
                tested += 1
        for a in range(3, k + 1):
            for u in range(3, k + 1):
                if k > a + u - 2:
                    continue
                actual = sum(sum(dimensions(s)) < k for s in ideals(u - 2, a - 2))
                expected = sum(comb(k - 2, j - 2) for j in range(k - a + 2, u + 1))
                require(actual == expected, "Incorrect count of small ideals")
    print(f"Checked the clipping and attachment rules on {tested} oversized ideals for k=4 through 8.")


def cup_cap(cup, cap):
    if min(cup, cap) == 1:
        return [(0, 0)]
    left, right = cup_cap(cup - 1, cap), cup_cap(cup, cap - 1)
    gap = (4 * (len(left) + len(right)) + 4) * (1 + max(abs(y) for x, y in left + right))
    return left + [(len(left) + x, gap + y) for x, y in right]


def seven_point_threshold_example(a):
    k = 7
    blocks = [cup_cap(j + 1, k - 1 - j) for j in range(k - a, k - 1)]
    gap = 1 + max(abs(y) for block in blocks for x, y in block)
    points = [(-10_000 * i - x, (i * i + 10 * i) * 100_000 * gap + y)
              for i, block in enumerate(blocks) for x, y in block]
    return list(reversed(points))


def outgoing_labels(points):
    n = len(points)
    edge, labels = {}, []
    for i in range(n - 1, -1, -1):
        cells = set()
        for j in range(i + 1, n):
            r, b = 1, 1
            for t in range(j + 1, n):
                turn = det(points[i], points[j], points[t])
                require(turn != 0, "Collinear triple")
                if turn > 0:
                    r = max(r, 1 + edge[j, t][0])
                else:
                    b = max(b, 1 + edge[j, t][1])
            edge[i, j] = r, b
            cells.update((x, y) for x in range(1, r + 1) for y in range(1, b + 1))
        labels.append(frozenset(cells))
    return list(reversed(labels))


def clipped_polygon(points, labels, k):
    by_ideal = {shape: i for i, shape in enumerate(labels)}
    root = labels[0]
    w, h = dimensions(root)
    for i in range(k - 1 - h, w):
        y = clip(root, i + 1, k - 1 - i)
        cup_shapes = peel_columns(y)
        cap_shapes = [transpose(a) for a in peel_columns(transpose(y))]
        cup = [0] + [by_ideal[s] for s in cup_shapes[1:]]
        cap = [0] + [by_ideal[s] for s in cap_shapes[1:]]
        def turns(path):
            return [det(points[a], points[b], points[c]) for a, b, c in zip(path, path[1:], path[2:])]
        if all(t > 0 for t in turns(cup)) and all(t < 0 for t in turns(cap)):
            require(cup[-1] == cap[-1] and len(set(cup + cap)) == k, "Invalid explicit polygon")
            return tuple(cup + cap[-2:0:-1])
    raise ValueError("The occupied ideals failed to produce the promised polygon")


def verify_examples():
    for a, added in ((6, (-40001, 964375301673)), (7, (-50001, 1237847145169))):
        suffix = seven_point_threshold_example(a)
        good = {s for s in ideals(5, a - 2) if sum(dimensions(s)) <= 6}
        require(set(outgoing_labels(suffix)) == good and len(suffix) == len(good),
                "The suffix fails saturation")
        require(Order(suffix).capacities() == (6, a - 1, 6), "Incorrect suffix capacities")
        points = [added] + suffix
        require(all(p[0] < q[0] for p, q in zip(points, points[1:])), "Incorrect horizontal order")
        require(Order(points).capacities() == (6, a - 1, 7), "Incorrect extended capacities")
        labels = outgoing_labels(points)
        require([i for i, s in enumerate(labels) if sum(dimensions(s)) >= 7] == [0],
                "Unexpected split starting point")
        polygon = clipped_polygon(points, labels, 7)
        print(f"Exact {len(suffix)}-point split-free suffix with a left extension of maximum "
              f"cup 6, cap {a - 1} and convex size 7. The clipped ideals select {polygon}.")


if __name__ == "__main__":
    verify_lattice()
    verify_examples()
