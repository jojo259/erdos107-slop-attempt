"""Check order-free obstructions for six matched triples and for five with a six-cap."""

from itertools import combinations, permutations, product
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from exchange_78.exchanges import Order, det


CERTIFICATES = (("terminal_array.json", 6, False), ("terminal_array_five.json", 5, True))
EXAMPLES = Path(__file__).with_name("terminal_examples.json")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def parity(a, b, c):
    return -1 if ((a > b) + (a > c) + (b > c)) % 2 else 1


def simplify(literals):
    """The two constants are +1 and -1. A tautology cannot be a premise."""
    clause = frozenset(literals) - {-1}
    if 1 in clause or any(-lit in clause for lit in clause):
        return None
    return clause


def gp_clauses(turn, vertices):
    a, b, c, d, e = vertices
    require(len(set(vertices)) == 5, "Five distinct vertices required")
    pairs = ((b, c), (d, e), (b, d), (c, e), (b, e), (c, d))
    vals = [turn(a, x, y) for x, y in pairs]
    for i, j, k, l, m, n in product((-1, 1), repeat=6):
        if i*j == -k*l == m*n:
            yield [-s*v for s, v in zip((i, j, k, l, m, n), vals)]


class Geometry:
    def __init__(self, columns, prefix=False, *, size=None, caps=(), paths=(),
                 fixed_points=(), turns=()):
        self.columns = columns
        self.north = size if size is not None else 3 * columns + (3 if prefix else 0)
        self.east = self.north + 1
        if prefix:
            caps = [*caps, (0, [3*columns, 3*columns+1, 3*columns+2, 0, 1, 2])]
        require(len(fixed_points) <= self.north, "Too many fixed local points")
        known_signs = {}
        for t in combinations(range(len(fixed_points)), 3):
            value = det(*(fixed_points[i] for i in t))
            require(value != 0, "Collinear triple in the prescribed order type")
            known_signs[t] = 1 if value > 0 else -1
        for a, b, c, sign in turns:
            t = tuple(sorted((a, b, c)))
            require(0 <= t[0] < t[1] < t[2] < self.north and sign in (-1, 1),
                    "Invalid prescribed turn")
            value = parity(a, b, c) * sign
            require(known_signs.get(t, value) == value, "Conflicting prescribed turns")
            known_signs[t] = value
        for chart, cap in caps:
            for t in combinations(cap, 3):
                key = tuple(sorted(t))
                sign = (1 if chart else -1) * parity(*t)
                require(known_signs.get(key, sign) == sign, "Inconsistent prescribed caps")
                known_signs[key] = sign
        orders = []
        for chart in (0, 1):
            before = set()
            require(len({p[chart] for p in fixed_points}) == len(fixed_points),
                    "A prescribed chart has repeated coordinates")
            fixed_order = sorted(range(len(fixed_points)), key=lambda p: fixed_points[p][chart])
            before.update(combinations(fixed_order, 2))
            for a, b in permutations(range(3 * columns), 2):
                i, row = divmod(a, 3)
                j, other = divmod(b, 3)
                if i <= j and (row >= other if chart else row <= other):
                    before.add((a, b))
            for axis, path in (*caps, *paths):
                require(axis in (0, 1) and len(set(path)) == len(path) and
                        all(0 <= p < self.north for p in path), "Invalid prescribed path")
                if chart == axis:
                    before.update(combinations(path, 2))
            for k in range(self.north):
                before.update((a, b) for a in range(self.north) if (a, k) in before
                              for b in range(self.north) if (k, b) in before)
            require(not any(a == b for a, b in before), "Cyclic coordinate order")
            orders.append(before)

        triples = list(combinations(range(self.east + 1), 3))
        self.ids = {t: i for i, t in enumerate(triples, 2)}
        self.fixed = {}
        for a, b, c in triples:
            signs = set()
            if b == self.north:
                signs.add(-1)  # (p, N, E)
            elif c >= self.north:
                chart = int(c == self.east)
                factor = -1 if chart else 1
                if (a, b) in orders[chart]:
                    signs.add(factor)
                if (b, a) in orders[chart]:
                    signs.add(-factor)
            else:
                if (a, b, c) in known_signs:
                    signs.add(known_signs[a, b, c])
                for chart in (0, 1):
                    for x, y, z in permutations((a, b, c)):
                        if (x, y) not in orders[chart] or (y, z) not in orders[chart]:
                            continue
                        factor = parity(x, y, z) * (-1 if chart else 1)
                        if (z, y) in orders[1 - chart]:
                            signs.add(-factor)
                        elif (y, x) in orders[1 - chart] and (y, z) in orders[1 - chart]:
                            signs.add(factor)
            require(len(signs) <= 1, "Inconsistent forced orientations")
            if signs:
                self.fixed[a, b, c] = signs.pop()

        self.nonconvex = {}
        self.variables = {v for t, v in self.ids.items() if t not in self.fixed}
        next_variable = len(triples) + 3
        for quad in combinations(range(self.east + 1), 4):
            signs = [self.turn(*t) for t in combinations(quad, 3)]
            coefficient = -1
            unknown = []
            for s in signs:
                if abs(s) == 1:
                    coefficient *= s
                else:
                    unknown.append(s)
            if len(unknown) < 2:
                value = coefficient * (unknown[0] if unknown else 1)
            else:
                value = next_variable
                self.variables.add(value)
                next_variable += 1
            self.nonconvex[quad] = value

    def turn(self, a, b, c):
        triple = tuple(sorted((a, b, c)))
        return parity(a, b, c) * self.fixed.get(triple, self.ids[triple])

    def before(self, chart, a, b):
        return -self.turn(a, b, self.east) if chart else self.turn(a, b, self.north)

    def premises(self, witness):
        kind, *data = witness
        if kind in ("order", "packet", "cup"):
            chart, *path = data
            require(chart in (0, 1) and len(set(path)) == len(path) and
                    all(0 <= p < self.north for p in path), "Invalid chart or path")
            chain = [self.before(chart, a, b) for a, b in zip(path, path[1:])]
            if kind == "order":
                a, b, c = path
                x, y = chain
                z = self.before(chart, a, c)
                yield [-x, -y, z]
                yield [x, y, -z]
            elif kind == "packet":
                require(len(path) == 4, "Invalid four-point packet")
                packet = [self.turn(*t) for t in combinations(path, 3)]
                for x, y, z in combinations(packet, 3):
                    for s in (-1, 1):
                        yield [-lit for lit in chain] + [s*x, -s*y, s*z]
            else:
                require(len(path) == 5, "Invalid five-cup")
                factor = 1 if chart else -1
                turns = [self.turn(*t) for t in zip(path, path[1:], path[2:])]
                yield [-lit for lit in chain] + [factor*t for t in turns]
        elif kind == "mixed":
            a, b, c = data
            require(all(0 <= p < self.north for p in data),
                    "Mixed-slope premise must use local vertices")
            antecedent = [-self.before(0, a, b), -self.before(0, b, c)]
            bc = self.before(1, b, c)
            abc = self.turn(a, b, c)
            yield antecedent + [bc, -abc]
            yield antecedent + [self.before(1, a, b), -bc, abc]
        elif kind == "middle":
            a, b, c, d = data
            require(data == sorted(set(data)) and
                    all(p in range(1, 3*self.columns, 3) for p in data),
                    "Four ordered middle vertices required")
            first, last = self.turn(a, b, c), self.turn(b, c, d)
            yield [first, last]
            yield [-first, -last]
        elif kind in ("acyclic", "inside"):
            quad = tuple(data)
            require(quad in self.nonconvex, "Expected a sorted quadruple")
            turns = [self.turn(*t) for t in combinations(quad, 3)]
            if kind == "acyclic":
                a, b, c, d = turns
                yield [a, -b, c, -d]
                yield [-a, b, -c, d]
            else:
                for signs in product((-1, 1), repeat=4):
                    if signs.count(-1) % 2 == 0:
                        yield [-self.nonconvex[quad]] + [-s*t for s, t in zip(signs, turns)]
        elif kind == "polygon":
            roots = len(set(data) & {self.north, self.east})
            require(data == sorted(set(data)) and len(data) == 7 - roots,
                    "Invalid convexity constraint")
            yield [self.nonconvex[q] for q in combinations(data, 4)]
        elif kind == "boundary":
            chart, *cap, point = data
            require(chart in (0, 1) and len(cap) == 6 and point not in cap and
                    len(set(cap)) == 6 and all(0 <= v < self.north for v in [*cap, point]),
                    "Expected a six-cap and a different local vertex")
            require(all(self.before(chart, a, b) == 1 for a, b in zip(cap, cap[1:])) and
                    all(self.turn(*t) == (1 if chart else -1) for t in combinations(cap, 3)),
                    "Unproved prescribed six-cap")
            ccw = cap if chart else cap[::-1]
            edges = [self.turn(a, b, point) for a, b in zip(ccw, ccw[1:] + ccw[:1])]
            for i in range(6):
                yield [lit if i == j else -lit for j, lit in enumerate(edges)]
        elif kind == "known_boundary":
            *cycle, point = data
            roots = len({self.north, self.east} & set(cycle))
            require(len(cycle) == 6 - roots and len(set(cycle)) == len(cycle) and
                    0 <= point < self.north and point not in cycle and
                    all(0 <= v <= self.east for v in cycle), "Invalid rooted polygon")
            boundary = list(zip(cycle, cycle[1:] + cycle[:1]))
            require(all(self.turn(a, b, c) == 1 for a, b in boundary for c in cycle
                        if c != a and c != b), "The counterclockwise boundary is unproved")
            edges = [self.turn(a, b, point) for a, b in boundary]
            for i in range(len(edges)):
                yield [lit if j == i else -lit for j, lit in enumerate(edges)]
        elif kind == "gp":
            yield from gp_clauses(self.turn, data)
        else:
            raise ValueError(f"Unrecognized geometric premise {kind}")


def check_inference(clauses, claim, hints, variables, *, trace=False):
    require(all(abs(lit) in variables and -lit not in claim for lit in claim),
            "Invalid inferred literal")
    truth = {-lit for lit in claim}
    reasons = {} if trace else None
    for step, hint in enumerate(hints):
        require(0 <= hint < len(clauses), "Forward or missing clause reference")
        clause = clauses[hint]
        require(all(lit not in truth for lit in clause), "Satisfied clause used as a hint")
        free = [lit for lit in clause if -lit not in truth]
        if step + 1 == len(hints):
            require(not free, "Final hint does not contradict the assumptions")
            if reasons is not None:
                needed = {hint}
                pending = [hint]
                while pending:
                    for lit in clauses[pending.pop()]:
                        dependency = reasons.get(-lit)
                        if dependency is not None and dependency not in needed:
                            needed.add(dependency)
                            pending.append(dependency)
                return tuple(h for h in hints if h in needed)
            return
        require(len(free) == 1, "Hint does not force a single literal")
        truth.add(free[0])
        if reasons is not None:
            reasons[free[0]] = hint
    raise ValueError("Empty inference")


def replay_record(geometry, certificate):
    clauses = []
    for i, (witness, literals) in enumerate(certificate["premises"]):
        clause = frozenset(literals)
        require(all(abs(lit) in geometry.variables for lit in clause), "Unknown variable")
        require(any(simplify(c) == clause for c in geometry.premises(witness)),
                f"Invalid premise {i} from {witness}")
        clauses.append(clause)
    steps = certificate["rup"]
    require(steps and steps[-1][0] == [], "Missing final contradiction")
    for claim, hints in steps:
        check_inference(clauses, claim, hints, geometry.variables)
        clauses.append(frozenset(claim))
    return len(certificate["premises"]), len(steps)


def replay(filename, columns, prefix):
    certificate = json.loads(Path(__file__).with_name(filename).read_text())
    premises, steps = replay_record(Geometry(columns, prefix), certificate)
    print(f"Verified {premises} geometric premises and {steps} Boolean inferences "
          "through the empty clause.")


def check_examples():
    examples = json.loads(EXAMPLES.read_text())
    for name, points in examples.items():
        for chart in (points, [(v, u) for u, v in points]):
            require(len({p[0] for p in chart}) == len(chart), "Repeated chart coordinate")
            require(Order(sorted(chart)).capacities() == (4, 6, 6), "Incorrect local maxima")
        require(all(det(a, b, c) < 0 for a, b, c in combinations(sorted(points), 3)
                    if a[1] > b[1] > c[1]), "Decreasing cup retained by both roots")
    points = examples["four_six_cap_endings"]
    require(len(points) == 15, "Expected twelve terminal vertices and three predecessors")
    for row in range(3):
        require(all(points[i][0] < points[i+3][0] and points[i][1] < points[i+3][1]
                    for i in range(row, 9, 3)), "Unordered row")
    for i in range(0, 12, 3):
        cap = points[12:] + points[i:i+3]
        require(all(a[0] < b[0] for a, b in zip(cap, cap[1:])) and
                all(det(*t) < 0 for t in combinations(cap, 3)) and
                cap[-3][1] > cap[-2][1] > cap[-1][1], "Invalid six-cap ending")
    caps = [t for t in combinations(sorted(points), 6) if all(det(*s) < 0 for s in combinations(t, 3))]
    require(len(caps) == 38 and all(points[12] in t for t in caps), "Incorrect six-cap transversal")
    points = examples["five_separated_blocks"]
    sizes = (3, 4, 3, 3, 3)
    require(len(points) == sum(sizes) and points == sorted(points), "Incorrect block order")
    ranks = {y: i for i, y in enumerate(sorted(y for _, y in points))}
    start = 0
    for size in sizes:
        require([ranks[y] for _, y in points[start:start+size]] ==
                list(reversed(range(start, start+size))), "Incorrect decreasing block")
        start += size
    points = examples["two_disjoint_six_caps"]
    require(len(points) == 19, "Incorrect example size")
    for path in ((6, 7, 8, 0, 1, 2), (9, 10, 11, 3, 4, 5)):
        cap = [points[i] for i in path]
        require(all(a[0] < b[0] for a, b in zip(cap, cap[1:])) and
                all(det(*t) < 0 for t in combinations(cap, 3)), "Invalid disjoint six-cap")
    for swap, count, hitting_size in ((False, 99, 2), (True, 15, 1)):
        ordered = sorted((y, x) if swap else (x, y) for x, y in points)
        caps = [frozenset(t) for t in combinations(range(len(ordered)), 6)
                if all(det(ordered[a], ordered[b], ordered[c]) < 0
                       for a, b, c in zip(t, t[1:], t[2:]))]
        minimum = next(k for k in range(len(ordered) + 1)
                       if any(all(not cap.isdisjoint(hit) for cap in caps)
                              for hit in combinations(range(len(ordered)), k)))
        require((len(caps), minimum) == (count, hitting_size), "Incorrect six-cap statistics")
    print("Verified integer examples with four disjoint endings, five separated triples, "
          "and two disjoint full six-caps.")


def main():
    if not EXAMPLES.is_file() or not all(
        Path(__file__).with_name(filename).is_file() for filename, _, _ in CERTIFICATES
    ):
        raise SystemExit("The standalone terminal-array check requires the original certificates and examples.")
    six_blocks, five_blocks = CERTIFICATES
    replay(*six_blocks)
    print("Six increasingly matched decreasing triples are impossible in all compatible orders.")
    replay(*five_blocks)
    print("Five such triples are impossible when the first ends a horizontal six-cap.")
    check_examples()


if __name__ == "__main__":
    main()
