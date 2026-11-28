"""Exhaust every location of one vertex of a 33-point coordinate configuration."""

import argparse
from fractions import Fraction
from itertools import combinations
import json
from math import lcm
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from exchange_78.exchanges import det
from heptagon_extensions.core_exchanges.order_type_deletions import verified_rings
from heptagon_extensions.count_polygons import polygon_counts


def cross(a, b):
    return a[0]*b[1] - a[1]*b[0]


def difference(a, b):
    return a[0]-b[0], a[1]-b[1]


def load(path):
    points = [tuple(map(Fraction, row.split('#')[0].split())) for row in path.read_text().splitlines()
              if row.split('#')[0].strip()]
    assert len(points) == len(set(points))
    assert all(det(*triple) for triple in combinations(points, 3))
    return points


def cells(lines):
    """Emit the two adjacent sign vectors at each open arrangement edge."""
    for i, (p, u) in enumerate(lines):
        signs = 0
        events = {}
        for j, (q, v) in enumerate(lines):
            if j == i:
                continue
            slope, constant = cross(v, u), cross(v, difference(p, q))
            if slope < 0 or (slope == 0 and constant > 0):
                signs |= 1 << j
            if slope:
                t = Fraction(-constant, slope)
                events[t] = events.get(t, 0) | (1 << j)
            else:
                assert constant
        lo = None
        for hi in sorted(events):
            yield signs, i, lo, hi, -1
            yield signs | (1 << i), i, lo, hi, 1
            signs ^= events[hi]
            lo = hi
        yield signs, i, lo, None, -1
        yield signs | (1 << i), i, lo, None, 1


def realize(lines, cell):
    signs, i, lo, hi, side = cell
    p, u = lines[i]
    if lo is None:
        t = hi-1 if hi is not None else 0
    else:
        t = lo+1 if hi is None else (lo+hi)/2
    midpoint = (p[0]+t*u[0], p[1]+t*u[1])
    normal = (-side*u[1], side*u[0])
    step = Fraction(1)
    for j, (q, v) in enumerate(lines):
        if j != i:
            value, rate = cross(v, difference(midpoint, q)), cross(v, normal)
            assert value
            if rate:
                step = min(step, abs(value/rate)/2)
    sample = (midpoint[0]+step*normal[0], midpoint[1]+step*normal[1])
    actual = sum(1 << j for j, (q, v) in enumerate(lines)
                 if cross(v, difference(sample, q)) > 0)
    assert actual == signs and all(cross(v, difference(sample, q)) for q, v in lines)
    return sample


def visibility_rules(ring, pair_id):
    """Return the three literals certifying that exactly one edge is visible."""
    edges = list(zip(ring, ring[1:]+ring[:1]))
    for j, edge in enumerate(edges):
        pos = neg = 0
        for a, b in [edges[j-1], edge, edges[(j+1) % len(edges)]]:
            bit = 1 << pair_id[min(a,b), max(a,b)]
            if (a < b) != ((a,b) == edge):
                pos |= bit
            else:
                neg |= bit
        yield pos, neg


def prepare(points):
    pairs = list(combinations(range(len(points)), 2))
    pair_id = {pair: i for i, pair in enumerate(pairs)}
    lines = [(points[i], difference(points[j], points[i])) for i, j in pairs]
    rings = verified_rings(points, (6,))[6]
    rules = {}
    for ring in rings:
        for pos, neg in visibility_rules(ring, pair_id):
            rules.setdefault((pos, neg), ring)
    return lines, rings, rules


def sweep(points, label, stop=None):
    """Sweep replacements for a label, or insert a new label at len(points)."""
    retained = points[:label]+points[label+1:]
    counts = polygon_counts(retained)
    assert not counts[7]
    lines, rings, rules = prepare(retained)
    assert len(rings) == counts[6]
    todo = list(rules)
    Random(33_497+label).shuffle(todo)
    learned = []
    seen = set()
    for visit, cell in enumerate(cells(lines)):
        if stop is not None and visit % 4096 == 0 and stop.exists():
            return None
        mask = cell[0]
        if mask in seen:
            continue
        seen.add(mask)
        if any(mask & pos == pos and not mask & neg for pos, neg in learned):
            continue
        for i, (pos, neg) in enumerate(todo):
            if mask & pos == pos and not mask & neg:
                learned.insert(0, (pos, neg))
                todo[i] = todo[-1]
                todo.pop()
                break
        else:
            sample = realize(lines, cell)
            assert not polygon_counts([*retained, sample])[7]
            return dict(label=label, cells_visited=len(seen), witness=list(map(str,sample)))
    return dict(label=label, cells=len(seen), hexagons=len(rings),
                rules_used=len(learned), witness=None)


def run(args):
    points = load(args.input)
    scale = lcm(*(v.denominator for p in points for v in p))
    points = [tuple(int(v*scale) for v in p) for p in points]
    assert len(points) == 33 and polygon_counts(points)[7] == 1
    ears = [i for i in range(33) if not polygon_counts(points[:i]+points[i+1:])[7]]
    assert len(ears) == 7
    labels = args.labels if args.labels else ears
    assert set(labels) <= set(ears)
    spec = dict(points=[list(map(str,p)) for p in points], labels=labels, scale=scale)
    state = dict(case=spec, rows=[])
    if args.output.exists() and not args.replay:
        state = json.loads(args.output.read_bytes())
        assert state['case'] == spec
    recorded = {row['label']: row for row in state['rows']}
    for label in labels:
        if args.stop and args.stop.exists():
            break
        if label in recorded:
            continue
        row = sweep(points, label, args.stop)
        if row is None:
            break
        print(json.dumps(row),flush=True)
        state['rows'].append(row)
        if not args.replay:
            temporary = args.output.with_suffix('.tmp')
            temporary.write_text(json.dumps(state, separators=(',', ':'))+'\n')
            temporary.replace(args.output)
        if row['witness']:
            break
    if args.replay:
        assert state == json.loads(args.output.read_bytes())


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('input', type=Path)
    p.add_argument('--labels', type=int, nargs='+')
    p.add_argument('--output', type=Path, required=True)
    p.add_argument('--stop', type=Path)
    p.add_argument('--replay', action='store_true')
    run(p.parse_args())
