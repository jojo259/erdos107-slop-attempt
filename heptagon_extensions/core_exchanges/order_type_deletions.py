"""Generate or replay two-point obstructions while all 31 old coordinates may move."""

from array import array
import argparse
from collections import defaultdict
import gzip
import json
from itertools import chain,combinations
from pathlib import Path
from random import Random
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]))
from exchange_78.central_directions.verify import seeds
from exchange_78.central_forks.outer_pairs import compact_proof
from exchange_78.exchanges import ORIGINALS, det
from triangular_groups.terminal_array import check_inference


PAIR_ARCHIVE = ORIGINALS / "heptagon_33_investigation.zip"


def side_masks(points):
    """Index the points strictly left of each directed line."""
    masks = {}
    for a, b in combinations(range(len(points)), 2):
        positive = negative = 0
        for i, point in enumerate(points):
            turn = det(points[a], points[b], point)
            if turn > 0:
                positive |= 1 << i
            elif turn < 0:
                negative |= 1 << i
        masks[a, b], masks[b, a] = positive, negative
    return masks


def hull(indices, sides):
    """Return the counterclockwise hull of lexicographically sorted labels."""
    def chain(order):
        vertices = []
        for point in order:
            while len(vertices) >= 2 and not sides[vertices[-2], vertices[-1]] & (1 << point):
                vertices.pop()
            vertices.append(point)
        return vertices[:-1]

    return tuple(chain(indices) + chain(reversed(indices)))


def convex_subsets(points, sides):
    """Yield convex subsets of sizes five through seven in archive order."""
    size = len(points)
    extensions = defaultdict(int)
    for a, b, c, d in combinations(range(size), 4):
        signs = (sides[b, c] >> d & 1, sides[c, a] >> d & 1,
                 sides[a, b] >> d & 1, sides[b, a] >> c & 1)
        if sum(signs) == 2:
            extensions[a, b, c] |= 1 << d

    def extend(chosen, remaining):
        if len(chosen) >= 5:
            yield chosen
        if len(chosen) == 7:
            return
        pairs = tuple(combinations(chosen, 2))
        while remaining:
            bit = remaining & -remaining
            point = bit.bit_length() - 1
            remaining ^= bit
            following = remaining
            for a, b in pairs:
                following &= extensions[a, b, point]
            yield from extend(chosen + (point,), following)

    return extend((), (1 << size) - 1)


def pair_formula(points, rings, deleted, fixed=None):
    """Load the historical two-point formula only for legacy searches."""
    archive = str(PAIR_ARCHIVE)
    if archive not in sys.path:
        sys.path.insert(0, archive)
    from two_moves import pair_formula as archived_pair_formula
    return archived_pair_formula(points, rings, deleted, fixed)


def verified_rings(points, sizes=(5,6)):
    sides = side_masks(points)
    rings = {size:[] for size in sizes}
    subsets = convex_subsets(points,sides)
    if 4 in rings:
        four = (q for q in combinations(range(len(points)),4)
                if sum(bool(sides[a,b] & (1 << c)) for a,b,c in combinations(q,3)) % 2 == 0)
        subsets = chain(four,subsets)
    for subset in subsets:
        if len(subset) not in rings:
            continue
        boundary = hull(sorted(subset,key=points.__getitem__),sides)
        start = boundary.index(min(subset))
        boundary = boundary[start:]+boundary[:start]
        assert len(boundary) == len(set(boundary)) == len(subset)
        for a,b in zip(boundary,boundary[1:]+boundary[:1]):
            assert all(sides[a,b] & (1 << v) for v in boundary if v != a and v != b)
        rings[len(subset)].append(boundary)
    return rings


def selected_rings(rings, removed, limit):
    selected = [ring for ring in rings[5] if removed not in ring]
    if limit and limit < len(selected):
        selected = Random(33_000+removed).sample(selected,limit)
    return {5:selected,6:rings[6]}


def verify(formula, proof):
    assert proof and proof[-1][0] == []
    clauses = list(formula.clauses)
    # Only a small portion of the generated premises occurs in the final derivation.
    for hint in {h for _,hints in proof for h in hints if h < len(formula.clauses)}:
        clauses[hint] = frozenset(clauses[hint])
    for claim,hints in proof:
        check_inference(clauses,claim,hints,range(1,formula.variables+1))
        clauses.append(frozenset(claim))


def attempt(binary, formula, budget, keep_model=False):
    payload = array('i',[formula.variables,len(formula.clauses),budget])
    for row in formula.clauses:
        payload.append(len(row))
        payload.extend(row)
    out = subprocess.run([str(binary)],input=payload.tobytes(),capture_output=True,check=True)
    result = array('i')
    result.frombytes(out.stdout)
    status, conflicts = result[:2]
    if status == 2:
        return status, conflicts, compact_proof(result, len(formula.clauses))
    if status == 1 and keep_model:
        values = [False, *(v > 0 for v in result[2:])]
        assert len(values) == formula.variables + 1
        assert all(any(values[abs(v)] == (v > 0) for v in row) for row in formula.clauses)
        return status, conflicts, values
    return status, conflicts, None


def run(points, name, indices, solver, destination):
    rings = verified_rings(points)
    for removed in indices:
        target = destination/f'{name}_{removed:02}.json.gz'
        if target.is_file():
            data = json.loads(gzip.decompress(target.read_bytes()))
            assert data['seed'] == name and data['removed'] == removed
            formula = pair_formula(points,selected_rings(rings,removed,data['pentagons']),(removed,))
            verify(formula,data['proof'])
            print(name,removed,'replayed',len(data['proof']),'derivations',flush=True)
            del formula
        elif solver:
            for limit,budget in [(2400,9000),(0,36000)]:
                formula = pair_formula(points,selected_rings(rings,removed,limit),(removed,))
                status,conflicts,proof = attempt(solver,formula,budget)
                print(name,removed,limit,'pentagon limit, status',status,'conflicts',conflicts,flush=True)
                if proof:
                    verify(formula,proof)
                    data = dict(seed=name,removed=removed,pentagons=limit,proof=proof)
                    compressed = gzip.compress(json.dumps(data,separators=(',',':')).encode(),mtime=0)
                    tmp = target.with_suffix('.tmp')
                    tmp.write_bytes(compressed)
                    tmp.replace(target)
                    del formula
                    break
                del formula
        else:
            raise FileNotFoundError(target)


if __name__ == '__main__':
    if not PAIR_ARCHIVE.is_file():
        raise SystemExit("The standalone deletion search requires the original two-point formula archive.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('seed',choices=list(seeds()))
    parser.add_argument('--indices',type=int,nargs='+',default=list(range(32)))
    parser.add_argument('--solver',type=Path)
    parser.add_argument('--directory',type=Path,default=HERE/'order_type_proofs')
    args = parser.parse_args()
    assert all(0 <= i < 32 for i in args.indices)
    if args.solver:
        args.directory.mkdir(exist_ok=True)
    run(seeds()[args.seed],args.seed,args.indices,args.solver.resolve() if args.solver else None,args.directory)
