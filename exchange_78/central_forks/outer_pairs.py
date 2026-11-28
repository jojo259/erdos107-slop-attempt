"""Test a five-cup and five-cap on each of the two outermost edges."""

import argparse
from array import array
from functools import cache
import gzip
from itertools import combinations
import json
from pathlib import Path
import subprocess


def formula(n, tight=0, same=False):
    vertices = range(n)
    turns = {t: i for i, t in enumerate(combinations(vertices, 3), 1)}
    count = len(turns)
    clauses = [[turns[0, 1, n - 1]]]
    if same:
        first, last = turns[0, 1, 2], turns[n - 3, n - 2, n - 1]
        clauses.extend(([-first, last], [first, -last]))
    inside = {}
    for q in combinations(vertices, 4):
        packet = [turns[t] for t in combinations(q, 3)]
        for a, b, c in combinations(packet, 3):
            clauses.extend(([-a, b, -c], [a, -b, c]))
        count += 1
        inside[q] = count
        for cut in (0, 2):
            forbidden = [(-v if i < cut else v) for i, v in enumerate(packet)]
            clauses.extend(([-count, *forbidden], [-count, *(-v for v in forbidden)]))
    for seq in combinations(vertices, 6):
        chain = [turns[t] for t in zip(seq, seq[1:], seq[2:])]
        clauses.extend((chain, [-v for v in chain]))
    for seq in combinations(vertices, 7):
        clauses.append([inside[q] for q in combinations(seq, 4)])
    for reverse in (False, True):
        for sign in (-1, 1):
            options = []
            for triple in combinations(range(2, n), 3):
                seq = (0, 1, *triple)
                if reverse:
                    seq = tuple(n - 1 - v for v in reversed(seq))
                count += 1
                options.append(count)
                for t in zip(seq, seq[1:], seq[2:]):
                    clauses.append([-count, sign * turns[t]])
            clauses.append(options)

    def fresh():
        nonlocal count
        count += 1
        return count

    @cache
    def rank(a, b, sign, length):
        """A true variable witnesses at least length edges starting in this direction."""
        assert length >= 2
        v = fresh()
        options = []
        for c in (range(b + 1, n) if a < b else range(b - 1, -1, -1)):
            turn = sign * turns[tuple(sorted((a, b, c)))]
            if length == 2:
                options.append(turn)
            else:
                w = fresh()
                clauses.extend(([-w, turn], [-w, rank(b, c, sign, length - 1)]))
                options.append(w)
        clauses.append([-v, *options])
        return v

    @cache
    def cell(a, b, r, h):
        v = fresh()
        for sign, length in ((1, r), (-1, h)):
            if length > 1:
                clauses.append([-v, rank(a, b, sign, length)])
        return v

    if tight in (2, 3):
        # The second incoming ideal has just (1,1). At the third point
        # it has one more cell, selected by the extreme triple's sign.
        for order in (list(vertices), list(reversed(vertices))):
            for r, h in ((4, 3), (3, 4)):
                clauses.append([cell(order[1], j, r, h) for j in order[2:]])
            if tight == 3:
                turn = turns[tuple(sorted(order[:3]))]
                for guard, r, h in ((turn, 4, 3), (turn, 2, 4),
                                    (-turn, 3, 4), (-turn, 4, 2)):
                    clauses.append([-guard, *(cell(order[2], j, r, h) for j in order[3:])])
    else:
        for q in sorted(set(range(tight)) | set(range(n - tight, n))):
            for r in range(1, 5):
                for h in range(1, 5):
                    forward = [cell(q, j, r, h) for j in range(q + 1, n)]
                    backward = [cell(q, i, 5 - r, 5 - h) for i in range(q)]
                    clauses.append(forward + backward)
    return count, clauses, turns


def compact_proof(data, original):
    steps = []
    cursor = 3
    for _ in range(data[2]):
        vectors = []
        for _ in range(2):
            size = data[cursor]
            cursor += 1
            vectors.append(list(data[cursor:cursor + size]))
            cursor += size
        steps.append(vectors)
    assert cursor == len(data) and steps[-1][0] == []
    needed = {len(steps) - 1}
    for i in reversed(range(len(steps))):
        if i in needed:
            needed.update(h - original for h in steps[i][1] if h >= original)
    kept = sorted(needed)
    remap = {old: original + new for new, old in enumerate(kept)}
    return [[steps[i][0], [h if h < original else remap[h - original] for h in steps[i][1]]]
            for i in kept]


def run(n, solver, budget, tight=0, same=False, save=False):
    count, clauses, turns = formula(n, tight, same)
    payload = array('i', [count, len(clauses), budget])
    for clause in clauses:
        payload.append(len(clause))
        payload.extend(clause)
    result = subprocess.run([solver], input=payload.tobytes(), capture_output=True, check=True)
    out = array('i')
    out.frombytes(result.stdout)
    print(n, ['unknown', 'sat', 'unsat'][out[0]], out[1], 'conflicts', flush=True)
    if save:
        assert out[0] == 2 and not same
        proof = compact_proof(out, len(clauses))
        target = Path(__file__).with_name(f'outer_{n}_{tight}.json.gz')
        target.write_bytes(gzip.compress(json.dumps(proof, separators=(',', ':')).encode(), mtime=0))
        print(len(proof), 'retained derivations', target.stat().st_size, 'bytes', flush=True)
    if out[0] == 1:
        assignment = out[2:]
        assert len(assignment) == count
        assert all(any(assignment[abs(v) - 1] == (1 if v > 0 else -1) for v in c) for c in clauses)
        return {t: assignment[i - 1] for t, i in turns.items()}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('solver', type=Path)
    parser.add_argument('sizes', type=int, nargs='+')
    parser.add_argument('--budget', type=int, default=10000)
    parser.add_argument('--tight', type=int, default=0)
    parser.add_argument('--same', action='store_true')
    parser.add_argument('--save', action='store_true', help='save a trimmed unsatisfiability proof')
    args = parser.parse_args()
    for size in args.sizes:
        assert 8 <= size <= 32 and 0 <= args.tight <= size
        signs = run(size, args.solver, args.budget, args.tight, args.same, args.save)
        if signs is not None:
            for reverse in (False, True):
                for sign in (-1, 1):
                    candidates = [s for s in combinations(range(size), 5) if
                                  (s[-2:] == (size - 2, size - 1) if reverse else s[:2] == (0, 1)) and
                                  all(signs[t] == sign for t in zip(s, s[1:], s[2:]))]
                    print('left' if not reverse else 'right', sign, candidates[0])
