"""Add free points while allowing a fixed old order type to move."""

import argparse
import gzip
from itertools import combinations, product
import json
from math import prod
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from exchange_78.central_directions.verify import available_seed_names, seeds
from exchange_78.exchanges import det
from heptagon_extensions.core_exchanges.order_type_deletions import attempt,verified_rings
from heptagon_extensions.global_chains import replay
from heptagon_extensions.single_vertex_cells import load


class Extension:
    def __init__(self,retained,add,origins=None,*,on_clause=None,on_variable=None):
        self.variables = 1
        self.clauses = [(1,)]
        self.origins = origins
        self.on_clause = on_clause
        self.on_variable = on_variable
        n = len(retained)
        all_labels = range(n+add)
        extra = tuple(range(n,n+add))
        turns = {t:(1 if det(*(retained[i] for i in t))>0 else -1)
                 for t in combinations(range(n),3)}
        self.mixed_turns = {t:self.variable((t,)) for t in combinations(all_labels,3) if t[-1]>=n}
        turns.update(self.mixed_turns)

        def turn(a,b,c):
            v = turns[tuple(sorted((a,b,c)))]
            return -v if ((a>b)+(a>c)+(b>c))%2 else v

        def context(triples):
            return () if origins is None else tuple(tuple(sorted(t)) for t in triples if max(t)<n)

        # The embedded old signs automatically satisfy purely old circuits.
        convex = {}
        for q in combinations(all_labels,4):
            if q[-1]<n:
                continue
            triples = tuple(combinations(q,3))
            required = context(triples)
            signs = [turns[t] for t in triples]
            circuit = [s if i%2 else -s for i,s in enumerate(signs)]
            self.clause(circuit,required,(1,*q))
            self.clause((-s for s in circuit),required,(2,*q))
            convex[q] = self.parity(signs,required,triples)

        # Fold rays at a pivot into a common half-plane with one reference ray.
        for p in all_labels:
            ref = 0 if p else 1
            others = [i for i in all_labels if i not in (p,ref)]
            before = {}
            fixed_context = {}
            for a,b in combinations(others,2):
                triples = ((p,ref,a),(p,ref,b),(p,a,b))
                required = context(triples)
                mark = self.variables
                before[a,b] = self.parity([turn(*t) for t in triples],required,triples)
                if required and self.variables==mark:
                    fixed_context[a,b] = required
            for a,b,c in combinations(others,3):
                x,y,z = before[a,b],before[b,c],before[a,c]
                required = (*fixed_context.get((a,b),()),*fixed_context.get((b,c),()),
                            *fixed_context.get((a,c),()))
                self.clause((-x,-y,z),required,(3,p,ref,a,b,c))
                self.clause((x,y,-z),required,(4,p,ref,a,b,c))

        rings = verified_rings(retained,tuple(range(max(4,7-add),7)))
        for old_size in range(7-add,4):
            rings[old_size] = combinations(range(n),old_size)
        for count in range(1,add+1):
            for old in rings[7-count]:
                required = context((a,b,c) for a,b in zip(old,old[1:]+old[:1])
                                   for c in old if c not in (a,b)) if len(old)>3 else ()
                for new in combinations(extra,count):
                    full = tuple(sorted((*old,*new)))
                    self.clause((-convex[t] for t in combinations(full,4) if t[-1]>=n),required,(5,*full))

    def variable(self,factors):
        self.variables += 1
        if self.on_variable is not None:
            self.on_variable(self.variables,factors)
        return self.variables

    def clause(self,terms,required=(),reason=(0,)):
        row = tuple(dict.fromkeys(t for t in terms if t!=-1))
        if 1 not in row and all(-t not in row for t in row):
            if self.origins is not None and required:
                self.origins[len(self.clauses)] = required
            if self.on_clause is not None:
                self.on_clause(len(self.clauses),reason)
            self.clauses.append(row)

    def parity(self,literals,required,factors):
        """Return a literal true when the product of the given signs is positive."""
        fixed = prod(v for v in literals if abs(v)==1)
        free = [v for v in literals if abs(v)>1]
        if len(free)<2:
            return fixed*(free[0] if free else 1)
        flag = self.variable(factors)
        for values in product((-1,1),repeat=len(free)):
            self.clause([*(-s*v for s,v in zip(values,free)),fixed*prod(values)*flag],required)
        return flag


def replay_result(form,retained,proof,output):
    replay(form.clauses,form.variables,proof)
    if output:
        used = sorted({t for _,hints in proof for h in hints for t in form.origins.get(h,())})
        signs = [[*t,1 if det(*(retained[i] for i in t))>0 else -1] for t in used]
        report = dict(points=len(retained),steps=len(proof),signs=signs)
        output.write_text(json.dumps(report,separators=(',',':'))+'\n')
        print(len(used),'old turn signs suffice.',flush=True)


def run(args):
    seed = args.seed
    if args.points:
        points = load(args.points)
        # Explicit coordinate files used this seed label in the archived proof metadata.
        seed = seed or 'line_obstruction_32'
    else:
        if seed is None:
            names = available_seed_names()
            seed = 'line_obstruction_32' if 'line_obstruction_32' in names else 'sharp_32'
        points = seeds((seed,))[seed]
    erased = sorted(set(args.delete))
    assert len(erased)==len(args.delete) and all(0<=i<len(points) for i in erased)
    retained = [p for i,p in enumerate(points) if i not in erased]
    add = 33-len(retained)
    assert 2 <= add <= 6
    if args.points:
        from heptagon_extensions.count_polygons import polygon_counts
        assert not polygon_counts(retained)[7]
    case = dict(seed=seed, deleted=erased, points=[list(map(str,p)) for p in retained])
    f = Extension(retained,add,{} if args.support else None)
    print(f.variables,'variables',len(f.clauses),'clauses for',erased,flush=True)
    if args.output.exists():
        d = json.loads(gzip.decompress(args.output.read_bytes()))
        assert d['case']==case
        if d['status']==2:
            replay_result(f,retained,d['proof'],args.support)
            print('Replayed',len(d['proof']),'derivations.',flush=True)
            return
        if 'positive_mixed_triples' in d:
            print('Abstract extension already saved.',flush=True)
            return
    if args.solver is None:
        raise ValueError('Supply --solver to generate a certificate.')
    status,conflicts,evidence = attempt(args.solver.resolve(),f,args.budget,keep_model=True)
    d = dict(case=case,status=status,conflicts=conflicts)
    if status==2:
        replay_result(f,retained,evidence,args.support)
        d['proof'] = evidence
    if status==1:
        d['positive_mixed_triples'] = [t for t,v in f.mixed_turns.items() if evidence[v]]
    print('Status',status,'conflicts',conflicts,'checked derivations',len(d.get('proof',())),flush=True)
    temp = args.output.with_suffix('.tmp')
    temp.write_bytes(gzip.compress(json.dumps(d,separators=(',',':')).encode(),mtime=0))
    temp.replace(args.output)


if __name__=='__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--seed',choices=available_seed_names())
    p.add_argument('--points',type=Path)
    p.add_argument('--delete',type=int,nargs='*',required=True,
                   help='indices to remove, or no indices to retain the whole input')
    p.add_argument('--solver',type=Path)
    p.add_argument('--support',type=Path,help='record the old orientation signs used by the proof')
    p.add_argument('--budget',type=int,default=180000)
    p.add_argument('--output',type=Path,required=True)
    run(p.parse_args())
