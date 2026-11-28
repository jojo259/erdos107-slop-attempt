"""Search the unrestricted 32-point hull chart, the balanced 31-point chart, or a fixed prefix."""

import argparse
from array import array
from functools import cache
import gzip
from itertools import combinations
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from exchange_78.central_forks.outer_pairs import compact_proof
from exchange_78.exchanges import det
from triangular_groups.terminal_array import check_inference


def formula(n, cup_max, cap_max, prefix=(), with_variables=False, target=7):
    variables = {}
    rows = []
    def var(key):
        if key not in variables:
            variables[key] = len(variables)+1
        return variables[key]
    turns = {t:var(t) for t in combinations(range(n),3)}
    for q in combinations(range(n),4):
        packet = [turns[t] for t in combinations(q,3)]
        for a,b,c in combinations(packet,3):
            rows.extend(([-a,b,-c],[a,-b,c]))
    for i,j,k in combinations(range(len(prefix)),3):
        value = det(prefix[i],prefix[j],prefix[k])
        assert value
        rows.append([turns[i,j,k] if value>0 else -turns[i,j,k]])
    forbid_polygons(n, turns, var, rows, cup_max, cap_max, target)
    return len(variables),rows,variables if with_variables else turns


def forbid_polygons(n, turns, var, rows, cup_max, cap_max, target, retained=None, allowed_cups=()):
    """Propagate chain witnesses, with an optional retained-vertex mask."""
    @cache
    def along(h,j,k,length,sign):
        if length == 3 and retained is None:
            return turns[h,j,k]*sign
        return var(('along',h,j,k,length,sign))
    @cache
    def between(h,k,length,sign):
        return var(('between',h,k,length,sign))
    for color,limit in ((1,cup_max),(-1,cap_max)):
        for h,j,k in combinations(range(n),3):
            if retained is not None:
                rows.append([-retained[h], -retained[j], -retained[k], -color * turns[h,j,k],
                             along(h,j,k,3,color)])
            for length in range(3,min(limit,j-h+2)+1):
                rows.append([-along(h,j,k,length,color),between(h,k,length,color)])
        for h,i,j,k in combinations(range(n),4):
            last = color*turns[i,j,k]
            for length in range(4,min(limit+1,i-h+3)+1):
                row = [-along(h,i,j,length-1,color),-last]
                if retained is not None:
                    row.append(-retained[k])
                if length <= limit:
                    row.append(along(h,j,k,length,color))
                rows.append(row)
    for h,k in combinations(range(n),2):
        for cup in range(3,cup_max+1):
            cap = target+2-cup
            if cup not in allowed_cups and 3 <= cap <= cap_max and k-h+1 >= max(cup,cap):
                rows.append([-between(h,k,cup,1),-between(h,k,cap,-1)])
    return between


def check_geometry(points, limits):
    n = len(points)
    size, rows, variables = formula(n,*limits,with_variables=True)
    signs = {t:1 if det(*(points[i] for i in t)) > 0 else -1
             for t in combinations(range(n),3)}
    values = {}
    for sign in (1,-1):
        for h in range(n):
            for j in range(h+1,n):
                for k in range(j+1,n):
                    best = max((2 if i==h else values['along',h,i,j,sign]
                                for i in range(h,j) if signs[i,j,k] == sign),default=0)
                    length = best+1 if best else 0
                    values['along',h,j,k,sign] = length
                    key = ('between',h,k,sign)
                    values[key] = max(values.get(key,0),length)
    bits = [False]*(size+1)
    for t,v in variables.items():
        if isinstance(t[0],int):
            bits[v] = signs[t] == 1
        else:
            bits[v] = values.get((*t[:-2],t[-1]),0) >= t[-2]
    assert all(any(bits[abs(lit)] == (lit>0) for lit in row) for row in rows)
    print(f'Exact {n}-point configuration satisfies all {len(rows):,} clauses at limits {limits}.')


def replay(rows,size,proof):
    assert proof and proof[-1][0] == []
    for hint in {h for _,hs in proof for h in hs if h < len(rows)}:
        rows[hint] = frozenset(rows[hint])
    for claim,hints in proof:
        check_inference(rows,claim,hints,range(1,size+1))
        rows.append(frozenset(claim))


def solve(n,limits,prefix,solver,budget,target):
    size,rows,turns = formula(n,*limits,prefix)
    flags = dict(n=n,limits=list(limits),prefix=list(map(list,prefix)))
    if target.is_file():
        data = json.loads(gzip.decompress(target.read_bytes()))
        assert data['case'] == flags
        if 'proof' in data:
            replay(rows,size,data['proof'])
            print('Replayed',len(data['proof']),'derivations.',flush=True)
            return
    if not solver:
        raise ValueError('Provide a solver to generate a result')
    print(n,limits,len(prefix),'fixed leading points,',size,'variables,',len(rows),'clauses.',flush=True)
    payload = array('i',[size,len(rows),budget])
    for row in rows:
        payload.append(len(row))
        payload.extend(row)
    out = subprocess.run([str(solver)],input=payload.tobytes(),capture_output=True,check=True)
    data = array('i')
    data.frombytes(out.stdout)
    status,conflicts = data[:2]
    result = dict(case=flags,conflicts=conflicts,budget=budget)
    if status == 2:
        result['proof'] = compact_proof(data,len(rows))
        replay(rows,size,result['proof'])
    elif status == 1:
        assert all(any((lit>0) == (data[abs(lit)+1]>0) for lit in row) for row in rows)
        result['positive_triples'] = [t for t,v in turns.items() if data[v+1] > 0]
    else:
        result['unknown'] = True
    target.write_bytes(gzip.compress(json.dumps(result,separators=(',',':')).encode(),mtime=0))
    print(('Undecided','Abstract sign assignment','Verified contradiction')[status],conflicts,'conflicts.',flush=True)


if __name__ == '__main__':
    from exchange_78.central_directions.verify import AFFINE, available_seed_names, seeds

    has_balanced_example = 'line_obstruction_32' in available_seed_names()
    geometry_modes = 'hull or balanced mode' if has_balanced_example else 'hull mode only'
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mode',choices=('hull','balanced'),required=True)
    parser.add_argument('--prefix',type=int,default=0,
                        help=f'use this many points from the exact example ({geometry_modes})')
    parser.add_argument('--solver',type=Path)
    parser.add_argument('--budget',type=int,default=40000)
    parser.add_argument('--output',type=Path)
    parser.add_argument('--check-geometry',action='store_true',
                        help=f'test the encoding on an exact example ({geometry_modes})')
    args = parser.parse_args()
    pts = []
    if args.prefix or args.check_geometry:
        if args.mode == 'hull':
            from hull_edge_splits.verify import seven_point_threshold_example
            pts = seven_point_threshold_example(6)
        else:
            if not has_balanced_example:
                parser.error('--prefix and --check-geometry are available only in hull mode with the included data')
            x,y,omit,_ = AFFINE['line_obstruction_32']
            seed = seeds(('line_obstruction_32',))['line_obstruction_32']
            pts = sorted((x*a+y*b,-y*a+x*b) for i,(a,b) in enumerate(seed) if i not in omit)
        if args.check_geometry:
            check_geometry(pts,(6,5) if args.mode=='hull' else (5,5))
            sys.exit(0)
        assert 0 < args.prefix <= len(pts)
        pts = pts[:args.prefix]
    if args.output is None:
        parser.error('Supply --output for a search or replay')
    solve(32 if args.mode=='hull' else 31,(6,5) if args.mode=='hull' else (5,5),pts,
          args.solver.resolve() if args.solver else None,args.budget,args.output)
