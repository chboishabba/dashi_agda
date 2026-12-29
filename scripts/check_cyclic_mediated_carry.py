#!/usr/bin/env python3
"""Simultaneous original indexed gate equations; no topological order assumed.
Finite selected affine law only. Reuses branching row algebra and donor solver.
"""
from itertools import product
from collections import Counter
import numpy as np
from check_branching_mediated_carry import add, evaluate
from check_mediated_carry_fibre import solve, selected, edges


def acquire(cells,gates,demands):
    # cells: node -> three original coordinate IDs
    # gate: (six node ports, face coordinate ID, output node)
    keys=tuple(dict.fromkeys([k for cell in cells.values() for k in cell]+[f for _,f,_ in gates]))
    rows=[];rhs=[];labels=[]
    for i,(ports,face,out) in enumerate(gates):
        assert len(ports)==6 and len(cells[out])==3
        for j,k in enumerate(cells[out]):
            row={k:1}
            if j==2:add(row,{face:1},-1)
            else:
                for p in ports[:3]:add(row,{cells[p][j]:1},-1)
            rows.append(row);rhs.append(0);labels.append(('gate',i,j))
    for i,(row,b) in enumerate(demands):
        assert set(row)<=set(keys)
        rows.append(row);rhs.append(b%3);labels.append(('demand',i))
    A=np.array([[row.get(k,0) for k in keys] for row in rows],dtype=np.int64).reshape(len(rows),len(keys))
    b=np.array(rhs,dtype=np.int64)
    result,dual=solve(A,b,len(keys))
    if result is None:
        witness={label:int(c) for label,c in zip(labels,dual) if c}
        assert not np.any(dual@A%3) and dual@b%3
        return keys,None,witness
    z,B=result
    # Rows of B use actual free original coordinates as their parameters.
    free=[int(np.flatnonzero(r)[-1]) for r in B]
    assert np.array_equal(B[:,free],np.eye(len(B),dtype=np.int64))
    return keys,(z,B,free),None


def valid(cells,gates,demands,v):
    # Independent direct original local-law replay, not generated rows.
    for ports,face,out in gates:
        loc=np.array([v[k] for p in ports for k in cells[p]]+[v[face]],dtype=np.int64)
        if not np.array_equal(selected(edges(loc)),[v[k] for k in cells[out]]):return False
    return all(evaluate(row,v)==b%3 for row,b in demands)


def main():
    rng=np.random.default_rng(369);counts=Counter();checked=0;reopens=0
    cells={i:tuple((i,j) for j in range(3)) for i in range(2)}
    fixed=[(('face',i),i%3) for i in range(2)]
    for trial in range(100):
        # Two mutually recursive output nodes; arbitrary repeated ports.
        gates=[]
        for i in range(2):
            ports=(1-i,)+tuple(map(int,rng.integers(0,2,5)))
            gates.append((ports,fixed[i][0],i))
        demands=[({k:1},v) for k,v in fixed]
        if trial%3==0:demands.append(({cells[0][0]:1},trial%3))
        if trial%5==0:demands.append(({cells[1][1]:1},1))
        keys,packet,dual=acquire(cells,gates,demands)
        ref=set()
        for x in product(range(3),repeat=6):
            v=dict(zip(sum((cells[i] for i in range(2)),()),x));v.update(fixed)
            if valid(cells,gates,demands,v):ref.add(tuple(v[k] for k in keys))
        checked+=3**6;counts[len(ref)]+=1
        if packet is None:assert not ref and dual;continue
        z,B,free=packet;assert len(ref)==3**len(B)
        got=set()
        for t in product(range(3),repeat=len(B)):
            x=(z+np.array(t,dtype=np.int64)@B)%3
            assert tuple(x[free])==t
            assert valid(cells,gates,demands,dict(zip(keys,x)))
            got.add(tuple(x));reopens+=1
        assert got==ref
    print('PASS 100 cyclic shared-ID networks;',checked,'exhaustive assignments;',reopens,'exact reopens; fibre sizes',dict(sorted(counts.items())))
    # Explicit feedback contradiction involves original gate rows, not a duplicate demand.
    cells={i:tuple((i,j) for j in range(3)) for i in range(2)}
    gates=[((0,1,1,0,0,0),'f',0)]
    # y_x = y_x + 2u_x, so u_x=1 is impossible.
    _,packet,dual=acquire(cells,gates,[({(1,0):1},1)])
    assert packet is None and ('gate',0,0) in dual and ('demand',0) in dual
    print('PASS actual cyclic gate-row contradiction')


if __name__=='__main__':main()
