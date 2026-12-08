#!/usr/bin/env python3
"""Exact finite observation-language quotient; reference proof producer, no empirical claims.

Rows are action-indexed successor bitsets; outputs are nonnegative integer labels.
An empty subset has no output (not a special label). Pair closure certificates
prove equality for all finite words; separating words refute it. No depth cutoff.
"""
from collections import deque
from itertools import combinations, product
import json


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


class Model:
    def __init__(self, outputs, rows):
        self.outputs = tuple(outputs)
        self.rows = tuple(tuple(row) for row in rows)
        self.n = len(self.outputs)
        if not self.n or any(type(q) is not int or q < 0 for q in self.outputs):
            raise ValueError('nonempty finite carrier and nonnegative integer labels required')
        if any(len(row) != self.n or any(type(x) is not int or not 0 <= x < 1 << self.n for x in row) for row in self.rows):
            raise ValueError('invalid action row')
        self.k = len(self.rows)

    def step(self, subset, a):
        result = 0
        for i in bits(subset):
            result |= self.rows[a][i]
        return result

    def observe(self, subset):
        return frozenset(self.outputs[i] for i in bits(subset))

    def run(self, subset, word):
        for a in word:
            subset = self.step(subset, a)
        return self.observe(subset)


def compare(m, i, j):
    start = (1 << i, 1 << j)
    todo = deque([start])
    parent = {start: None}
    while todo:
        pair = todo.popleft()
        l, r = pair
        if m.observe(l) != m.observe(r):
            word = []
            while parent[pair] is not None:
                pair, a = parent[pair]
                word.append(a)
            return {'word': list(reversed(word))}
        for a in range(m.k):
            nxt = (m.step(l, a), m.step(r, a))
            if nxt not in parent:
                parent[nxt] = (pair, a)
                todo.append(nxt)
    return {'closure': [list(p) for p in sorted(parent)]}


def verify_pair(m, i, j, cert):
    if not isinstance(cert, dict):
        return False
    if set(cert) == {'word'}:
        w = cert['word']
        return isinstance(w, list) and all(type(a) is int and 0 <= a < m.k for a in w) and m.run(1 << i, w) != m.run(1 << j, w)
    if set(cert) != {'closure'} or not isinstance(cert['closure'], list):
        return False
    pairs = cert['closure']
    if any(not isinstance(p, list) or len(p) != 2 or any(type(x) is not int or not 0 <= x < 1 << m.n for x in p) for p in pairs):
        return False
    rel = set(map(tuple, pairs))
    return (1 << i, 1 << j) in rel and all(
        m.observe(l) == m.observe(r) and all((m.step(l,a), m.step(r,a)) in rel for a in range(m.k)) for l,r in rel)


def compile_quotient(m):
    classes = []
    certs = []
    for i in range(m.n):
        for c in classes:
            cert = compare(m, c[0], i)
            certs.append([c[0], i, cert])
            if 'closure' in cert:
                c.append(i)
                break
        else:
            classes.append([i])
    code = [0] * m.n
    residual = [0] * m.n
    for c, members in enumerate(classes):
        for r, i in enumerate(members):
            code[i], residual[i] = c, r
    return {'classes': classes, 'code': code, 'residual': residual, 'certificates': certs}


def verify_quotient(m, receipt):
    try:
        classes, code, residual, certs = (receipt[k] for k in ('classes','code','residual','certificates'))
        if not isinstance(classes,list) or any(not isinstance(c,list) or not c for c in classes):
            return False
        flat = [i for c in classes for i in c]
        if any(type(i) is not int for i in flat) or sorted(flat) != list(range(m.n)):
            return False
        if len(code)!=m.n or len(residual)!=m.n or any(type(x) is not int for x in code+residual):
            return False
        if any((code[i],residual[i]) != (c,r) for c, members in enumerate(classes) for r,i in enumerate(members)):
            return False
        index = {}
        for i,j,cert in certs:
            if type(i) is not int or type(j) is not int or not 0 <= i < j < m.n or (i,j) in index or not verify_pair(m,i,j,cert):
                return False
            index[i,j] = 'closure' in cert
        def lookup(i,j):
            return index.get(tuple(sorted((i,j))))
        return all(lookup(c[0],i) is True for c in classes for i in c[1:]) and all(lookup(c[0],d[0]) is False for c,d in combinations(classes,2))
    except (TypeError, ValueError, KeyError, IndexError):
        return False


def refine(signatures):
    table = {}
    return tuple(table.setdefault(s,len(table)) for s in signatures)


def independent_subset_partition(m):
    # Independent full determinization oracle; only used for small regression.
    masks = range(1 << m.n)
    code = refine(m.observe(s) for s in masks)
    while True:
        nxt = refine((code[s],tuple(code[m.step(s,a)] for a in range(m.k))) for s in masks)
        if nxt == code:
            return tuple(code[1 << i] for i in range(m.n))
        code = nxt


def bisimulation(m):
    code = refine(m.outputs)
    while True:
        nxt = refine((code[i],tuple(frozenset(code[j] for j in bits(row[i])) for row in m.rows)) for i in range(m.n))
        if nxt == code:
            return code
        code = nxt


def regression():
    # x,y,p,q,r,t: x-a->{p,q}; y-a->{r}; p-b->t; q-c->t; r-b,c->t.
    m = Model([0]*6, [[12,16,0,0,0,0],[0,0,32,0,32,0],[0,0,0,32,32,0]])
    receipt = compile_quotient(m)
    assert verify_quotient(m,json.loads(json.dumps(receipt)))
    assert receipt['code'][0] == receipt['code'][1] and bisimulation(m)[0] != bisimulation(m)[1]
    assert compare(m,0,5) == {'word':[0]}
    assert not verify_pair(m,0,1,{'closure':[[1,2]]})
    assert not verify_pair(m,0,5,{'word':[]})
    bad = json.loads(json.dumps(receipt)); bad['certificates'] = []
    assert not verify_quotient(m,bad)
    n = strict = 0
    for mask, output in product(range(512),product(range(2),repeat=3)):
        model = Model(output, [[(mask >> (3*i)) & 7 for i in range(3)]])
        q = compile_quotient(model)
        assert verify_quotient(model,q)
        oracle = independent_subset_partition(model)
        b = bisimulation(model)
        for i,j in combinations(range(3),2):
            assert (q['code'][i]==q['code'][j]) == (oracle[i]==oracle[j])
            assert b[i]!=b[j] or q['code'][i]==q['code'][j]
        strict += len(set(b)) > len(q['classes'])
        n += 1
    print(f'PASS {n} exact quotient/oracle models; {strict} strict bisimulation refinements; six-state strict witness and tamper controls')
    print('six-state quotient:',receipt['classes'])


if __name__ == '__main__':
    regression()
