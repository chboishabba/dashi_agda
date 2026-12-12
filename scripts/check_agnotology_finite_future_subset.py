"""Finite reference producer for the existing terminal-observation language.
Classical subset determinisation; DASHI's admission/receipt weld is separate.
Not production semantics, not an empirical gate or a native Agda acceptance.
"""
from collections import deque
from itertools import product


def advance(table, mask, action):
    target = 0
    for i, row in enumerate(table[action]):
        if mask & (1 << i):
            target |= row
    return target


def output(labels, mask):
    result = 0
    for i, label in enumerate(labels):
        if mask & (1 << i):
            result |= 1 << label
    return result


def compare(table, labels, left, right):
    """Return a shortest distinguishing word or a closed subset-pair certificate."""
    start = (left, right)
    todo = deque([start])
    prev = {start: None}
    while todo:
        pair = todo.popleft()
        l, r = pair
        if output(labels, l) != output(labels, r):
            word = []
            cur = pair
            while prev[cur] is not None:
                cur, a = prev[cur]
                word.append(a)
            return ('difference', tuple(reversed(word)))
        for a in range(len(table)):
            nxt = (advance(table, l, a), advance(table, r, a))
            if nxt not in prev:
                prev[nxt] = (pair, a)
                todo.append(nxt)
    return ('equal', frozenset(prev))


def verify(table, labels, left, right, receipt):
    """Independent replay: do not trust producer's search or claimed equality."""
    kind, payload = receipt
    n = len(labels)
    if kind == 'difference':
        for a in payload:
            if not 0 <= a < len(table): return False
            left, right = advance(table, left, a), advance(table, right, a)
        return output(labels, left) != output(labels, right)
    if kind != 'equal' or (left, right) not in payload:
        return False
    for l, r in payload:
        if not (0 <= l < 1 << n and 0 <= r < 1 << n): return False
        if output(labels, l) != output(labels, r): return False
        for a in range(len(table)):
            if (advance(table, l, a), advance(table, r, a)) not in payload:
                return False
    return True


def independent_partition(table, labels):
    """Separate reference: all subset states, explicit set successors, refinement."""
    n = len(labels)
    subsets = [frozenset(i for i in range(n) if m >> i & 1) for m in range(1 << n)]
    indices = {s:i for i,s in enumerate(subsets)}
    edges = [[{j for j in range(n) if row >> j & 1} for row in action] for action in table]
    dest = [[indices[frozenset(j for i in s for j in e[i])] for e in edges] for s in subsets]
    obs = [frozenset(labels[i] for i in s) for s in subsets]
    def codes(values):
        ids = {}
        return tuple(ids.setdefault(v,len(ids)) for v in values)
    block = codes(obs)
    history = [block]
    while True:
        nxt = codes((block[i], tuple(block[j] for j in dest[i])) for i in range(len(subsets)))
        if nxt == block: return history
        history.append(nxt)
        block = nxt


def bisim_partition(table, labels):
    """Strong state bisimulation refinement, deliberately not trace equivalence."""
    n=len(labels)
    block=tuple(labels)
    while True:
        ids={}
        nxt=tuple(ids.setdefault((block[i], tuple(frozenset(block[j] for j in range(n) if a[i] >> j & 1) for a in table)),len(ids)) for i in range(n))
        if nxt==block: return block
        block=nxt


def main():
    counts={'equal':0,'difference':0}
    for rows in product(range(8), repeat=3):
        table=(rows,)
        for labels in product(range(2),repeat=3):
            history=independent_partition(table,labels)
            for l,r in product((1,2,4),repeat=2):
                receipt=compare(table,labels,l,r)
                assert verify(table,labels,l,r,receipt)
                depths=[i for i,p in enumerate(history) if p[l]!=p[r]]
                assert (receipt[0]=='difference')==bool(depths)
                if depths: assert len(receipt[1])==depths[0]
                counts[receipt[0]]+=1
    # x --a--> u or v, y --a--> w; u can do b, v can do c,
    # w can do b and c. All terminal labels coincide. x,y trace equivalent
    # but not bisimilar: no single a-successor of x matches both options.
    table=((12,16,0,0,0,0),(0,0,32,0,32,0),(0,0,0,32,32,0))
    labels=(0,)*6
    receipt=compare(table,labels,1,2)
    assert receipt[0]=='equal' and verify(table,labels,1,2,receipt)
    assert independent_partition(table,labels)[-1][1]==independent_partition(table,labels)[-1][2]
    assert bisim_partition(table,labels)[0]!=bisim_partition(table,labels)[1]
    assert not verify(table,labels,1,2,('equal',frozenset({(1,2)})))
    assert not verify(table,labels,1,2,('difference',(0,1)))
    print('PASS 4096 systems/query assignments, 36864 ordered singleton comparisons',counts)
    print('PASS closed certificates, shortest distinguishing words, strict trace/bisimulation separation and tamper controls')

if __name__=='__main__': main()
