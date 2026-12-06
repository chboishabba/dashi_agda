"""Exact independent regression of the original C3 boundary-phase transport."""
from itertools import product

ROOTS = ((1, 0), (0, 1), (-1, -1))

def mul(a, b):
    x, y = a
    u, v = b
    return x*u-y*v, x*v+y*u-y*v

def history(q0, word):
    q = [q0]
    for x in word:
        q.append((q[-1]+x)%3)
    return tuple(q)

words = segments = wave_steps = 0
for n in range(8):
    for w in product(range(3), repeat=n):
        for q0 in range(3):
            q = history(q0, w)
            assert tuple((b-a)%3 for a,b in zip(q,q[1:])) == w
            assert q[-1] == (q0+sum(w))%3
            for i in range(n+1):
                assert q[:i+1] == history(q0, w[:i])
                for j in range(i,n+1):
                    assert (q[j]-q[i])%3 == sum(w[i:j])%3
                    segments += 1
            for i, x in enumerate(w):
                assert mul(ROOTS[q[i]], ROOTS[x]) == ROOTS[q[i+1]]
                wave_steps += 1
            words += 1
# Every arbitrary phase word is recovered by its anchor and edge differences.
phase_words = 0
for n in range(1,8):
    for q in product(range(3), repeat=n):
        assert history(q[0], tuple((b-a)%3 for a,b in zip(q,q[1:]))) == q
        phase_words += 1
# Original open-path gauge covariance; telescope endpoint phases.
gauge = 0
for n in range(5):
    for w in product(range(3), repeat=n):
        for g in product(range(3), repeat=n+1):
            u = tuple((g[i]+x-g[i+1])%3 for i,x in enumerate(w))
            assert sum(u)%3 == (g[0]+sum(w)-g[-1])%3
            gauge += 1
# A constant-one stream never stabilizes, although the three-cycle closes.
q = history(0, (1,)*99)
assert all(a != b for a,b in zip(q,q[1:]))
assert all(q[i+3] == q[i] for i in range(len(q)-3))
# Same terminal phase, different retained input history.
assert history(0,(1,2))[-1] == history(0,(0,0))[-1]
assert history(0,(1,2)) != history(0,(0,0))
print(f'PASS {words} anchored words, {segments} segments, {wave_steps} wave steps, {phase_words} phase words, {gauge} gauge paths; wheel and terminal collision')
