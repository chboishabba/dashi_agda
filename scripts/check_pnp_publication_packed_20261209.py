"""Independent finite controls for §137; not a native kernel or bit-clock proof."""
from itertools import product
import random

rng = random.Random(137369)
checks = hits = 0
for old, cur in product(range(16), repeat=2):
    O = [c for c in range(4) if old >> c & 1]
    H = [c for c in range(4) if cur >> c & 1]
    for p in range(4):
        if any(c & p == c for c in O):
            continue
        for v in [1, 2]:
            if p & v:
                continue
            k = p | v
            full = [c for c in H if c & k == c]
            delta = [c for c in H if (c & v or c not in O) and c & k == c]
            assert full == delta
            checks += 1
            hits += bool(full)

wordchecks = 0
for n in [1, 31, 32, 33, 64, 65, 127, 128, 192, 241, 289, 385]:
    for trial in range(1024):
        p, c = rng.getrandbits(n), rng.getrandbits(n)
        if trial % 4 == 0:
            c &= p
        chunks = [(j, (c >> (32*j)) & 0xffffffff)
                  for j in range((n+31)//32)
                  if (c >> (32*j)) & 0xffffffff]
        assert all(((p >> (32*j)) & b) == b for j, b in chunks) == (p & c == c)
        wordchecks += 1

rowchecks = states = 0
for trial in range(200):
    m, n = rng.randint(3, 100), rng.randint(4, 180)
    incidence = [set(rng.sample(range(m), rng.randint(1, min(5, m))))
                 for _ in range(n)]
    rows = [{v for v, S in enumerate(incidence) if j in S} for j in range(m)]
    r, a = set(range(m)), set(range(n))
    d = [len(S) for S in rows]
    for step in range(20):
        if not a:
            break
        v = rng.choice(sorted(a))
        covered = incidence[v]
        removed = {u for u in a if incidence[u] & covered}
        rr, aa = r-covered, a-removed
        for j in covered:
            d[j] = -1
        for u in removed:
            for j in incidence[u]:
                if d[j] >= 0:
                    d[j] -= 1
        for j in range(m):
            assert d[j] == (len(rows[j] & aa) if j in rr else -1)
            rowchecks += 1
        for k in set(x for x in d if x >= 0):
            blocks = [0]*((m+31)//32)
            for j, x in enumerate(d):
                if x == k:
                    blocks[j//32] |= 1 << (j % 32)
            restored = [32*b+i for b, x in enumerate(blocks)
                        for i in range(32) if x >> i & 1]
            assert restored == sorted(j for j in rr if d[j] == k)
        r, a = rr, aa
        states += 1

print(dict(publication_checks=checks, publication_hits=hits,
           sparse_word_checks=wordchecks, degree_recount_checks=rowchecks,
           degree_states=states))
