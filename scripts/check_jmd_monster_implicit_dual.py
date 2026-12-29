"""Exact family deletion for terminal-price forest duals (no clique prices).

Source: existing JMD clipped hierarchy and tight-window certificates.
Related donor: PNP sections 133–135, source-conditioned certified omissions.
No claim of uniform polynomial verification or original-machine clock.
"""
from pathlib import Path
import functools
import hashlib
import json


def verify_dual(T, lo, D, p, chosen=None, conditional=True):
    """Check every admissible subset, directly or through sound deletion.

    chosen, when supplied, must attain floor(sum(p)/D); verify independently.
    The deletion is for dual verification only, not geometric partition selection.
    """
    if not T or not isinstance(D, int) or D <= 0 or lo < 1 or len(p) != len(T):
        raise ValueError('domain')
    if any(not isinstance(x, int) or x < 0 for x in p):
        raise ValueError('price domain')
    if any(len(v) != len(T[0]) or any(not isinstance(x, int) or x < 0 for x in v) or sum(v) < lo for v in T):
        raise ValueError('terminal domain')
    n = len(T)
    B = [1 << i for i in range(n)]
    def meet(a, b): return tuple(map(min, zip(a, b)))
    def clip(v): return max(0, sum(v) - lo + 1)
    pair = [[clip(meet(a, b)) if i != j else 0 for j, b in enumerate(T)] for i, a in enumerate(T)]
    bad = [sum(B[j] for j in range(n) if D * pair[i][j] > p[i]) for i in range(n)]
    compat = [sum(B[j] for j in range(n) if pair[i][j] > 0) for i in range(n)]
    def indices(mask):
        while mask:
            bit = mask & -mask
            yield bit.bit_length() - 1
            mask ^= bit
    cnt = dict(pair_evaluations=n*(n-1), nodes=0, eliminations=0, mask_checks=0,
               meet_tests=0, splits=0, submask_iterations=0, dp_states=0, price_checks=0)
    @functools.lru_cache(None)
    def geom(g):
        bit = g & -g
        i = bit.bit_length() - 1
        return T[i] if g == bit else meet(T[i], geom(g ^ bit))
    @functools.lru_cache(None)
    def reward(g):
        cnt['dp_states'] += 1
        if g.bit_count() <= 1:
            return 0
        c = clip(geom(g))
        if not c:
            raise ValueError('inadmissible group')
        bit = g & -g
        a = (g - 1) & g
        v = 0
        while a:
            cnt['submask_iterations'] += 1
            if a & bit:
                cnt['splits'] += 1
                v = max(v, reward(a) + reward(g ^ a))
            a = (a - 1) & g
        return c + v
    def reduce(fixed, pool):
        # Removing optional i is safe if its price dominates its maximum
        # possible lost branch reward in the complete current family.
        changed = True
        while changed:
            changed = False
            for i in indices(pool):
                cnt['mask_checks'] += 1
                if not (bad[i] & (fixed | pool)):
                    pool ^= B[i]
                    cnt['eliminations'] += 1
                    changed = True
        return pool
    def walk(fixed, pool, m, z):
        cnt['nodes'] += 1
        if fixed:
            cnt['price_checks'] += 1
            if z < D * reward(fixed):
                raise ValueError('invalid dual')
        if conditional or not fixed:
            pool = reduce(fixed, pool)
        while pool:
            bit = pool & -pool
            pool ^= bit
            i = bit.bit_length() - 1
            q = T[i] if m is None else meet(m, T[i])
            cnt['meet_tests'] += 1
            if not clip(q):
                continue
            nextpool = 0
            for j in indices(pool & compat[i]):
                cnt['meet_tests'] += 1
                if clip(meet(q, T[j])):
                    nextpool |= B[j]
            walk(fixed | bit, nextpool, q, z + p[i])
    walk(0, (1 << n) - 1, None, 0)
    certstats = cnt.copy()
    if chosen is None:
        return certstats
    used = savings = 0
    for g in chosen:
        if g <= 0 or g >> n or used & g or g.bit_count() <= 1 or not clip(geom(g)):
            raise ValueError('invalid selected partition')
        used |= g
        savings += reward(g)
    if savings != sum(p) // D:
        raise ValueError('partition does not attain dual')
    return dict(lo=lo, **certstats, additional_witness_splits=cnt['splits']-certstats['splits'],
                additional_witness_states=cnt['dp_states']-certstats['dp_states'],
                additional_witness_submasks=cnt['submask_iterations']-certstats['submask_iterations'],
                cost=sum(clip(t) for t in T)-savings)


def controls():
    # Independent full-subset recurrence, with tuple subsets and explicit prices.
    # All nonempty 3-bit terminal inventories, all 3 cutoffs, 4 price policies.
    cases = comparisons = invalid = 0
    V = [tuple((i >> j) & 1 for j in range(3)) for i in range(1,8)]
    for m in range(1, 1 << len(V)):
        for lo in range(1,4):
            T = [v for i,v in enumerate(V) if m >> i & 1 and sum(v) >= lo]
            if not T: continue
            n = len(T)
            def full_meet(S): return sum(min(T[i][j] for i in S) for j in range(3))
            @functools.lru_cache(None)
            def F(S):
                if len(S) <= 1: return 0
                best = 0
                for k in range(1, 1 << (len(S)-1)):
                    A = tuple(v for i,v in enumerate(S) if i == 0 or k >> (i-1) & 1 == 0)
                    B = tuple(v for v in S if v not in A)
                    if B: best=max(best,F(A)+F(B))
                return full_meet(S)-lo+1+best
            Slist=[tuple(i for i in range(n) if k >> i & 1) for k in range(1,1<<n)]
            Slist=[S for S in Slist if full_meet(S)>=lo]
            for D,p in [(1,[0]*n),(1,[sum(v)-lo+1 for v in T]),(2,[i%3 for i in range(n)]),(2,[2*(sum(v)-lo+1) for v in T])]:
                expected=all(sum(p[i] for i in S)>=D*F(S) for S in Slist)
                try: verify_dual(T,lo,D,p);actual=True
                except ValueError: actual=False
                if actual!=expected: raise AssertionError((T,lo,D,p,actual,expected))
                comparisons+=1;invalid+=not expected
            cases+=1
    # Equal-price deletion can remove a genuinely tight group: verifier only.
    assert verify_dual([(1,1),(1,0)],1,1,[1,0])['eliminations']>0
    return dict(cases=cases,comparisons=comparisons,invalid=invalid)


def main(P):
    b=(P/'jmd_monster_prime_exponents.txt').read_bytes()
    if hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()!='d20fe421f66f2d6feea606619971d73181ba35c0': raise ValueError('fixture hash')
    s=b.decode().strip()
    rows=[tuple(int(s[i+j:i+j+2]) for j in range(0,30,2)) for i in range(0,len(s),30)]
    U=list(dict.fromkeys(rows));R=list(map(sum,U))
    if (len(rows),len(U))!=(194,170): raise ValueError('fixture dimension')
    cert=json.loads((P/'jmd_monster_window_dual_tight.json').read_text())
    if set(cert)!={'21','22'}:raise ValueError('windows')
    print(json.dumps({'controls':controls()}),flush=True)
    for rr,rec in cert.items():
        lo=int(rr)
        if len(rec)!=1: raise ValueError('certificate records')
        ids,D,p,cliques,chosen=rec[0]
        if cliques or ids!=[i for i,r in enumerate(R) if r>=lo]:raise ValueError('certificate scope')
        result=verify_dual([U[i] for i in ids],lo,D,p,list(map(int,chosen)))
        if result['cost']!={21:722,22:670}[lo]:raise ValueError('regression')
        print(json.dumps(result),flush=True)

if __name__=='__main__':
    import sys
    main(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).parent/'fixtures')
