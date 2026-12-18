from itertools import combinations, product
from fractions import Fraction as Q
from hashlib import sha1

checks = 0
def check(ok):
    global checks
    assert ok
    checks += 1

def graph(shape):
    V = list(product(*(range(n) for n in shape)))
    E = [(u,v) for u in V for v in V if u < v and sum(abs(a-b) for a,b in zip(u,v)) == 1]
    return V,E

for shape in [(3,3),(2,2,2),(3,2,2)]:
    V,E = graph(shape)
    cycles = {4:[],6:[]}
    for k in range(1,8):
        for S in combinations(E,k):
            vs = set(v for e in S for v in e)
            deg = {v:sum(v in e for e in S) for v in vs}
            if min(deg.values()) < 2:
                continue
            for labels in product((1,2,3),repeat=k):
                if sum(l*(l+2) for l in labels) >= 24:
                    continue
                if any(sum(l for e,l in zip(S,labels) if v in e)%2 for v in vs):
                    continue
                check(k in (4,6) and set(labels)=={1})
                check(set(deg.values())=={2})
            if k in (4,6) and set(deg.values())=={2}:
                cycles[k].append(frozenset(S))
    for P in cycles[4]:
        for Qs in cycles[4]:
            if not P & Qs:
                continue
            D = P | Qs
            check(P==Qs or len(P^Qs)==6)
            for S in cycles[4]:
                if S & D:
                    check((S & D) != (P^Qs))
    for P in cycles[4]:
        for C in cycles[6]:
            if P & C:
                check(P != C)

# Exact first-order posterior expansion on a dependent finite sign law.
# A(x) is the deleted-edge character; w(x) is an arbitrary raw-input coefficient.
for prior in [(Q(1,3),Q(2,3)),(Q(3,7),Q(4,7))]:
    for f,h,w in product(product((-1,1),repeat=2),repeat=3):
        def E(x): return sum(p*a for p,a in zip(prior,x))
        def mul(a,b): return tuple(x*y for x,y in zip(a,b))
        c = E(mul(f,h))-E(f)*E(h)
        a = E(mul(f,w))-E(f)*E(w)
        b = E(mul(h,w))-E(h)*E(w)
        d = E(mul(mul(f,h),w))-E(mul(f,h))*E(w)-a*E(h)-E(f)*b
        for sign in (-1,1):
            t = Q(sign,1024)
            den = 1+t*E(w)
            post = lambda x: (E(x)+t*E(mul(x,w)))/den
            exact = post(mul(f,h))-post(f)*post(h)
            check(abs(exact-c-t*d)<=32*t*t)

# n z^14 = n^((7 theta-3)/4); n z^16 permits theta<1/2.
for k,j in product(range(1,10),repeat=2):
    th = Q(k,j)
    check(((7*th-3)/4<0)==(th<Q(3,7)))
    check((2*th-1<0)==(th<Q(1,2)))
print(f'{checks} exact assertions PASS')
