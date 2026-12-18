"""Exact finite Wilson incidence and conditional Gaussian width checks.
Not a full Wilson continuum computation or a proof of a mass gap.
"""
from itertools import product
import sympy as s

checks = 0
def check(condition):
    global checks
    assert condition
    checks += 1

def precision(w, t):
    # literal 4D periodic positive bonds (site, direction); directions 0=time, 1=selected
    L = (t, 3, w+2, w+2)
    sites = list(product(*(range(l) for l in L)))
    selected = [(x, 1) for x in sites if x[1] == 0 and 1 <= x[2] <= w and 1 <= x[3] <= w]
    index = {e:i for i,e in enumerate(selected)}
    def shift(x, d):
        y = list(x); y[d] = (y[d]+1) % L[d]; return tuple(y)
    B = s.zeros(len(selected))
    for x in sites:
        for a in range(4):
            for b in range(a+1,4):
                row = {}
                for e, sign in [((x,a),1),((shift(x,a),b),1),((shift(x,b),a),-1),((x,b),-1)]:
                    if e in index: row[index[e]] = row.get(index[e],0)+sign
                for i, v in row.items():
                    for j, z in row.items(): B[i,j] += v*z
    expected = 6*s.eye(len(selected))
    for e, i in index.items():
        x = e[0]
        for d in (0,2,3):
            y = shift(x,d)
            if (y,1) in index:
                j = index[y,1]; expected[i,j] -= 1; expected[j,i] -= 1
    check(B == expected)
    check(all(B[i,i] == 6 for i in range(B.rows)))
    check(all(sum(B[i,j] for j in range(B.cols)) >= 0 for i in range(B.rows)))
    return B, selected

for w,t in product(range(1,5), (4,5)):
    H, selected = precision(w,t)
    # constant-in-time sine ground mode, with exact rational Rayleigh test vector instead
    v = s.Matrix([min(x[2],w+1-x[2])*min(x[3],w+1-x[3]) for x,_ in selected])
    q = (v.T*H*v)[0]/(v.T*v)[0]
    check(0 < q <= s.Rational(24,(w+1)**2))
    if w <= 2:
        # finite periodic temporal gradient covariance at an identical transverse point
        i = {e:k for k,e in enumerate(selected)}
        G = H.inv()
        def k(n):
            x = lambda time: i[((time%t,0,1,1),1)]
            return G[x(1),x(n+1)]-G[x(1),x(n)]-G[x(0),x(n+1)]+G[x(0),x(n)]
        check(k(1) < 0)
        check(k(1) <= k(2) < 0)
        check(s.Rational(3,2)*(k(1)**2-k(2)**2) >= 0)

# exact temporal root/gradient and positive product-diagonal identities
r,z,a,b = s.symbols('r z a b', positive=True)
lam = (1-r)**2/r
check(s.cancel(2-r-1/r+lam) == 0)
check(s.cancel((2*r-r**2-1)+lam*r) == 0)
check(s.expand((a+b)**2-(r*a+z*b)**2-((1-r**2)*a*a+2*(1-r*z)*a*b+(1-z**2)*b*b)) == 0)
for n in range(2,31):
    r0 = s.Rational(n-1,n)
    l0 = (1-r0)**2/r0
    check((1-r0**2) > 0 and (1-r0)**2 <= l0)
print(f'{checks} exact assertions PASS')
