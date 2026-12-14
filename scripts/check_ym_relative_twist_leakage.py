from fractions import Fraction as F
from random import Random
from itertools import product

rng = Random(157)
checks = 0

def check(ok):
    global checks
    assert ok
    checks += 1

# Normal charged matrix: cyclic phase shift tensor a symmetric integer block.
for _ in range(120):
    n = 3
    q = [i//n for i in range(3*n)]
    c = rng.choice([1,2])
    B = [[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i,n):
            B[i][j] = B[j][i] = rng.randrange(-3,4)
    A = [[B[i%n][j%n]**2 if (q[i]-q[j])%3==c else 0 for j in range(3*n)] for i in range(3*n)]
    e = [rng.randrange(7) for i in q]
    w = [F(1,2**(2*x)) for x in e]
    Z = sum(w); w = [x/Z for x in w]
    # geometric weights are rational since the common Z cancels.
    g = [[F(A[i][j],2**(e[i]+e[j]))/Z for j in range(3*n)] for i in range(3*n)]
    Q = [i for i in range(3*n) if e[i]>=2]
    for v in ([0]*len(q),[(-x)%3 for x in q],[rng.randrange(3) for i in q]):
        p = [(q[i]+v[i])%3 for i in range(len(q))]
        out = sum(w[i]*A[i][j] for i in Q for j in Q if v[i]!=v[j])
        inc = sum(w[j]*A[i][j] for i in Q for j in Q if v[i]!=v[j])
        L = sum(g[i][j] for i in Q for j in Q if v[i]!=v[j])
        check(L*L<=out*inc); check(2*L<=out+inc)
        M = sum(w[i]*sum(A[i]) for i in Q)
        check(M==sum(w[i]*sum(A[j][i] for j in range(len(q))) for i in Q))
        if not M: continue
        for delta,nu in [(2,1),(3,1),(4,2)]:
            J=[(i,j) for i in Q for j in Q if abs(e[i]-e[j])<=nu]
            good=[(i,j) for i,j in J if v[i]==v[j]]
            G=sum(g[i][j] for i,j in J)
            upper=F(0); reopening=F(0)
            for s in range(delta):
                bins={ (e[i]-s)//delta for i in Q }
                for k in bins:
                    m=[sum(w[i]*sum(A[i]) for i in Q if (e[i]-s)//delta==k and p[i]==r) for r in range(3)]
                    T=sum(m)
                    z2=sum(x*x for x in m)-sum(m[r]*m[(r+1)%3] for r in range(3))
                    if T: upper+=T-z2/(2*T)
                    for r in range(3):
                        pairs=[(i,j) for i,j in good if (e[i]-s)//delta==k==(e[j]-s)//delta and p[i]==r]
                        x=sum(g[i][j] for i,j in pairs); reopening+=x
                        check(x*x<=m[r]*m[(r-c)%3])
            check(reopening==sum((delta-abs(e[i]-e[j]))*g[i][j] for i,j in good))
            check(reopening<=upper)
            check(G<=upper/(delta-nu)+L)
        if all((p[i]==0 for i in Q)):
            check(all(v[i]!=v[j] for i in Q for j in Q if A[i][j]))
# Exact spectator cyclic kernel I+tJ: three eigenvalues, one trivial and two nontrivial.
for t,N,m in product([F(1,100),F(1,5),F(1)],range(1,8),range(1,9)):
    a=(1+3*t)**N
    r=(a-1)/(a+2)
    check(0<r<1); check(r**m<=r); check((r**m)*(a+2)**m==(a-1)**m)
print(f'{checks} exact rational assertions PASS')
