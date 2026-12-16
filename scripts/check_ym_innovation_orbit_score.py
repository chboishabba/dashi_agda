from fractions import Fraction as Q
from itertools import product, permutations
from collections import defaultdict
import sympy as sp

checks = 0
def check(ok):
    global checks
    assert ok
    checks += 1

# Marginal log Hessian = average conditional log Hessian + score covariance.
p, q, dp, dq, ddp, ddq = sp.symbols('p q dp dq ddp ddq', positive=True)
a = (dp+dq)/(p+q)
var = (p*(dp/p-a)**2+q*(dq/q-a)**2)/(p+q)
hess = (ddp+ddq)/(p+q)-a*a
mean_hess = (p*(ddp/p-(dp/p)**2)+q*(ddq/q-(dq/q)**2))/(p+q)
check(sp.cancel(hess-mean_hess-var)==0)
v, div = sp.symbols('v div')
check(sp.cancel((p*(div+v*(dp/p-a))**2+q*(div+v*(dq/q-a))**2)/(p+q)-div**2-v*v*var)==0)

# Finite rational analogue: full positive dependent observations, pure local
# Haar-centered functions, precompletion martingales and bounded completion jumps.
n=5
states=list(product((-1,1),repeat=n))
supports=[(0,1),(1,2,3),(3,4),(0,4)]
for eps in [Q(1,16),Q(1,8),Q(1,4)]:
    def mon(x,S):
        a=1
        for j in S: a*=x[j]
        return a
    raw=[(1+eps*mon(x,supports[0]))*(1+eps*mon(x,supports[1]))*(1+eps*mon(x,supports[2])) for x in states]
    probs=[p/sum(raw) for p in raw]
    def avg(vals):return sum(p*y for p,y in zip(probs,vals))
    def cond(vals,prefix):
        den=defaultdict(Q); num=defaultdict(Q)
        for x,p,y in zip(states,probs,vals):
            k=tuple(x[j] for j in prefix);den[k]+=p;num[k]+=p*y
        return [num[tuple(x[j] for j in prefix)]/den[tuple(x[j] for j in prefix)] for x in states]
    # Uniform single-coordinate conditional mean deviation (binary Haar).
    osc=max(abs(y) for e in range(n) for y in cond([Q(x[e]) for x in states], [j for j in range(n) if j!=e]))
    for order in list(permutations(range(n)))[::7]:
        pre=[order[:i] for i in range(n+1)]
        for S in supports:
            f=[eps*mon(x,S) for x in states]
            M=[cond(f,P) for P in pre]
            c=max(order.index(e) for e in S)+1
            stop=[M[min(i,c-1)] for i in range(n+1)]
            jump=[[Q(0)]*len(states) if i<c else [a-b for a,b in zip(f,M[c-1])] for i in range(n+1)]
            for i in range(n+1):
                check(all(a==b+d for a,b,d in zip(M[i],stop[i],jump[i])))
                if i<c:check(max(map(abs,M[i]))<=eps*osc)
                if i:
                    check(cond(stop[i],pre[i-1])==stop[i-1]);check(cond(jump[i],pre[i-1])==jump[i-1])
            # Bounded martingale weighted square inequality, predictable weights.
            weights=[[Q(1+sum(x[e] for e in P)**2) for x in states] for P in pre[:-1]]
            lhs=sum(avg([w*(a-b)**2 for w,a,b in zip(weights[i-1],stop[i],stop[i-1])]) for i in range(1,n+1))
            rhs=(eps*osc)**2*avg([max(w[k] for w in weights) for k in range(len(states))])
            check(lhs<=rhs)
            # Actual innovation-weighted cross term and signed Cauchy control.
            h=[Q(x[0]+2*x[2]+x[4],4) for x in states]
            H=[cond(h,P) for P in pre]
            g=[[a-b for a,b in zip(H[i],H[i-1])] for i in range(1,n+1)]
            d=[[a-b for a,b in zip(stop[i],stop[i-1])] for i in range(1,n+1)]
            energy=sum(avg([x*x for x in row]) for row in g)
            cross=sum(avg([x*y for x,y in zip(a,b)]) for a,b in zip(g,d))
            check(cross*cross<=energy*sum(avg([x*x for x in row]) for row in d))
            check(energy==avg([x*x for x in h])-avg(h)**2)

# Small graph Z2 gauge polynomial: disconnected log supports cancel exactly.
# Two squares share a vertex; a third is disjoint. Formal multivariate series.
cycles=[(0,1,2,3),(4,5,6,7),(8,9,10,11)]
zero=(0,)*12
poly={}
for flags in product((0,1),repeat=3):
    if not any(flags):continue
    ex=[0]*12
    for yes,cy in zip(flags,cycles):
        if yes:
            for e in cy:ex[e]=1
    if sum(ex)<=8:poly[tuple(ex)]=Q(1)
def mul(A,B):
    R=defaultdict(Q)
    for a,x in A.items():
        for b,y in B.items():
            c=tuple(i+j for i,j in zip(a,b))
            if sum(c)<=8:R[c]+=x*y
    return R
L=defaultdict(Q);power={zero:Q(1)}
for j in range(1,3):
    power=mul(power,poly)
    for a,c in power.items():L[a]+=Q((-1)**(j+1),j)*c
for i,j in [(0,1),(0,2),(1,2)]:
    ex=tuple(int(e in cycles[i] or e in cycles[j]) for e in range(12))
    check(L[ex]==0)
for cy in cycles:
    check(L[tuple(int(e in cy) for e in range(12))]==1)

# Heat-window exponents: q=n*z^8, n=R^4, q0=R. Both common terms vanish.
for R in [2,4,8,16,32,64]:
    n=R**4;q0=Q(R)
    a=(q0*q0+q0)/n
    check(a<=2*Q(1,R**2))
    check(a*q0<=2*Q(1,R))
    check(q0**3/n==Q(1,R))
print(f'{checks} exact rational/symbolic assertions PASS')
