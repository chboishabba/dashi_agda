"""TG104: coupled detail transport and shared physical clock; exact finite controls."""
from fractions import Fraction as F
from itertools import product
from random import Random
import sympy as s

rng = Random(369104)
checks = 0
# Actual non-Abelian Q8 class convolution, with coupled endpoint weight,
# same finite diagnostic family as TG103. Not the 4D Wilson law.
def mul(x,y):
    a,i=x; b,j=y
    return a*b*(-1 if i and j and (i==j or j!=i%3+1) else 1),i^j

def inv(x): return (x[0] if not x[1] else -x[0],x[1])
def real(x): return x[0] if not x[1] else 0
G=list(product((1,-1),range(4)))
classes=sorted({tuple(sorted({mul(mul(g,x),inv(g)) for g in G})) for x in G})
assert len(classes)==5 and mul((1,1),(1,2))!=mul((1,2),(1,1)); checks+=1
K=[[sum(F(2)**real(mul(inv(c[0]),y)) for y in d) for d in classes] for c in classes]
states=list(product(range(5),repeat=2)); n=len(states)
L=[[K[i][k]*K[j][l] for k,l in states] for i,j in states]
u=[F(2)**(real(classes[i][0])*real(classes[j][0])) for i,j in states]
z=[sum(x*y for x,y in zip(row,u)) for row in L]
T=[[L[i][j]*u[j]/z[i] for j in range(n)] for i in range(n)]
pi=[len(classes[i])*len(classes[j])*u[k]*z[k] for k,(i,j) in enumerate(states)]
pi=[p/sum(pi) for p in pi]
for i,j in product(range(n),repeat=2):
    assert pi[i]*T[i][j]==pi[j]*T[j][i]; checks+=1
assert all(sum(row)==1 for row in T); checks+=1
harm=[[2*sum(a*b/(a+b) for a,b in zip(T[i],T[j])) for j in range(n)] for i in range(n)]
# P88 coarse chord-count envelope: beta=log 2, sech^2(m beta).
def invguard(m): return (F(2)**m+F(2)**(-m))**2/4
for i,j in product(range(n),repeat=2):
    m=sum(a!=b for a,b in zip(states[i],states[j]))
    assert 0<harm[i][j]<=1 and harm[i][j]>=1/invguard(m); checks+=2
marg=[sum(pi[5*i+j] for j in range(5)) for i in range(5)]
cond=[[pi[5*i+j]/marg[i] for j in range(5)] for i in range(5)]

def coupling(a,b,matched):
    if not matched: return [[x*y for y in b] for x in a]
    common=[min(x,y) for x,y in zip(a,b)]
    rest=1-sum(common)
    out=[[common[i] if i==j else F(0) for j in range(len(a))] for i in range(len(a))]
    if rest:
        for i,j in product(range(len(a)),repeat=2):
            out[i][j]+=(a[i]-common[i])*(b[j]-common[j])/rest
    return out

# j=1: fine first coordinate, coarse constant, hidden second coordinate.
# Coupled completions preserve both original conditional marginals.
plans={}; Ms={}; Mguard={}
for matched in (False,True):
    J=[[F(0) for _ in range(n)] for _ in range(n)]
    costs=[]; guards=[]
    for r,t in product(range(5),repeat=2):
        C=coupling(cond[r],cond[t],matched)
        for i in range(5):
            assert sum(C[i])==cond[r][i]; checks+=1
            assert sum(C[j][i] for j in range(5))==cond[t][i]; checks+=1
        v=sum(C[i][j]/harm[5*r+i][5*t+j] for i,j in product(range(5),repeat=2))
        g=sum(C[i][j]*invguard(int(r!=t)+int(i!=j)) for i,j in product(range(5),repeat=2))
        assert v<=g; checks+=1
        if r!=t: costs.append(v); guards.append(g)
        for i,j in product(range(5),repeat=2):
            J[5*r+i][5*t+j]+=marg[r]*marg[t]*C[i][j]
    for i in range(n):
        assert sum(J[i])==pi[i] and sum(J[j][i] for j in range(n))==pi[i]; checks+=2
    plans[matched]=J; Ms[matched]=max(costs); Mguard[matched]=max(guards)
assert Mguard[True]<Mguard[False] and Ms[True]<Ms[False]; checks+=2
# j=0: fine full slice, coarse first coordinate; independent conditional pair.
J0=[[pi[i]*cond[states[i][0]][states[j][1]] if states[i][0]==states[j][0] else F(0)
      for j in range(n)] for i in range(n)]
M0=invguard(1)
M1=Mguard[True]
rho=1/(2*(M0+M1))
# Verify the full coupled Jensen bound for arbitrary f, not just fine-measurable f.
for _ in range(100):
    f=[F(rng.randint(-12,12),rng.randint(1,5)) for i in range(n)]
    mean=sum(x*y for x,y in zip(pi,f));
    fine=[sum(cond[r][j]*f[5*r+j] for j in range(5)) for r in range(5)]
    detail1=sum(marg[r]*(fine[r]-mean)**2 for r in range(5))
    detail0=sum(pi[i]*(f[i]-fine[states[i][0]])**2 for i in range(n))
    var=sum(p*(x-mean)**2 for p,x in zip(pi,f))
    assert detail0+detail1==var; checks+=1
    g=[sum(a*b for a,b in zip(row,f)) for row in T]
    V=sum(pi[i]*f[i]**2 for i in range(n))-sum(pi[i]*g[i]**2 for i in range(n))
    for J,M,detail in [(J0,M0,detail0)]+[(plans[m],Ms[m],detail1) for m in (False,True)]:
        weighted=sum(J[i][j]*harm[i][j]*(f[i]-f[j])**2 for i,j in product(range(n),repeat=2))
        assert 4*V>=weighted>=2*detail/M; checks+=2
    assert V>=rho*var; checks+=1
print('Q8 conditional completion guard independent / matched:',float(Mguard[False]),float(Mguard[True]))
print('Q8 harmonic inverse cost independent / matched:',float(Ms[False]),float(Ms[True]))
# Exact positive matrix test of physical amplification. A may be singular off
# the detail space. This is an order-preserving rational map, not a commuting
# compression or separate physical clock per level.
def psd(M):
    assert M==M.T
    while M.rows:
        if M[0,0]<0:return False
        if M[0,0]==0:
            if any(M[0,j] for j in range(M.cols)):return False
            M=M[1:,1:];continue
        M=M[1:,1:]-M[1:,:1]*M[:1,1:]/M[0,0]
    return True
for _ in range(40):
    B=s.Matrix([[rng.randint(-3,3) for _ in range(4)] for _ in range(4)])
    R=s.diag(0,s.Rational(1,9),s.Rational(1,7),0)
    C=B.T*B/500+R
    assert psd(C) and psd(s.eye(4)-C); checks+=2
    for b in (1,2,5,13):
        A=s.eye(4)-(s.eye(4)-C)**b
        F_b=b*C*(s.eye(4)+(b-1)*C).inv()
        F_R=b*R*(s.eye(4)+(b-1)*R).inv()
        assert psd(A-F_b) and psd(F_b-F_R); checks+=2
        # Aggregate disjoint detail floor (not multiplication of micro pivots).
        Q=s.diag(0,1,1,0); r=s.Rational(1,9+7)
        assert psd(C-r*Q); checks+=1
        phi=b*r/(1+(b-1)*r)
        assert psd(A-phi*Q); checks+=1
# Exact scalar Bernoulli controls including vanishing microscopic floor.
for b,m,k in product((1,2,5,10,32,64),(1,2,3),(2,3,4,8)):
    r=1/((F(k)**m+F(k)**(-m))**2/4)
    assert 1-(1-r)**b>=b*r/(1+(b-1)*r); checks+=1
print(f'{checks} exact assertions PASS')
