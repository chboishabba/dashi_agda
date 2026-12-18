"""Exact local dual-score transport controls, not a continuum gap test.
Uses actual periodic plaquette incidence and a finite Q8 Wilson restriction
with frozen exterior. The continuous Haar proof is in the analytical owner.
"""
from itertools import product, combinations
from collections import defaultdict
from fractions import Fraction as Q
import sympy as sp

checks = 0

def check(ok):
    global checks
    assert ok
    checks += 1


def incidence(L):
    def step(x, i):
        return tuple((v+(j==i)) % L[j] for j,v in enumerate(x))
    faces = {}
    stars = defaultdict(set)
    pairs = {}
    for x in product(*(range(n) for n in L)):
        for i,j in combinations(range(4),2):
            p = (x,i,j)
            es = ((x,i),(step(x,i),j),(step(x,j),i),(x,j))
            faces[p] = es
            for e in es:
                stars[e].add(p)
            if i>0 and x[0]==0:
                pairs[p] = (es[0],es[2])
    return faces,stars,pairs


def geometry():
    for L in ((4,4,4,4),(6,6,6,6)):
        faces,stars,pairs = incidence(L)
        canon = defaultdict(set)
        for p,(e,o) in pairs.items():
            canon[e].add(p)
            check(stars[e]&stars[o] == {p})
            check(len(stars[e])==len(stars[o])==6)
        check(max(map(len,canon.values()))==2)
        for p,(e,o) in pairs.items():
            inventory = stars[e]|stars[o]
            supp = {l for q in inventory for l in faces[q]}
            check(len(inventory)==11)
            check(len(supp)<=44)
            check(len({q for l in supp for q in canon[l]})<=88)
            check({l[0][0] for l in supp}<={0,1,L[0]-1})


def mul(a,b):
    w,x,y,z=a; v,i,j,k=b
    return (w*v-x*i-y*j-z*k,w*i+x*v+y*k-z*j,w*j-x*k+y*v+z*i,w*k+x*j-y*i+z*v)

def inv(a):return (a[0],-a[1],-a[2],-a[3])


def q8_restriction():
    L=(6,4,4,4)
    faces,stars,pairs=incidence(L)
    G=[tuple(sign*int(i==k) for i in range(4)) for k in range(4) for sign in (1,-1)]
    idx={q:i for i,q in enumerate(G)}
    gens=[G[2],G[4],G[6]]
    x=(0,0,0,0); y=(0,0,1,0); z=(0,0,2,0)
    p=(x,1,2); q=(y,1,2)
    active=[(x,1),(y,1),(z,1),((2,0,0,0),1)]
    ai={e:i for i,e in enumerate(active)}
    affected=sorted(set().union(*(stars[e] for e in active)))
    # Fixed, reproducible, noncommuting exterior. All affected original action
    # terms retained; unaffected terms cancel as a common scalar factor.
    def fixed(e):
        u,j=e
        return G[(sum((i+1)*v for i,v in enumerate(u))+3*j)%8]
    states=list(product(range(8),repeat=len(active)))
    si={s:i for i,s in enumerate(states)}
    def trace(s,p):
        a,b,c,d=(G[s[ai[e]]] if e in ai else fixed(e) for e in faces[p])
        return mul(mul(mul(a,b),inv(c)),inv(d))[0]
    traces={p0:[Q(trace(s,p0)) for s in states] for p0 in affected}
    w=[Q(2)**int(sum(traces[p0][i] for p0 in affected)) for i in range(len(states))]
    Z=sum(w);w=[v/Z for v in w]
    def inn(f,g):return sum(v*a*b for v,a,b in zip(w,f,g))
    def perm(e,k):
        j=ai[e]; out=[]
        for s in states:
            v=list(s);v[j]=idx[mul(G[s[j]],k)];out.append(si[tuple(v)])
        return out
    def D(f,e,k):return [f[j]-f[i] for i,j in enumerate(perm(e,k))]
    def adj(f,e,k):return [w[j]*f[j]/w[i]-f[i] for i,j in enumerate(perm(e,inv(k)))]
    def conditional_numerator(f,e):
        j=ai[e];r=defaultdict(Q)
        for s,a,v in zip(states,f,w):r[s[:j]+s[j+1:]]+=a*v
        return r
    def dual(p0):
        e,o=pairs[p0]; ans=[Q(0)]*len(states); den=Q(0)
        for k,l in product(gens,repeat=2):
            h=D(D(traces[p0],e,k),o,l); den+=inn(h,h)
            a=adj(adj(h,o,l),e,k)
            b=adj(adj(h,e,k),o,l)
            check(a==b)
            ans=[u+v for u,v in zip(ans,a)]
        check(den>0)
        ans=[u/den for u in ans]
        for l in (e,o):check(all(v==0 for v in conditional_numerator(ans,l).values()))
        for p1,t in traces.items():check(inn(t,ans)==int(p0==p1))
        return ans
    psi=[dual(p),dual(q)]
    Gm=sp.Matrix([[inn(u,v) for v in psi] for u in psi]);check(Gm.is_positive_definite)
    coeff=sp.Matrix([2,-3]); raw=[2*a-3*b for a,b in zip(traces[p],traces[q])]
    mu=inn(raw,[1]*len(raw));raw=[u-mu for u in raw]
    check(sp.Matrix([inn(raw,u) for u in psi])==coeff)
    alpha=Gm.inv()*coeff
    proj=[sum(Q(alpha[j])*psi[j][i] for j in range(2)) for i in range(len(states))]
    rem=[u-v for u,v in zip(raw,proj)]
    for u in psi:check(inn(rem,u)==0)
    check(inn(raw,raw)-inn(rem,rem)==inn(proj,proj)==(coeff.T*Gm.inv()*coeff)[0])
    # Any actual distant test, including a nonlinear one, is blind to the
    # discarded scores. Here enumerate all functions of the remote Q8 link.
    for k in range(8):
        remote=[int(s[3]==k) for s in states]
        for u in psi:check(inn(u,remote)==0)
        check(inn(raw,remote)==inn(rem,remote))
    check(inn(proj,proj)>0)


def spectral():
    # Two independent reversible bits: fast and slow. The dual sees only
    # the fast component, even though the bare one-step loss is positive.
    for n in (4,8,16,32,64):
        a=Q(1,n); fast=Q(1,2); slow=1-a*a
        w2=Q(2); energy=(1-fast)+(1-slow)
        read=fast**(2*n); heat=read+slow**(2*n)
        evolved_energy=read*(1-fast)+slow**(2*n)*(1-slow)
        check(energy>=Q(1,2))
        check(read<=2*evolved_energy)
        check(read<=2*w2/Q(2*n+1))
        check(heat>=1-Q(2,n)) # Bernoulli lower bound
        check(evolved_energy/heat<=a*a+read/heat)
        # The upper spectral band containing the slow mode has zero dual
        # readout although its physical norm is one.
        check(1-slow==a*a)
    # Exact elementary heat bound (1-x)x^m <= 1/(m+1).
    for m in range(1,65):
        for i in range(33):
            x=Q(i,32)
            check((1-x)*x**m<=Q(1,m+1))

if __name__=='__main__':
    geometry();g=checks;q8_restriction();q=checks-g;spectral()
    print('PASS',checks,'exact controls:',g,'original incidence,',q,'Q8 Wilson restriction,',checks-g-q,'spectral comparator')
