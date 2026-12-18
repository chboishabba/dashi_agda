"""Exact finite checks of surrounding-exterior swap and RP obstruction.
No continuous Wilson integration or continuum mass-gap test.
"""
from fractions import Fraction as F
from itertools import product, combinations
from collections import defaultdict


def run():
    checks = 0
    def check(ok):
        nonlocal checks
        assert ok
        checks += 1
    # Positive correlated three-bit source: exterior two bits, interior one.
    states = list(product((-1, 1), repeat=3))
    for r in (F(1, 7), F(1, 2), F(6, 7)):
        p = {s:(1+r*s[0]*s[1]*s[2])/8 for s in states}
        for co in ((1,0,0,0),(1,2,-3,4),(0,0,0,1),(0,1,1,0)):
            def mark(s):
                x,y,z=s
                return F(co[0]*x+co[1]*y+co[2]*z+co[3]*x*y*z)
            pe=defaultdict(F); me=defaultdict(F)
            for s in states:
                pe[s[1:]]+=p[s]; me[s[1:]]+=p[s]*mark(s)
            var=sum(p[s]*(mark(s)-me[s[1:]]/pe[s[1:]])**2 for s in states)
            orbit=F(0); harm=F(0); metr=F(0)
            for s,t in product(states, repeat=2):
                u=(t[0],s[1],s[2]); v=(s[0],t[1],t[2])
                a=p[s]*p[t]; b=p[u]*p[v]; q=a/(a+b)
                d=(mark(s)-mark(u))**2
                orbit+=a*q*(1-q)*d
                harm+=a*b/(a+b)*d/2
                metr+=min(a,b)*d/2
            check(0<=orbit<=var); check(orbit==harm)
            check(metr/2<=orbit<=metr)
    # Two swap-bit exact biased ANOVA: all 16 monomial pairs.
    for p,q in ((F(1,3),F(3,7)),(F(1,2),F(1,2)),(F(1,17),F(16,17))):
        bits=list(product((0,1),repeat=2)); probs=[p,q]
        weight={b:(p if b[0] else 1-p)*(q if b[1] else 1-q) for b in bits}
        subsets=[(),(0,),(1,),(0,1)]
        def basis(b,S):
            out=F(1)
            for j in S: out*=b[j]-probs[j]
            return out
        def norm(S):
            out=F(1)
            for j in S: out*=probs[j]*(1-probs[j])
            return out
        for S,T in product(subsets,repeat=2):
            check(sum(weight[b]*basis(b,S)*basis(b,T) for b in bits)==(norm(S) if S==T else 0))
        for coeff in product(range(-1,2),repeat=4):
            f={b:sum(c*basis(b,S) for c,S in zip(coeff,subsets)) for b in bits}
            mean=sum(weight[b]*f[b] for b in bits)
            check(sum(weight[b]*(f[b]-mean)**2 for b in bits)==sum(c*c*norm(S) for c,S in zip(coeff,subsets) if S))
    # Actual 4x4 periodic plaquette spin incidence, strictly positive law.
    # Integer weights exp(beta sum plaquettes) up to a common factor, e^(2 beta)=3.
    L=4; sites=list(product(range(L),repeat=2)); index={s:i for i,s in enumerate(sites)}
    plaquettes=[tuple(index[( (x+dx)%L,(y+dy)%L)] for dx,dy in ((0,0),(1,0),(0,1),(1,1))) for x,y in sites]
    def obs(s,x,y): return s[index[x%L,y%L]]
    def mark(s): return obs(s,0,0)*obs(s,1,1)
    # For each mark point use three external corners (at coordinate 2).
    def pred(s):
        out=1
        for x,y in ((0,0),(1,1)):
            out*=obs(s,x,2)*obs(s,2,y)*obs(s,2,2)
        return out
    sets=[tuple(index[s] for s in sites if s[ax]==2) for ax in (0,1)]
    ext=tuple(index[s] for s in sites if s[0] not in (0,1) or s[1] not in (0,1))
    mass=[defaultdict(int) for _ in range(3)]; numerator=[defaultdict(int) for _ in range(3)]
    fibre=defaultdict(int); total=0; bad=0; error=0; ground=0
    for s in product((-1,1),repeat=L*L):
        defect=tuple(int(s[a]*s[b]*s[c]*s[d]==-1) for a,b,c,d in plaquettes)
        k=sum(defect); w=3**(L*L-k); total+=w; fibre[defect]+=1
        if k: bad+=w
        else:
            ground+=1; check(mark(s)==pred(s))
        error+=w*(mark(s)-pred(s))**2
        for j,S in enumerate(sets+[ext]):
            key=tuple(s[i] for i in S); mass[j][key]+=w; numerator[j][key]+=w*mark(s)
    check(ground==2**(2*L-1)); check(set(fibre.values())=={ground})
    for j in (0,1): check(all(v==0 for v in numerator[j].values()))
    joint=sum(F(numerator[2][k]**2,v*total) for k,v in mass[2].items())
    check(0<joint<1); check(1-joint<=F(error,total)<=4*F(bad,total))
    check(F(bad,total)<=(1+F(1,3))**(L*L)-1)
    # Site RP factorization: each plaquette is in one closed half.
    for ax in (0,1):
        for cut in range(L):
            plus={(cut+i)%L for i in range(L//2+1)}
            minus={(cut-i)%L for i in range(L//2+1)}
            for row in plaquettes:
                coords={sites[i][ax] for i in row}
                check(coords<=plus or coords<=minus)
    # Exact rectangle boundary cancellation of plaquette defects.
    for x0,y0,x1,y1 in ((0,0,2,2),(1,1,3,3),(0,1,3,2)):
        parity=set()
        for x in range(x0,x1):
            for y in range(y0,y1): parity.symmetric_difference_update(plaquettes[index[x,y]])
        check(parity=={index[x,y] for x in (x0,x1) for y in (y0,y1)})
    # Gauge randomization of crossed Z2 plaquette words: every nonconstant
    # assignment of the four edge labels to copies has a transition vertex.
    for labels in product((0,1),repeat=4):
        if len(set(labels))==1: continue
        vals=[]
        for gauges in product((-1,1),repeat=8):
            out=1
            for j,c in enumerate(labels): out*=gauges[4*c+j]*gauges[4*c+(j+1)%4]
            vals.append(out)
        check(sum(vals)==0)
    print(f'{checks} exact assertions PASS; 4x4 joint predictor norm^2 = {joint} ({float(joint):.6f})')

if __name__=='__main__': run()
