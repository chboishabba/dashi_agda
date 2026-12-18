"""Exact finite product-mixture comparator for native white-shell reintegration.
This is a rational surrogate, not a full Wilson integral or Agda acceptance.
"""
from fractions import Fraction as F
from itertools import product, combinations

N=4
SUPPORTS=({0},{0,1},{1,2},{2,3},{3})
BASE=((0,F(1,2)),(-1,F(1,4)),(1,F(1,4)))
TAIL=((-2,F(1,2)),(2,F(1,2)))
EPS=F(1,128)


def submasks(mask):
    sub=mask
    while True:
        yield sub
        if sub==0: return
        sub=(sub-1)&mask


def bitset(mask,n=N):
    return [i for i in range(n) if (mask>>i)&1]


def factors(z,seed):
    return (F((seed+1)*z[0],128),F(z[0]*z[1],128),
            F(z[1]*z[2],192),F(z[2]*z[3],256),F(z[3]**2,192))


def mul(xs):
    out=F(1)
    for x in xs: out*=x
    return out


def components(mask):
    rest=set(bitset(mask,len(SUPPORTS))); out=[]
    while rest:
        comp={min(rest)};rest-=comp
        while True:
            more={j for j in rest if any(SUPPORTS[j]&SUPPORTS[i] for i in comp)}
            if not more:break
            rest-=more;comp|=more
        out.append(sum(1<<i for i in comp))
    return out


def moments(s,seed):
    measures=[tuple((z,(1-t)*w) for z,w in BASE)+tuple((z,t*w) for z,w in TAIL) for t in s]
    activities=[F(0)]*(1<<len(SUPPORTS));marks=[F(0)]*4
    for row in product(*measures):
        z=tuple(x for x,_ in row);w=mul(y for _,y in row)
        if not w:continue
        f=factors(z,seed)
        products=[F(1)]*len(activities)
        for m in range(1,len(products)):
            bit=m&-m;products[m]=products[m^bit]*f[bit.bit_length()-1]
        for m,v in enumerate(products):activities[m]+=w*v
        weight=w*mul(1+x for x in f)
        for k,M in enumerate((1,z[0],z[3],z[0]*z[3])):marks[k]+=weight*M
    return activities,marks


def main():
    count=0
    for seed in range(3):
        vertices={m:moments([F((m>>i)&1) for i in range(N)],seed) for m in range(1<<N)}
        zero=vertices[0][0]
        fmax=[max(abs(factors(z,seed)[j]) for z in product(range(-2,3),repeat=N)) for j in range(len(SUPPORTS))]
        for s in ([EPS]*N,[EPS,2*EPS,0,3*EPS],[F(1,4)]*N):
            act,mark=moments(s,seed)
            # Exact positive cutoff mixture and the four original marked masses.
            mix=[F(0)]*4
            for m,(_,v) in vertices.items():
                prob=mul(s[i] if m>>i&1 else 1-s[i] for i in range(N))
                for j in range(4):mix[j]+=prob*v[j]
            assert mix==mark;count+=4
            assert mark[0]==sum(act);count+=1
            gas=sum(mul(act[c] for c in components(m)) for m in range(len(act)))
            assert gas==mark[0];count+=1
            for m in range(len(act)):
                ids=bitset(m,len(SUPPORTS));U=set().union(*(SUPPORTS[j] for j in ids))
                assert act[m]==mul(act[c] for c in components(m));count+=1
                # Product coupling: no change unless at least one touched site is a tail.
                b=2*sum(s[i] for i in U)*mul(fmax[j] for j in ids)
                assert abs(act[m]-zero[m])<=b;count+=1
                # Exact multilinear defect coefficients by finite inclusion-exclusion.
                recon=F(0)
                for D in range(1<<N):
                    coef=sum((-1)**(D.bit_count()-J.bit_count())*vertices[J][0][m] for J in submasks(D))
                    if any(i not in U for i in bitset(D)):
                        assert coef==0;count+=1
                    assert abs(coef)<=2**D.bit_count()*mul(fmax[j] for j in ids);count+=1
                    recon+=coef*mul(s[i] for i in bitset(D))
                assert recon==act[m];count+=1
            # Same normalized mixed-log response, retaining all sectors and denominator.
            z,f,g,fg=mark; zz,ff,gg,ffgg=mix
            assert fg/z-f*g/z**2==ffgg/zz-ff*gg/zz**2;count+=1
    # Rooted reserve arithmetic: (1+2r)^|X| fits the per-label exponential weight.
    for n in range(1,65):
        r=F(1,128);w=F(65,64)
        assert (1+2*r)**n==w**n;count+=1
        # epsilon/r small; geometric Cauchy tail for all orders in a common fugacity.
        t=F(1,8)
        assert sum(t**j for j in range(1,n+1))<=t/(1-t);count+=1
    print('EXACT',count,'PASS; finite rational shell mixture, connected labels, defect support, four marked masses',flush=True)

if __name__=='__main__':main()
