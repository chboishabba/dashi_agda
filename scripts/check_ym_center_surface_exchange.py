"""Exact finite cubical F2 and paired Wilson center-fibre tests.
Not a full continuous Wilson integral or a mass-gap certificate.
"""
from itertools import product, combinations
from fractions import Fraction as F
from random import Random


def run():
    ncheck = 0
    def ck(ok):
        nonlocal ncheck
        assert ok, ncheck
        ncheck += 1
    L=(3,3,3,8)
    sites=list(product(*(range(n) for n in L)))
    faces=list(product(sites,combinations(range(4),2)))
    links=list(product(sites,range(4)))
    fi={p:i for i,p in enumerate(faces)}
    li={e:i for i,e in enumerate(links)}
    def shift(x,i):
        y=list(x); y[i]=(y[i]+1)%L[i]; return tuple(y)
    def bits(x):
        while x:
            b=x&-x; yield b.bit_length()-1; x^=b
    columns=[0]*len(links)
    for k,(x,(i,j)) in enumerate(faces):
        for e in ((x,i),(shift(x,i),j),(shift(x,j),i),(x,j)):
            columns[li[e]]^=1<<k
    adj=[0]*len(faces); cubes=[]
    for x in sites:
        for axes in combinations(range(4),3):
            fs=[]
            for a in axes:
                ij=tuple(i for i in axes if i!=a)
                fs.extend([fi[x,ij],fi[shift(x,a),ij]])
            mask=sum(1<<p for p in fs); cubes.append(mask)
            for p in fs: adj[p]|=mask^(1<<p)
    def delta(x):
        y=0
        for i in bits(x): y^=columns[i]
        return y
    def components(y):
        while y:
            front=y&-y; c=0
            while front:
                c|=front; nxt=0
                for p in bits(front): nxt|=adj[p]
                front=nxt&y&~c
            yield c; y^=c
    def solver(cols):
        basis={}
        for i,v in enumerate(cols):
            h=1<<i
            while v:
                k=v.bit_length()-1
                if k not in basis: basis[k]=(v,h); break
                w,g=basis[k]; v^=w; h^=g
        def lift(v):
            h=0
            while v:
                k=v.bit_length()-1
                if k not in basis: return None
                w,g=basis[k]; v^=w; h^=g
            return h
        return lift
    lift=solver(columns)
    cycles=[]
    for i,j in combinations(range(4),2):
        cycles.append(sum(1<<fi[x,(i,j)] for x in sites if all(x[k]==0 for k in range(4) if k not in (i,j))))
    rng=Random(408)
    for _ in range(40):
        h=sum(1<<i for i in rng.sample(range(len(links)),rng.randint(1,30)))
        d=delta(h); cs=list(components(d)); ck(sum(cs)==d)
        for c in cs:
            ck(all((c&m).bit_count()%2==0 for m in cubes))
            isexact=all((c&m).bit_count()%2==0 for m in cycles)
            q=lift(c); ck((q is not None)==isexact)
            if q is not None: ck(delta(q)==c)
    # A genuinely nontrivial closed sheet is not in the image of delta.
    sheet=sum(1<<fi[x,(0,1)] for x in sites if x[0]==x[1]==0)
    ck(all((sheet&m).bit_count()%2==0 for m in cubes)); ck(lift(sheet) is None)
    # Exact conditional Wilson sign weights, on a finite inventory with
    # all other center links fixed. Q8 lifts yield traces 0,+/-1.
    # Full cube topology is retained, no independently sampled plaquettes.
    def mul(a,b):
        w,x,y,z=a; t,u,v,r=b
        return (w*t-x*u-y*v-z*r,w*u+x*t+y*r-z*v,w*v-x*r+y*t+z*u,w*r+x*v-y*u+z*t)
    def inv(a): return (a[0],-a[1],-a[2],-a[3])
    q8=[tuple(s*int(i==j) for i in range(4)) for j in range(4) for s in (-1,1)]
    chosen=[li[((0,0,0,t),i)] for t in (1,5) for i in (0,1)]
    cols=[columns[i] for i in chosen]; sublift=solver(cols)
    def sd(h):
        v=0
        for k in bits(h): v^=cols[k]
        return v
    pf=fi[((0,0,0,1),(0,1))]; pg=fi[((0,0,0,5),(0,1))]
    invmask=(1<<pf)|(1<<pg)
    # use deterministic non-Abelian Q8 backgrounds, with marked traces
    # nonzero; some have a frustrated sign inventory.
    for trial in range(6):
        u=[rng.choice(q8) if trial else q8[1] for _ in links]
        # force two literal marked plaquettes to have nonzero trace
        for t in (1,5):
            x=(0,0,0,t)
            for e in ((x,0),(shift(x,0),1),(shift(x,1),0),(x,1)): u[li[e]]=q8[1]
        trace=[]
        for x,(i,j) in faces:
            trace.append(mul(mul(mul(u[li[x,i]],u[li[shift(x,i),j]]),inv(u[li[shift(x,j),i]])),inv(u[li[x,j]]))[0])
        active=0
        for c in cols: active|=c
        scores={}; marks={}; weights={}
        for h in range(16):
            d=sd(h)
            tr=lambda p: trace[p]*(-1 if (d>>p)&1 else 1)
            scores[h]=sum(tr(p) for p in bits(active) if 3 not in faces[p][1])
            weights[h]=F(2)**sum(tr(p) for p in bits(active))
            marks[h]=(tr(pf),tr(pg))
        Z=sum(weights.values()); A=sum(weights[h]*scores[h] for h in weights)/Z
        cov=F(0); tangent=F(0)
        for h,k in product(weights,repeat=2):
            d=sd(h^k); cs=list(components(d)); selected=0
            for c in cs:
                ck(not (c&(1<<pf) and c&(1<<pg)))
                if c&(1<<pf): selected|=c
            q=sublift(selected); ck(q is not None)
            h2,k2=h^q,k^q
            ck(sd(h2^k2)==d); ck((h2^q,k2^q)==(h,k))
            ck(weights[h]*weights[k]==weights[h2]*weights[k2]); ck(scores[h]+scores[k]==scores[h2]+scores[k2])
            f,g=marks[h]; f2,g2=marks[k]
            ck(marks[h2]==(f2,g)); ck(marks[k2]==(f,g2))
            term=weights[h]*weights[k]*(f-f2)*(g-g2)/(2*Z*Z)
            cov+=term; tangent+=term*(scores[h]+scores[k]-2*A)
        ck(cov==0); ck(tangent==0)
    # two-replica rough-set bound and connected-walk factor, rational check
    for m in range(1,20):
        for q in (F(1,4),F(1,16),F(1,64)):
            # q represents exp(-lambda/2), per-set union factor 2q
            ck(sum(F(__import__('math').comb(m,k))*q**m for k in range(m+1))==(2*q)**m)
    print(f'PASS: {ncheck} exact assertions')

if __name__=='__main__': run()
