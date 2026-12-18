"""TG156 finite exact controls for marked phase/energy fibre affinity.
Energy levels are integer multiples of log(2); no Wilson integration.
"""
from fractions import Fraction as F
from itertools import product
from math import isqrt
from random import Random
from collections import defaultdict

checks=0

def check(ok):
    global checks
    assert ok
    checks+=1

def sqrt_bounds(x, scale=10**16):
    assert x>=0
    t=isqrt(x.numerator*scale*scale//x.denominator)
    lo=F(t,scale)
    return lo, lo if lo*lo==x else F(t+1,scale)

def affinity_bounds(m,n,pairs):
    lo=hi=F(0)
    for a,b in pairs:
        l,h=sqrt_bounds(m.get(a,F(0))*n.get(b,F(0)))
        lo+=l;hi+=h
    return lo,hi

def capacities(energy,charge,H,L,cut,width,offset,labels=None):
    N=len(energy); z=sum(F(2)**(-2*L*e) for e in energy)
    w=[F(2)**(-2*L*e)/z for e in energy]
    # H stores real matrix entries; the general bound uses |H_ij|^2.
    key=[((e-offset)//width,q,0 if labels is None else labels[i]) for i,(e,q) in enumerate(zip(energy,charge))]
    out=defaultdict(F); inc=defaultdict(F)
    for i in range(N):
        if energy[i]>=cut:
            out[key[i]]+=w[i]*sum(H[i][j]**2 for j in range(N))
            inc[key[i]]+=w[i]*sum(H[j][i]**2 for j in range(N))
    return w,key,out,inc

rng=Random(156)
for seed in range(36):
    N=9; charge=[i%3 for i in range(N)]; energy=[0]+[rng.randrange(1,7) for _ in range(N-1)]
    c=seed%3
    H=[[F(rng.randrange(-3,4),3) if (charge[i]-charge[j])%3==c else F(0) for j in range(N)] for i in range(N)]
    for L in (4,6):
        l=L//2-1
        for cut in (0,2):
            for nu,width in ((1,2),(1,3),(2,4)):
                w,_,_,_=capacities(energy,charge,H,L,cut,width,0)
                J=[(i,j) for i,j in product(range(N),repeat=2) if min(energy[i],energy[j])>=cut and abs(energy[i]-energy[j])<=nu and (charge[i]-charge[j])%3==c]
                z=sum(F(2)**(-2*L*e) for e in energy)
                def geom(i,j): return F(2)**(-L*(energy[i]+energy[j]))/z*H[i][j]**2
                def contrast(i,j):
                    r=F(2)**(energy[i]-energy[j]);return (r-1/r)**2/4
                C=sum(geom(i,j) for i,j in J)
                V=sum(geom(i,j)*contrast(i,j) for i,j in J)
                # Direct velocity at midpoint (and unequal pads with the exact tilt).
                for d in (0,1):
                    ll=l+d;rr=l-d
                    direct=sum(F(2)**(-2*ll*energy[i]-2*rr*energy[j])*(F(2)**(-2*energy[i])-F(2)**(-2*energy[j]))**2*H[i][j]**2/(4*z) for i,j in J)
                    tilted=sum(geom(i,j)*contrast(i,j)*F(2)**(-(ll-rr)*(energy[i]-energy[j])) for i,j in J)
                    check(direct==tilted)
                    check(direct<=F(2)**(abs(ll-rr)*nu)*V)
                mx=(F(2)**nu-F(2)**(-nu))**2/4
                check(V<=mx*C)
                sumret=F(0); sumupper=F(0)
                for off in range(width):
                    w,key,out,inc=capacities(energy,charge,H,L,cut,width,off)
                    # Matched packets; destination charge = source charge + c.
                    pp=[(a,(a[0],(a[1]-c)%3,a[2])) for a in out]
                    _,up=affinity_bounds(out,inc,pp); sumupper+=up
                    ret=[(i,j) for i,j in J if key[i][0]==key[j][0]]
                    sumret+=sum(geom(i,j) for i,j in ret)
                    blocks=defaultdict(list)
                    for i,j in ret: blocks[key[i],key[j]].append((i,j))
                    for (a,b),ij in blocks.items():
                        M=sum(geom(i,j) for i,j in ij)
                        R=sum(w[i]*H[i][j]**2 for i,j in ij)
                        S=sum(w[j]*H[i][j]**2 for i,j in ij)
                        check(M*M<=R*S<=out[a]*inc[b])
                    check(sum(geom(i,j) for i,j in ret)<=up)
                    # Refine the same packet by a compatible energy subdivision.
                    _,fine,fo,fi=capacities(energy,charge,H,L,cut,1,off)
                    fpp=[(a,(a[0],(a[1]-c)%3,a[2])) for a in fo]
                    groups=defaultdict(list)
                    for a,b in fpp:
                        parent=(a[0]//width,a[1],a[2]);groups[parent].append((a,b))
                    for a,ab in groups.items():
                        check(sum(fo[x] for x,y in ab)<=out[a]);
                        pb=(a[0],(a[1]-c)%3,a[2]);check(sum(fi.get(y,F(0)) for x,y in ab)<=inc.get(pb,F(0)))
                check(sumret==sum((width-abs(energy[i]-energy[j]))*geom(i,j) for i,j in J))
                check((width-nu)*C<=sumret<=sumupper)
                check(V<=mx*sumupper/(width-nu))

# Normal multiplication case: marked C3 character deficit. Exact rational
# square roots from integer squares, plus arbitrary rational interval checks.
for a,b,c in product(range(0,12),repeat=3):
    m=[F(a*a),F(b*b),F(c*c)]; M=sum(m)
    if not M: continue
    affinity=F(a*b+b*c+c*a)
    chi2=sum(x*x for x in m)-sum(m[i]*m[(i+1)%3] for i in range(3))
    check(M-affinity==F((a-b)**2+(b-c)**2+(c-a)**2,2))
    check(M-affinity>=chi2/(2*M))
    check(0<=affinity<=M)
    check((affinity==M)==(a==b==c))

# Common conserved spectator address: all actual marked pairs have s=t.
# Refining by this label and averaging a translated energy clock gives an
# identical bound after summing independent spectator thermal weights.
for seed in range(12):
    energy=[0,1,2,3,4,5]; charge=[i%3 for i in range(6)]; L=4; width=3
    H=[[F(rng.randrange(-3,4)) if (charge[i]-charge[j])%3==1 else F(0) for j in range(6)] for i in range(6)]
    es=[0,seed%3+1,seed%4+3]; zs=sum(F(2)**(-2*L*e) for e in es)
    ws=[F(2)**(-2*L*e)/zs for e in es]
    for off in range(width):
        for s,t in enumerate(es):
            _,key,out,inc=capacities(energy,charge,H,L,0,width,(off-t)%width)
            E=[e+t for e in energy];_,ks,os,ins=capacities(E,charge,H,L,0,width,off)
            # Conditional normalized weights and packets are identical up to a common bucket translation.
            shift=(t-off+(off-t)%width)//width
            for a,v in out.items():
                b=(a[0]+shift,a[1],a[2]);check(os[b]==v);check(ins[b]==inc[a])
                check(ws[s]**2*os[b]*ins[b]==(ws[s]*v)*(ws[s]*inc[a]))
        check(sum(ws)==1)
# Packet-specific positive folded moment allocations for the complete mixed row.
def mm(A,B):
    return tuple(tuple(sum(x*y for x,y in zip(row,col)) for col in zip(*B)) for row in A)
def mt(A): return tuple(zip(*A))
def mp(A,n):
    R=tuple(tuple(F(i==j) for j in range(len(A))) for i in range(len(A)))
    for _ in range(n): R=mm(R,A)
    return R

for seed in range(18):
    N=6; energy=[0]+[rng.randrange(1,6) for _ in range(N-1)]; charge=[i%3 for i in range(N)]; c=seed%3
    A=tuple(tuple(F(rng.randrange(-3,4),3) if (charge[i]-charge[j])%3==c else F(0) for j in range(N)) for i in range(N))
    lam=[F(2)**(-e) for e in energy]
    for L,n in ((4,2),(4,4),(6,2),(8,4)):
        z=sum(x**(2*L) for x in lam); v=2*L//n-2
        check(v>=0 and v%2==0)
        w=[x**(2*L)/z for x in lam]
        ca=[]; ra=[]
        for B in (mm(A,mt(A)),mm(mt(A),A)):
            M=tuple(tuple(lam[i]**(v//2)*B[i][j]*lam[j]**(v//2) for j in range(N)) for i in range(N))
            Mn=mp(M,n); Bn=mp(B,n)
            r=[Mn[i][i]/z for i in range(N)]; R=[lam[i]**(2*L-2)*B[i][i]/z for i in range(N)]
            check(sum(r)<=sum(Bn[i][i]*lam[i]**(2*L-2*n) for i in range(N))/z)
            check(all(x>=0 for x in r)); ca.append(R);ra.append(r)
            for i in range(N): check(R[i]**n<=w[i]**(n-1)*r[i])
        for cut in (0,2):
            nu=1;width=2; total=F(0); upper=F(0)
            J=[(i,j) for i,j in product(range(N),repeat=2) if min(energy[i],energy[j])>=cut and abs(energy[i]-energy[j])<=nu and (charge[i]-charge[j])%3==c]
            def g(i,j): return (lam[i]*lam[j])**(L-1)*A[i][j]**2/z
            target=sum(g(i,j) for i,j in J)
            for off in range(width):
                keys=[((e-off)//width,q) for e,q in zip(energy,charge)]
                W=defaultdict(F); C=[defaultdict(F),defaultdict(F)]; R=[defaultdict(F),defaultdict(F)]
                for i,p in enumerate(keys):
                    if energy[i]<cut: continue
                    W[p]+=w[i]
                    for d in (0,1): C[d][p]+=ca[d][i]; R[d][p]+=ra[d][i]
                pairs=[(p,(p[0],(p[1]-c)%3)) for p in W]
                for p in W:
                    for d in (0,1): check(C[d][p]**n<=W[p]**(n-1)*R[d][p])
                ret=sum(g(i,j) for i,j in J if keys[i][0]==keys[j][0]);total+=ret
                clo,chi=affinity_bounds(C[0],C[1],pairs);upper+=chi
                wlo,whi=affinity_bounds(W,W,pairs);rlo,rhi=affinity_bounds(R[0],R[1],pairs)
                check(ret<=chi)
                # Rational enclosure of the exact Holder statement for the
                # actual retained marked sum (no numerical radical tolerance).
                check(ret**n<=whi**(n-1)*rhi)
                check(sum(R[0].values())<=sum(ra[0]) and sum(R[1].values())<=sum(ra[1]))
            check((width-nu)*target<=total<=upper)
            for l in range(1,L-2):
                r=L-2-l
                val=sum(lam[i]**(2*(l+1))*lam[j]**(2*r)*A[i][j]**2/z for i,j in J)
                check(val<=F(2)**(nu*abs(l+1-r))*target)

# Original BC5 (not just the three-slice stencil), equal and unequal pads.
for seed in range(24):
    energy=[0]+[rng.randrange(1,5) for _ in range(5)]; lam=[F(2)**(-e) for e in energy]
    H=[[F(rng.randrange(-3,4)) for j in energy] for i in energy]
    for b in (2,4,6):
        for u,v in ((1,1),(1,3),(3,1)):
            L=u+v+2*b; z=sum(x**(2*L) for x in lam)
            for i,j in product(range(6),repeat=2):
                x,y=lam[i],lam[j];r=(x/y)**(b//2);w=(x*y)**L*H[i][j]**2/z*(x/y)**(u-v)
                D=x**(2*u+b)*y**(2*v+b)*(x**b-y**b)**2*H[i][j]**2/z
                E=x**(2*u)*y**(2*v)*(x**b-y**b)**4*H[i][j]**2/z
                check(D==w*(r-1/r)**2)
                check(E==w*(r-1/r)**4)

# Positive configuration-kernel twist: a cyclic permutation with real,
# commuting positive symmetric transfer and a phase-invariant mark square.
for seed in range(16):
    N=6; t=F(seed+1,20); K=tuple(tuple(t*F(i==j)+(1-t)/N for j in range(N)) for i in range(N))
    rot=[(i//3)*3+(i+1)%3 for i in range(N)]
    U=tuple(tuple(F(j==rot[i]) for j in range(N)) for i in range(N))
    check(mm(K,U)==mm(U,K))
    h2=[F((i//3+1)**2) for i in range(N)]
    lower=min(K[rot[i]][j]/K[i][j] for i,j in product(range(N),repeat=2))
    for period in (4,6,12):
        T=mp(K,period); z0=sum(T[i][i] for i in range(N)); M=sum(T[i][i]*h2[i] for i in range(N))/z0
        z=sum(T[rot[i]][i]*h2[i] for i in range(N))/z0
        check(0<lower*M<=z<=M)
        P0=tuple(tuple((F(i==j)+U[i][j]+mm(U,U)[i][j])/3 for j in range(N)) for i in range(N))
        PT=mm(P0,T);m0=sum(PT[i][i]*h2[i] for i in range(N))/z0
        check(3*m0==M+2*z)
        check(all(T[rot[i]][j]>=lower*T[i][j] for i,j in product(range(N),repeat=2)))

print(f'{checks} exact rational assertions PASS')
