"""Chronological box enclosure for the ORIGINAL four reaction rates.
Inputs are post-drift population/field/heat boxes. No reference trajectory.
Real arithmetic enclosure evaluated in floats (not outward rounded).
Not a certificate for the new electron-energy constitutive law.
"""
import numpy as np
from atmospheric_plasma_core import affordable_extent

STOICH=np.array([[-1,1,1,0],[-1,0,-1,1],[1,-1,-1,0],[2,-1,0,-1]])
SLOPES=((.8,1/8),(-.15,1/8),(-.8,-1/8),(-.65,-1/4))

def root_upper(cap,budget,cost):
    if cost(cap)<=budget:return cap
    lo,hi=0.,cap
    for _ in range(52):
        x=(lo+hi)/2
        if x==lo or x==hi:break
        if cost(x)<=budget:lo=x
        else:hi=x
    return hi

def reaction_box(dt,ends,incident,nodes,pl,pu,dl,du,hl,hu,react=True):
    pl,pu,dl,du,hl,hu=[np.array(x,float).copy() for x in (pl,pu,dl,du,hl,hu)]
    if np.any(pl<0) or np.any(hl<0) or np.any(pl>pu) or np.any(dl>du) or np.any(hl>hu):raise ValueError('invalid box')
    # D remains frozen across the complete reaction stage.
    al=np.where((dl<=0)&(du>=0),0.,np.minimum(abs(dl),abs(du)));au=np.maximum(abs(dl),abs(du));extents=[]
    def mass(p,edges):return 1+(p[ends[edges],1]+p[ends[edges],3]).sum(axis=1)/8
    def rates(p,f):
        n,q,e,a=p;return np.array([.03*n*e*f*f/(1+f*f),.08*n*e,.12*q*e,.06*q*a])*dt
    for v in nodes:
        edges=incident[v];fl=float(np.mean(al[edges]/mass(pu,edges)));fu=float(np.mean(au[edges]/mass(pl,edges)))
        for k,d in enumerate(STOICH):
            neg=d<0;c,s=SLOPES[k];cl=min(rates(pl[v],fl)[k],float(np.min(pl[v,neg]/(-d[neg])))) if react else 0.
            cu=min(rates(pu[v],fu)[k],float(np.min(pu[v,neg]/(-d[neg])))) if react else 0.
            ml=mass(pl,edges);mu=mass(pu,edges);a=al[edges]**2;b=au[edges]**2
            # At a feasible extent m+s*x >= 1; clamp lower Hodge for the
            # energy interval if an uncertain cap extends beyond a corner.
            def revision(x,m,z):return float(-s*x*np.sum(z/(2*m*np.maximum(1.,m+s*x))))
            low=lambda x:c*x+revision(x,ml,b) if s>0 else c*x+revision(x,mu,a)
            high=lambda x:c*x+revision(x,mu,a) if s>0 else c*x+revision(x,ml,b)
            # At the common lower cap every corner is donor feasible; upper
            # envelope is convex there. For the upper root only use the
            # unclamped convex lower envelope (m=mu for recombination).
            xl=affordable_extent(cl,hl[v],high)
            xu=root_upper(cu,hu[v],low) if np.all((ml if s>0 else mu)+s*cu>=1) else cu
            xu=max(xl,xu)
            # Bound signed storage independently from chemical slope; each
            # fixed-state revision is monotone in extent, with sign -s.
            rl=revision(xu,ml,b) if s>0 else revision(xl,mu,a)
            ru=revision(xl,mu,a) if s>0 else revision(xu,ml,b)
            costlo=min(c*xl,c*xu)+rl;costhi=max(c*xl,c*xu)+ru
            pl[v]=np.maximum(0.,pl[v]+np.minimum(d*xl,d*xu));pu[v]+=np.maximum(d*xl,d*xu)
            hl[v]=max(0.,hl[v]-costhi);hu[v]=max(0.,hu[v]-costlo)
            extents.append((int(v),k,float(xl),float(xu)))
    return pl,pu,hl,hu,extents

def reaction_tube(a,r,p,D,heat,records):
    from atmospheric_stability_core import Radius
    pl,pu,hl,hu,extents=reaction_box(a.dt,a.ends,a.incident,a.nodes,np.maximum(0,p-r.P),p+r.P,D-r.W,D+r.W,np.maximum(0,heat-r.H),heat+r.H)
    P=float(np.maximum(abs(a.pop-pl),abs(a.pop-pu)).sum());H=float(np.maximum(abs(a.heat-hl),abs(a.heat-hu)).sum())
    if len(records)!=len(extents):raise ValueError('reaction chronology mismatch')
    F=0.
    for (v,k,lo,hi),record in zip(extents,records):
        if (v,k)!=tuple(record[:2]):raise ValueError('reaction order mismatch')
        F+=max(abs(record[3]-lo),abs(record[3]-hi))
    return Radius(P,r.W,H),dict(F=F,method='active reaction box',events=len(extents))
