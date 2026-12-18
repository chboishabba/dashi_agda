"""Positive-weight matrix surface quadrature on existing IGRF return band.
Reference geometry only; no physical source or material intervention selection.
Local discrepancy is not a certified continuum bound.
"""
import argparse,json
from pathlib import Path
import numpy as np
from scipy.constants import c
from solar_earth_p0_igrf_mapping import coefficients,field,trace,R
from solar_earth_p0_vector_trace import vector_basis,radial,RE
from solar_earth_p0_mapped_transport import reduce
from solar_earth_p0_global_reduced import reduced
from solar_earth_p0_global_receiving import herm,ports,save

def center(cell):
    a,b,l,r=cell
    return ((a+b)/2,(l+r)/2)
def children(cell):
    a,b,l,r=cell;m=(a+b)/2;n=(l+r)/2
    return [(x,y,u,v) for x,y in ((a,m),(m,b)) for u,v in ((l,n),(n,r))]
def area(cell):
    a,b,l,r=cell
    return (b-a)*(r-l)

class Integrator:
    def __init__(self,coeff,f,lmax,segments):
        self.g,self.h=coefficients(coeff);self.f=np.asarray(f,float)
        self.lmax=lmax;self.segments=segments;self.cache={}
        if self.f.ndim!=1 or not len(self.f) or not np.isfinite(self.f).all() or min(self.f)<=0 or min(lmax,segments)<1:raise ValueError("invalid reference")
    def evaluate(self,points):
        new=list(dict.fromkeys(p for p in points if p not in self.cache))
        for start in range(0,len(new),128):
            pp=new[start:start+128];rows=[]
            for z,l in pp:
                p=np.arcsin(z)
                x=R*np.array([np.cos(p)*np.cos(l),np.cos(p)*np.sin(l),z])
                U=np.array([[-z*np.cos(l),-np.sin(l)],[-z*np.sin(l),np.cos(l)],[np.cos(p),0.]])
                a=trace(x,U,self.g,self.h,self.segments)
                if a["status"]!="return" or x@field(x,self.g,self.h)>=0 or a["xyz"][-1]@field(a["xyz"][-1],self.g,self.h)<=0 or a["flux_error"]>1e-5:raise ValueError("unresolved return-label support")
                a.update(U=U,weight=R*R);rows.append(a)
            N=np.array([a["U"].T@vector_basis(a["xyz"][0],self.lmax)/R for a in rows])
            S=np.array([a["Jhit"].T@vector_basis(a["xyz"][-1],self.lmax)/R for a in rows])
            ds=np.array([a["ds"] for a in rows]);W=np.array([a["metric"]*a["weight"] for a in rows]);vals=[]
            for f in self.f:
                w=2*np.pi*f*RE/c;z=.12+1j*w;gamma=np.sqrt(z*1j*w);u=gamma*ds
                a=(gamma/z/np.tanh(u))[...,None,None]*W;b=(-gamma/z/np.sinh(u))[...,None,None]*W
                L,C,D=reduce(a,b)
                vals.append(N.transpose(0,2,1)@(L@N+C@S)+S.transpose(0,2,1)@(C.transpose(0,2,1)@N+D@S))
            for p,v in zip(pp,np.array(vals).transpose(1,0,2,3)):self.cache[p]=v
    def panels(self,cells):
        self.evaluate([center(k) for cell in cells for k in [cell,*children(cell)]])
        out=[]
        for cell in cells:
            fine=sum(self.cache[center(k)] for k in children(cell))/4
            out.append((cell,area(cell)*fine,area(cell)*(fine-self.cache[center(cell)])))
        return out
    def refine(self,pan,scale,count):
        order=sorted(range(len(pan)),key=lambda j:np.max(np.linalg.norm(pan[j][2],axis=(1,2))/scale),reverse=True)
        ids=set(order[:count])
        new=self.panels([k for j in sorted(ids) for k in children(pan[j][0])])
        return [p for j,p in enumerate(pan) if j not in ids]+new

def main():
    p=argparse.ArgumentParser()
    p.add_argument("input",type=Path);p.add_argument("profile",type=Path);p.add_argument("out",type=Path)
    p.add_argument("--lmax",type=int,default=3);p.add_argument("--segments",type=int,default=96)
    p.add_argument("--nlat",type=int,default=4);p.add_argument("--nlon",type=int,default=16)
    p.add_argument("--refine-count",type=int,default=16);p.add_argument("--rounds",type=int,default=2)
    p.add_argument("--frequencies",type=float,nargs="+",default=[.1,1.,7.83,14.3,26.,32.])
    a=p.parse_args()
    if min(a.nlat,a.nlon,a.refine_count)<1 or a.rounds<0: p.error("invalid quadrature")
    inp=json.loads(a.input.read_text());t=np.loadtxt(a.profile,delimiter=",",skiprows=1)
    it=Integrator(inp["coeffs"],a.frequencies,a.lmax,a.segments)
    lo,hi=np.sin(np.radians([20.,50.]));zs=np.linspace(lo,hi,a.nlat+1);ls=np.linspace(0,2*np.pi,a.nlon+1)
    pan=it.panels([(u,v,l,r) for u,v in zip(zs,zs[1:]) for l,r in zip(ls,ls[1:])])
    scale=np.maximum(np.linalg.norm(sum(x[1] for x in pan),axis=(1,2)),1e-300)
    n=2*a.lmax*(a.lmax+2);P=ports(3*n,np.r_[0:n,2*n:3*n]);B=ports(3*n,np.arange(n,2*n))
    rec=dict(scope="ADAPTIVE_REFERENCE_NOT_PHYSICAL_ADMISSION",frequencies=a.frequencies,rows=[],physical_admission=False)
    previous=None
    for stage in range(a.rounds+1):
        Y=sum(x[1] for x in pan);err=sum(np.linalg.norm(x[2],axis=(1,2)) for x in pan)
        if abs(sum(area(x[0]) for x in pan)-(hi-lo)*2*np.pi)>1e-10:raise ValueError("panel support")
        row=dict(stage=stage,traced_points=len(it.cache),panels=len(pan),rows=[]);cur=[]
        for i,f in enumerate(a.frequencies):
            A=radial(t,a.lmax,f,125.);A[-n:,-n:]+=Y[i]
            z=reduced(A,herm(A),P,B);cur.append(z["receiver"])
            row["rows"].append(dict(f=f,local_discrepancy_sum=float(err[i]),ledger=z["ledger"],receiver_change_operator=None if previous is None else float(np.linalg.norm(cur[-1]-previous[i],2))))
        previous=cur;rec["rows"].append(row);save(a.out,rec)
        print(json.dumps(row),flush=True)
        if stage<a.rounds:pan=it.refine(pan,scale,a.refine_count)
if __name__=="__main__":main()
