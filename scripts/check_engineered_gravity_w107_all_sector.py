"""W97 manufactured all-sector refinement; not original source admission."""
import argparse,json,types
from pathlib import Path
import numpy as np
from check_engineered_gravity_w106_retarded_w97 import Evolution,pack,unpack,free
from check_engineered_gravity_w106_subsidiary_source import blob,geo,maxabs
E=np.diag([-1.,1.,1.,1.,1.]);E4=E[:4,:4];D=.125
A=np.array([[.7,.2,-.3,.4,.15],[.2,.5,.1,.25,-.2],[-.3,.1,-.1,.35,.3],[.4,.25,.35,.6,-.4],[.15,-.2,.3,-.4,.8]],complex)
A[0,3]+=.2j;A[3,0]=A[0,3];A[1,4]+=.1j;A[4,1]=A[1,4]
M=np.array([.4,-.5,.3,.7j],complex)
Mixed=A.copy();Mixed[:4,:4]=0;Mixed[4,4]=0;Rest=A-Mixed

def profile(t,n):
    x=np.asarray(n)/D;u=t-1;f=u**3;ft=3*u*u;ftt=6*u
    _,_,N,Nt,_,B=geo(t,D);Ntt=3*t*np.sinh(D)/B**5
    b=-ft/N;bt=-ftt/N+ft*Nt/N**2;btt=-6/N+2*ftt*Nt/N**2+ft*Ntt/N**2-2*ft*Nt*Nt/N**3
    def mul(a,m):return np.asarray(a)[...,None,None]*m
    H=mul(1+.2*(1-x)**2,Rest)+mul(x*x*(3-2*x),Mixed)
    Hn=mul(-.4*(1-x)/D,Rest)+mul(6*x*(1-x)/D,Mixed)
    Hnn=mul(.4/D**2+0*x,Rest)+mul((6-12*x)/D**2,Mixed)
    J=mul(D*x*x*(x-1),A);Jn=mul(3*x*x-2*x,A);Jnn=mul((6*x-2)/D,A)
    return f*H+b*J,ft*H+bt*J,ftt*H+btt*J,f*Hn+b*Jn,f*Hnn+b*Jnn,f*M,ft*M,ftt*M

def source(owner,fun,t,k,n):
    p,pt,ptt,pn,pnn,m,mv,ma=profile(t,n);Q=np.zeros_like(p);G=np.zeros((len(n),5),complex)
    for i,x in enumerate(n):
        a,c,N,Nn,_=owner.geo(t,x);Bt,B1,B2,B3,U=fun(t,x)
        Q[i]=unpack((N*N*(pack(pnn[i])+(Nn/N-3*c/a)*pack(pn[i])-k*k/a**2*pack(p[i]))+Bt@pack(pt[i])+(1j*k/t*B3+U)@pack(p[i])-pack(ptt[i]))/(2*N*N))
        G[i]=-owner.divtrace(t,k,x,p[i],pt[i],pn[i])
    h=p[0,:4,:4];beta=np.sqrt(1+t**-2);K0=np.diag([-1/beta,-beta,-beta,-beta]);w=t**-4/12;K=t**-2/(3*beta)-w
    T,utt,vtt=owner.material(t,k,h,pt[0,:4,:4],m[0],mv[0],m[1:],mv[1:],np.zeros(4))
    R=(ma-np.r_[utt,vtt])*np.array([K,w,w,w])
    C=E4@(pn[0,:4,:4]-h@K0+K0@h-p[0,4,4]*E4@K0)/2+3*T-np.trace(T)*np.eye(4)
    want,acc,_,skew=owner.boundary(t,k,p[0],pt[0],m,mv,C,R);want[4,4]-=2*G[0,4]
    np.testing.assert_allclose(acc,ma,rtol=1e-11,atol=1e-12);np.testing.assert_allclose(skew,0,atol=1e-12)
    mask=np.ones((5,5),bool);mask[:4,4]=mask[4,:4]=False
    np.testing.assert_allclose(want[mask],pn[0][mask],rtol=1e-11,atol=1e-12)
    np.testing.assert_allclose(free(pt[-1]/owner.geo(t,n[-1])[2]+pn[-1]),0,atol=1e-12)
    return Q,C,R,G

def sectors(p):
    s=p.copy();v=np.zeros_like(p);tt=np.zeros_like(p)
    for a in (1,2):
        for j in (0,3,4):v[...,a,j]=v[...,j,a]=p[...,a,j];s[...,a,j]=s[...,j,a]=0
    tt[...,1,1]=(p[...,1,1]-p[...,2,2])/2;tt[...,2,2]=-tt[...,1,1];tt[...,1,2]=tt[...,2,1]=p[...,1,2];s-=tt
    return dict(scalar=maxabs(s),vector=maxabs(v),tensor=maxabs(tt))

def fixture(owner,k_values=(3.,32.),cells_values=(8,16,32)):
    fun=owner.coefficients();results=[]
    o=types.SimpleNamespace(material=owner.material,boundary=owner.boundary,divtrace=owner.divtrace,geo=owner.geo,coefficients=lambda:fun)
    for k in k_values:
        for cells in cells_values:
            n=np.linspace(0,D,cells+1);cache={}
            def src(t):
                if t not in cache:cache[t]=source(o,fun,t,k,n)
                return cache[t]
            ev=Evolution(o,k,n,src);y=np.zeros(2*len(n)*15+8,complex)
            steps=int(np.ceil(.05/min(.1*ev.dn,.1/(1+k))));dt=.05/steps
            for i in range(steps):y=ev.step(1+i*dt,y,dt)
            p,pt,m,mv=ev.split(y);p0,pt0,_,_,_,m0,mv0,_=profile(1.05,n);_,r=ev.rhs(1.05,y,True)
            out=dict(k=k,cells=cells,steps=steps,metric=sectors(p-p0),velocity=sectors(pt-pt0),material_scalar=maxabs((m-m0)[[0,3]]),material_vector=maxabs((m-m0)[[1,2]]),material_velocity=maxabs(mv-mv0),harmonic=maxabs(r['harmonic']),inner=maxabs(r['inner']),outer_free=maxabs(r['outer_free']),outer_imposed=maxabs(r['outer_imposed_harmonic'])+maxabs(r['outer_imposed_free']))
            assert out['outer_imposed']<1e-10;results.append(out);print(json.dumps(out),flush=True)
    return results

def main():
    p=argparse.ArgumentParser();p.add_argument('--receipt',type=Path,required=True);p.add_argument('--k',type=float,nargs='+',default=[3.,32.]);p.add_argument('--cells',type=int,nargs='+',default=[8,16,32]);a=p.parse_args()
    import check_f8_original_retarded_all_sector as owner
    assert blob(Path(owner.__file__))=='02de72db39ea27abb598d0f586399f9d1ce3e839';owner.pins()
    out=fixture(owner,a.k,a.cells);a.receipt.write_text(json.dumps(dict(results=out,physical_admission=False),indent=2)+'\n')
if __name__=='__main__':main()
