"""Local radial subcomplex and signed transport regression (not full planet)."""
import json
import numpy as np
from scipy.sparse import csr_matrix
from solar_earth_p0_path_current import chart,weak_check,deposit
from solar_earth_p0_causal_vector import radial_cell
from solar_earth_p0_conservative_transport import step


def fixture(lmax):
    m=lmax*(lmax+2); z=120500.; d=1000.; re=6371200.
    blocks=[]; maps=[]; n=0; rows=[]; K0=[]; K1=[]
    for j in range(2*m):
        l=int(np.sqrt(j%m+1)); te=j>=m
        u=np.arange(n,n+4);n+=4; aux=[]
        for i in range(3):
            r=re+z+(i-1)*d;k=np.sqrt(l*(l+1))/r
            S,D,J=radial_cell(d,k,0.,te);v=np.arange(n,n+len(S)-2);n+=len(v);aux.append(v)
            ids=np.r_[u[i:i+2],v];blocks.append((ids,S,D,J))
            if i==1:rows.append((z,d,[(np.array([v]),np.ones(1)) for v in ids]))
        if not te:
            for i,K in ((1,K0),(2,K1)):
                kprev=np.sqrt(l*(l+1))/(re+z+(i-2)*d);knext=np.sqrt(l*(l+1))/(re+z+(i-1)*d)
                K.append((u[i],aux[i-1][1],aux[i][1],-1/(kprev*d),1/(knext*d)))
    S=np.zeros((n,n));J=S.copy()
    for ids,s,_,j in blocks:S[np.ix_(ids,ids)]+=s;J[np.ix_(ids,ids)]+=j
    def grad(ls):
        K=np.zeros((n,m))
        for j,(u,a,b,c,e) in enumerate(ls):K[[u,a,b],j]=[1,c,e]
        return K
    K=np.c_[grad(K0),grad(K1)]
    assert np.linalg.norm(J@K)<1e-10
    return rows,S,J,K


def main():
    rng=np.random.default_rng(369);checks=0;maxcomm=0.;maxcharge=0.;maxadj=0.;maxenergy=0.;maxgauss=0.;rows_out=[]
    for lmax in (1,2,3,5):
        rows,S,J,K=fixture(lmax); n=len(S)
        # A closed angular polygon at three radial fractions; oriented radial links.
        dirs=[]
        for lat,lon in ((20,0),(35,35),(45,80),(30,130),(25,190),(40,250),(32,310)):
            p,h=np.radians([lat,lon]);dirs.append(np.array([np.cos(p)*np.cos(h),np.cos(p)*np.sin(h),np.sin(p)]))
        vertices=[(t,x) for t in (0.,.4,1.) for x in dirs];edges=[(7*i+j,7*i+(j+1)%7) for i in range(3) for j in range(7)]+[(7*i+j,7*(i+1)+j) for i in range(2) for j in range(7)]
        L,G,C0,C1=chart(rows,lmax,vertices,edges,n);C=np.r_[C0,C1];comm=weak_check(K,L,G,C);maxcomm=max(maxcomm,comm);checks+=1
        # Loop circulation has zero charge divergence but generally nonzero current.
        loop=np.r_[np.ones(7),np.zeros(len(edges)-7)];assert np.linalg.norm(G.T@loop)==0;checks+=1
        assert np.linalg.norm(L@loop)>1e-8;checks+=1
        assert np.linalg.norm(K.T@(L@loop))<1e-10;checks+=1
        # Wrong-sign deposition must fail before a history begins.
        try:weak_check(K,L,G,-C)
        except ValueError:checks+=1
        else:raise AssertionError('wrong Gauss sign')
        for _ in range(16):
            F=rng.uniform(-.1,.1,(len(edges),3));q=np.array([-1.,1.,0.]);dt=.01
            I,dq,err=deposit(L,G,C,K,F,q,dt);maxcharge=max(maxcharge,err);checks+=1
            x=rng.normal(size=n);err=abs(x@I-(L.T@x)@(F@q)/dt)/max(1.,abs(x@I));maxadj=max(maxadj,err);assert err<1e-10;checks+=1
            N=np.full((len(vertices),3),10.);m=np.array([1.,2.,3.]);P=rng.normal(size=(len(vertices),3,3));U=np.full(len(vertices),10.);form=np.zeros(3);el=np.array([[1,0,1],[0,1,1]])
            tr=step(N,P,U,m,q,form,el,G,F,np.zeros((3,0)),np.zeros((len(vertices),0)),np.zeros_like(P),np.zeros(len(vertices)))
            assert np.linalg.norm(tr['charge_change']-dq)<1e-12;checks+=1
            assert np.linalg.norm(tr['charge_residual'])<1e-12;checks+=1
            maxenergy=max(maxenergy,abs(tr['energy_residual']));assert abs(tr['energy_residual'])<1e-9;checks+=1
            # Integrated displacement update from Ampere: skew exchange does not
            # change compact gradient moments. This checks the actual radial block.
            dx=dt*(J@x-I);res=K.T@dx-C@dq
            er=np.linalg.norm(res)/max(1.,np.linalg.norm(C@dq));maxgauss=max(maxgauss,er);assert er<1e-10;checks+=1
            try:step(N,P,U,m,q,form,el,G,F*1e5,np.zeros((3,0)),np.zeros((len(vertices),0)),np.zeros_like(P),np.zeros(len(vertices)))
            except ValueError:checks+=1
            else:raise AssertionError('donor exhaustion')
        rows_out.append(dict(lmax=lmax,states=n,weak_modes=K.shape[1],vertices=len(vertices),edges=len(edges),commutation_error=comm))
    print(json.dumps(dict(scope='RADIAL_SUBCOMPLEX_PATH_CURRENT_NOT_FULL_PLANET',checks=checks,max_commutation=maxcomm,max_charge=maxcharge,max_work_adjoint=maxadj,max_transport_energy=maxenergy,max_gauss_update=maxgauss,rows=rows_out,physical_admission=False),indent=2))
if __name__=='__main__':main()
