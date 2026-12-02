"""Coefficient-exact wall geometry from GN coordinate metric jets.
Expansion g=g0+eps h+eps**2 p; no factorial. Complex Fourier products,
no conjugation. Fixed reference frame, NOT a comoving observer.
"""
import numpy as np


def mul(spec,*xs):
    from itertools import product
    out=[]
    for j in range(3):
        terms=[np.einsum(spec,*[x[i] for x,i in zip(xs,ids)])
               for ids in product(range(j+1),repeat=len(xs)) if sum(ids)==j]
        out.append(sum(terms))
    return np.array(out)


def inverse(g):
    a=np.linalg.inv(g[0]);b=-a@g[1]@a
    return np.array([a,b,-a@(g[1]@b+g[2]@a)])


def power(x,p):
    a,b,c=x
    if a.real<=0 or abs(a.imag)>1e-12:raise ValueError('invalid reference normal')
    return np.array([a**p,p*a**(p-1)*b,p*a**(p-1)*c+p*(p-1)*a**(p-2)*b*b/2])


def geom(g,d,dd):
    I=inverse(g)
    di=-mul('ab,kbc,cd->kad',I,d,I)
    L=(d.swapaxes(1,2)+d.swapaxes(1,3)-d)/2
    dl=(dd.swapaxes(2,3)+dd.swapaxes(2,4)-dd)/2
    G=mul('ab,bij->aij',I,L)
    dG=mul('kab,bij->kaij',di,L)+mul('ab,kbij->kaij',I,dl)
    R=dG.transpose(0,2,4,1,3)-dG.transpose(0,2,4,3,1)
    R+=mul('aic,cjb->abij',G,G)-mul('ajc,cib->abij',G,G)
    Ric=np.einsum('qabaj->qbj',R)
    scalar=mul('ab,ab->',I,Ric)
    lower=mul('ab,bcij->acij',g,R)
    def wedge(A,B):
        return mul('ac,bd->abcd',A,B)-mul('ad,bc->abcd',A,B)
    dim=g.shape[-1]
    W=lower-(wedge(g,Ric)+wedge(Ric,g))/(dim-2)+2*mul(',abcd->abcd',scalar,wedge(g,g)/2)/((dim-1)*(dim-2))
    return I,di,G,dG,Ric,scalar,lower,W


def wall(g,d,dd):
    I,di,G,dG,Ric,R,lower,W=geom(g,d,dd)
    h=g[:,:4,:4];dh=d[:,:4,:4,:4];ddh=dd[:,:4,:4,:4,:4]
    hi,dhi,H,dH,ri,rs,rl,wi=geom(h,dh,ddh)
    invnorm=power(I[:,4,4],-.5)
    dinvnorm=-.5*mul(',a->a',power(I[:,4,4],-1.5),di[:,:4,4,4])
    K=-mul(',ab->ab',invnorm,G[:,4,:4,:4])
    dK=-mul('c,ab->cab',dinvnorm,G[:,4,:4,:4])-mul(',cab->cab',invnorm,dG[:,:4,4,:4,:4])
    km=mul('ab,bc->ac',hi,K)
    dkm=mul('cab,bd->cad',dhi,K)+mul('ab,cbd->cad',hi,dK)
    tau=np.trace(km,axis1=1,axis2=2)
    cod=np.einsum('qaab->qb',dkm)-np.einsum('qbaa->qb',dkm)
    cod+=mul('aac,cb->b',H,km)-mul('cab,ac->b',H,km)
    normal=mul(',a->a',invnorm,I[:,:,4])
    ricn=mul('a,ab->b',normal,Ric)[:,:4]
    Gnn=mul('a,b,ab->',normal,normal,Ric)-R/2
    gauss=(mul(',->',tau,tau)-mul('ab,ba->',km,km)-rs)/2
    gauss_tensor=rl-lower[:,:4,:4,:4,:4]-(mul('ac,bd->abcd',K,K)-mul('ad,bc->abcd',K,K))
    return dict(bulk_riemann=lower,bulk_weyl=W,intrinsic_riemann=rl,intrinsic_weyl=wi,
                extrinsic=km,intrinsic_connection=H,ricci_normal=ricn,codazzi=cod,gauss_scalar=gauss,
                normal_einstein=Gnn,gauss_tensor_defect=gauss_tensor)


def coframe(t,n):
    B=np.sqrt(1+t*t);a=np.sinh(np.arcsinh(t)-n);c=np.cosh(np.arcsinh(t)-n)
    N=c/B;at=N;an=-c;Nt=a/B**2-c*t/B**3;Nn=-a/B
    D=np.diag([N,a,a,a,1.]);d=np.zeros((5,5,5));dd=np.zeros((5,5,5,5))
    d[0]=np.diag([Nt,at,at,at,0]);d[4]=np.diag([Nn,an,an,an,0])
    Ntt=-3*a*t/B**4+3*c*t*t/B**5;Ntn=-c/B**2+a*t/B**3
    dd[0,0]=np.diag([Ntt,Nt,Nt,Nt,0]);dd[0,4]=dd[4,0]=np.diag([Ntn,Nn,Nn,Nn,0]);dd[4,4]=np.diag([N,a,a,a,0])
    return D,d,dd


def coord(t,n,P):
    D,d,dd=coframe(t,n);h,H,HH=P
    g=D@h@D
    dg=np.array([d[i]@h@D+D@H[i]@D+D@h@d[i] for i in range(5)])
    ddg=np.array([[dd[i,j]@h@D+d[i]@H[j]@D+d[i]@h@d[j]
                   +d[j]@H[i]@D+D@HH[i,j]@D+D@H[i]@d[j]
                   +d[j]@h@d[i]+D@H[j]@d[i]+D@h@dd[i,j]
                   for j in range(5)] for i in range(5)])
    return g,dg,ddg


def fixed_frame(t,dim):
    return np.array([1.,1/t,1/t,1/t]+([1.] if dim==5 else []))


def canonical_frame(t,first,second,out):
    # Symmetric perturbative tetrad, not a material-comoving tetrad.
    for prefix,dim in (('bulk',5),('intrinsic',4)):
        eta=np.diag([-1.]+[1.]*(dim-1));A=eta@first[:dim,:dim];B=eta@second[:dim,:dim]
        E=np.array([np.eye(dim),-A/2,-B/2+3*A@A/8])
        metric=np.array([eta,first[:dim,:dim],second[:dim,:dim]])
        check=mul('ai,ab,bj->ij',E,metric,E)
        np.testing.assert_allclose(check,np.array([eta,np.zeros_like(eta),np.zeros_like(eta)]),atol=1e-10)
        scale=fixed_frame(t,dim)
        for name in ('riemann','weyl'):
            R=out[prefix+'_'+name]*np.einsum('a,b,c,d->abcd',scale,scale,scale,scale)
            for j in range(4):
                R=np.moveaxis(mul('ai,abcd->ibcd',E,np.moveaxis(R,j+1,1)),1,j+1)
            out[prefix+'_'+name+'_tetrad']=R
    return out


def coefficients(t,first,second):
    eta=np.diag([-1.,1.,1.,1.,1.]);base=(eta,np.zeros((5,5,5)),np.zeros((5,5,5,5)))
    out=wall(*[np.stack(x) for x in zip(coord(t,0.,base),coord(t,0.,first),coord(t,0.,second))])
    return canonical_frame(t,first[0],second[0],out)


def zerojet():return tuple(np.zeros((5,)*k,complex) for k in (2,3,4))


def linear(t,P):return {k:v[2] for k,v in coefficients(t,zerojet(),P).items()}


def connection_stress(G,T):
    return np.einsum('aac,cb->b',G,T)-np.einsum('cab,ac->b',G,T)


def quadratic(t,P,Q,Pi=None,Pj=None):
    # Polarization yields the symmetric ordered-pair coefficient, not twice it.
    a=coefficients(t,P,zerojet());b=coefficients(t,Q,zerojet())
    c=coefficients(t,tuple(x+y for x,y in zip(P,Q)),zerojet())
    out={k:(c[k][2]-a[k][2]-b[k][2])/2 for k in a}
    if Pi is not None and Pj is not None:
        out['matter_cross']=(connection_stress(a['intrinsic_connection'][1],Pj)+connection_stress(b['intrinsic_connection'][1],Pi))/2
    return out


def selftest():
    rng=np.random.default_rng(18);sym=lambda a:(a+a.swapaxes(-1,-2))/2
    P=tuple(sym(rng.normal(size=(5,)*k)) for k in (2,3,4));P=(P[0],P[1],(P[2]+P[2].swapaxes(0,1))/2)
    Q=tuple(sym(rng.normal(size=(5,)*k)) for k in (2,3,4));Q=(Q[0],Q[1],(Q[2]+Q[2].swapaxes(0,1))/2)
    t=1.13;d=coefficients(t,P,Q)
    np.testing.assert_allclose(d['ricci_normal'],d['codazzi'],atol=2e-11)
    np.testing.assert_allclose(d['gauss_scalar'],d['normal_einstein'],atol=2e-11)
    np.testing.assert_allclose(d['gauss_tensor_defect'],0,atol=2e-11)
    np.testing.assert_allclose(d['bulk_weyl'][0],0,atol=2e-12)
    np.testing.assert_allclose(d['intrinsic_weyl'][0],0,atol=2e-12)
    np.testing.assert_allclose(d['normal_einstein'][0],6,atol=2e-12)
    # Direct evaluation of the perturbed metric (not the coefficient recurrence).
    eta=np.diag([-1.,1.,1.,1.,1.]);base=(eta,np.zeros((5,5,5)),np.zeros((5,5,5,5)))
    def direct(e):
        jet=tuple(a+e*b+e*e*c for a,b,c in zip(base,P,Q));g=coord(t,0.,jet)
        return {k:v[0] for k,v in wall(*[np.stack([x,np.zeros_like(x),np.zeros_like(x)]) for x in g]).items()}
    h=1e-4;plus,minus,base=direct(h),direct(-h),direct(0.)
    for k in base:np.testing.assert_allclose((plus[k]+minus[k]-2*base[k])/(2*h*h),d[k][2],atol=2e-5,rtol=2e-5,err_msg=k)
    from scipy.linalg import sqrtm
    for prefix,dim in (('bulk',5),('intrinsic',4)):
        eta=np.diag([-1.]+[1.]*(dim-1));scale=fixed_frame(t,dim)
        def transformed(e,raw,name):
            m=eta+e*P[0][:dim,:dim]+e*e*Q[0][:dim,:dim]
            E=np.linalg.inv(sqrtm(eta@m).astype(complex))
            np.testing.assert_allclose(E.T@m@E,eta,atol=2e-12)
            F=np.diag(scale)@E
            return np.einsum('ai,bj,ck,dl,abcd->ijkl',F,F,F,F,raw[prefix+'_'+name])
        for name in ('riemann','weyl'):
            value=(transformed(h,plus,name)+transformed(-h,minus,name)-2*transformed(0.,base,name))/(2*h*h)
            np.testing.assert_allclose(value,d[prefix+'_'+name+'_tetrad'][2],atol=4e-5,rtol=4e-5)
    print('PASS bulk and intrinsic Weyl, full Gauss tensor, normal Einstein/Codazzi, independent perturbed-metric second coefficient')

if __name__=='__main__':selftest()
