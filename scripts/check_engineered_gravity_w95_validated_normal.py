"""W95 directed interval scalar jets + validated Taylor normal frame.
Bounds conditional on IEEE binary64 arithmetic and mpmath.iv interval primitives.
Only frozen original coefficient/outer models; not an actual time-dependent IBVP.
"""
import argparse,json,math,hashlib
from pathlib import Path
import numpy as np
import mpmath as mp
import check_engineered_gravity_w93_f8_normal as w93
iv=mp.iv; iv.dps=50
D=iv.mpf(1)/8; d=.125; NORDER=128
GAMMA=2**-40; TINY=1e-280
I=np.eye(15,dtype=int); Z=np.zeros((15,15),int); ids=w93.owner.IDS

def up(x): return math.nextafter(float(x),math.inf)
def add(a,b): return up(a+b)
def mul(a,b): return up(a*b)
def div(a,b): return up(a/b)
def sumup(xs):
    r=0.
    for x in xs:r=add(r,x)
    return r

def norm(a):
    # Induced infinity norm with |Re|+|Im|; directed row sums.
    x=np.nextafter(np.abs(a.real)+np.abs(a.imag),np.inf)
    r=np.zeros(x.shape[0]);
    for j in range(x.shape[1]):r=np.nextafter(r+x[:,j],np.inf)
    return up(r.max())

def mm(a,b):
    # Explicit binary64 real operations, no reliance on BLAS dot rounding.
    assert a.shape[1]==b.shape[0] and a.shape[1]<=34
    r=np.zeros((a.shape[0],b.shape[1]));q=r.copy()
    for i in range(a.shape[1]):
        ar,ai=a.real[:,i,None],a.imag[:,i,None];br,bi=b.real[i,None,:],b.imag[i,None,:]
        r+=ar*br-ai*bi;q+=ar*bi+ai*br
    assert np.isfinite(r).all() and np.isfinite(q).all()
    return r+1j*q

def center(x):
    # interval endpoint conversion padded outward before midpoint/error
    def part(q):
        lo=math.nextafter(float(q.a),-math.inf);hi=up(float(q.b));m=lo+(hi-lo)/2
        return m,up(max(abs(m-lo),abs(hi-m)))
    r,er=part(x.real);i,ei=part(x.imag);return complex(r,i),add(er,ei)

def bound(x):return up(float(abs(x).b))

def mat_interval(a):
    m=np.zeros(a.shape,complex);r=np.zeros(a.shape)
    for ij in np.ndindex(a.shape):m[ij],r[ij]=center(a[ij])
    return m,norm(r)

def lifts():
    def lift(c):
        cols=[]
        for j in range(15):
            p=w93.owner.unpack(I[:,j]);cols.append(w93.owner.pack(-c.T@p-p@c))
        return np.array(cols).T
    c=np.zeros((5,5),int);c[0,4]=c[4,0]=1;L0=lift(c);L=[];M=[]
    for j in range(1,4):
        c=np.zeros((5,5),int);c[0,j]=c[j,0]=1;L.append(lift(c));c=np.zeros((5,5),int);c[j,4]=1;c[4,j]=-1;M.append(lift(c))
    E=np.diag([-1,1,1,1,1]);C=np.array([w93.owner.pack(2*(p-E*np.trace(E@p))) for p in [w93.owner.unpack(I[:,j]) for j in range(15)]]).T
    return L0,L,M,C

def scalar_jets(t,k,z,order):
    # u=(d-n)/d. a,c exact at outer and entire hyperbolic Taylor jets.
    B=iv.sqrt(1+t*t);a0=t*iv.cosh(D)-B*iv.sinh(D);c0=B*iv.cosh(D)-t*iv.sinh(D)
    # mpmath.iv has exp, not sinh/cosh on all builds; set below.
    a=[];c=[];p=iv.mpf(1)
    for j in range(order+1):
        if j:p=p*D/j
        a.append(p*(a0 if j%2==0 else c0));c.append(p*(c0 if j%2==0 else a0))
    def plus(x,y):return [v+w for v,w in zip(x,y)]
    def sc(x,s):return [v*s for v in x]
    def conv(x,y):return [sum((x[i]*y[j-i] for i in range(j+1)),iv.mpf(0)) for j in range(order+1)]
    def inv(x):
        y=[1/x[0]]
        for j in range(1,order+1):y.append(-sum((x[i]*y[j-i] for i in range(1,j+1)),iv.mpf(0))/x[0])
        return y
    ia=inv(a);ic=inv(c);h=ia;nn=sc(ic,B);k0=sc(conv(a,ic),-1);kn=sc(conv(c,ia),-1)
    h2=conv(h,h);n2=conv(nn,nn);ic3=conv(conv(ic,ic),ic);hk=conv(h,kn)
    L0,L,M,C=lifts();scale=k/t
    terms=[(plus(plus(sc(n2,z*z),sc(conv(h,nn),3*z)),sc(h2,k*k)),I),
           (plus(plus(sc(conv(nn,k0),2*z),sc(ic3,-1)),sc(conv(h,k0),3)),L0),
           (sc(h2,-2*iv.j*k),L[2]),(sc(hk,-2*iv.j*k),M[2]),(conv(k0,k0),L0@L0),
           (sc(h2,-1),sum((x@x for x in L),Z)),(sc(hk,-1),sum((x@y+y@x for x,y in zip(L,M)),Z)),(sc(conv(kn,kn),-1),sum((x@x for x in M),Z))]
    drift=plus(sc(kn,-3),sc(k0,-1));coeff=[];radii=[]
    for j in range(order+1):
        # Exact linear combination; interval scalar conversion followed by conservative IEEE allowance.
        arr=np.zeros((30,30),complex);err=0.;total=0.
        for vals,A in terms:
            v,e=center(-D*vals[j]/scale);na=norm(A);arr[15:,:15]+=v*A;err=add(err,mul(e,na));total=add(total,mul(norm(np.array([[v]])),na))
        if j==0:
            v,e=center(D/scale);arr[15:,:15]+=v*C;err=add(err,mul(e,norm(C)));total=add(total,mul(norm(np.array([[v]])),norm(C)))
            v,e=center(-D*scale);arr[:15,15:]=v*I;err=add(err,e);total=add(total,norm(np.array([[v]])))
        v,e=center(-D*drift[j]);arr[15:,15:]=v*I;err=add(err,e);total=add(total,norm(np.array([[v]])))
        coeff.append(arr);radii.append(add(add(err,mul(GAMMA,total)),TINY))
    # Cauchy majorant at complex |u|=2, using absolute Taylor sums of a,c.
    # |a-a0| <= a0(cosh(2D)-1)+c0 sinh(2D), similarly c.
    da=a0*(iv.cosh(2*D)-1)+c0*iv.sinh(2*D);dc=c0*(iv.cosh(2*D)-1)+a0*iv.sinh(2*D)
    amin=a0-da;cmin=c0-dc;assert float(amin.a)>0 and float(cmin.a)>0
    aa=a0+da;cc=c0+dc;ha=1/amin;na=B/cmin;ka=aa/cmin;knb=cc/amin;za=abs(z.real)+abs(z.imag)
    # complex induced norm majorized by real+imag coefficient sums.
    mb=(za**2*na**2+3*za*ha*na+k*k*ha**2)+(2*za*na*ka+1/cmin**3+3*ha*ka)*norm(L0)+2*k*ha**2*norm(L[2])+2*k*ha*knb*norm(M[2])+ka**2*norm(L0@L0)+ha**2*norm(sum((x@x for x in L),Z))+ha*knb*norm(sum((x@y+y@x for x,y in zip(L,M)),Z))+knb**2*norm(sum((x@x for x in M),Z))+norm(C)
    maj=D*(scale+mb/scale+3*knb+ka)
    return coeff,radii,maj,B,c0

# define hyperbolic functions explicitly from outward exp
iv.cosh=lambda x:(iv.exp(x)+iv.exp(-x))/2
iv.sinh=lambda x:(iv.exp(x)-iv.exp(-x))/2

def transfer(t,k,z,outer,order):
    K,eps,M,B,c0=scalar_jets(t,k,z,order);s=k/t
    Q=np.zeros((30,15),complex);e=0.
    if outer=='incoming':
        v,e=center(-z*B/(c0*s));Q[:15]=I;Q[15:]=v*I
    else:Q[15:]=I
    ys=[Q];es=[e];yn=[norm(Q)];kn=[norm(a) for a in K];total=Q.copy();err=e;sn=yn[0]
    # Roundoff of complex matrix products/sums with <=30 dot terms, <=128 terms.
    # 2^-40 exceeds the standard binary64 gamma_{8*30+2*128+20}.
    gamma=GAMMA
    for j in range(1,order+1):
        v=np.zeros_like(Q);er=0.;size=0.
        for i in range(j):
            r=j-1-i;v+=mm(K[i],ys[r]);size=add(size,mul(kn[i],yn[r]));er=add(er,add(mul(add(kn[i],eps[i]),es[r]),mul(eps[i],yn[r])))
        v/=j;er=div(add(add(er,mul(gamma,size)),TINY),j);ys.append(v);es.append(er);yn.append(norm(v));total+=v;sn=add(sn,yn[-1]);err=add(err,er)
    # Cauchy norm tail at u=1, radius 2; factor 2 for Re+Im norm.
    initial=add(yn[0],es[0]);tail=bound(2*iv.exp(2*M)*iv.mpf(initial)*iv.mpf(2)**(-order))
    err=add(add(add(err,mul(gamma,sn)),tail),TINY)
    return total,err,dict(majorant=bound(M),tail=tail,round_and_interval=add(sumup(es),mul(gamma,sn)),frame_norm=norm(total))


def wall_columns(t,k,z):
    # Direct interval replay of owner.material, boundary and divtrace at n=0.
    s=k/t;b=1/t;B=iv.sqrt(1+b*b);w=b**4/12;K=b*b/(3*B)-w;Kt=-b**3*(2+b*b)/(3*B**3)+4*b*w
    q=k/t;zero=iv.mpc(0);one=iv.mpc(1);eye=np.eye(4,dtype=int);E=np.diag([-1,1,1,1,1]);K0=np.diag([-1/B,-B,-B,-B]);tau=sum(K0[i,i] for i in range(4))
    cols=[]
    for i in range(34):
        y=np.full(30,zero,object);m=np.full(4,zero,object)
        if i<30:y[i]=one
        else:m[i-30]=one
        p=w93.owner.unpack(y[:15]);pn=w93.owner.unpack(y[15:])*s;pt=p*z;h=p[:4,:4];l=h[0,0];mm=h[1:,0];J=h[1:,1:];tr=sum(J[j,j] for j in range(3));u=m[0];v=m[1:];ut=z*u;vt=v*z;vel=vt-v*b
        D0=iv.j*q*v[2]-tr/2;L=ut+l/2;dr=w*D0+K*L-3*b*K*u;dp=w*D0/3+K*L+(Kt+3*b*K)*u
        T=np.diag([-dr,dp,dp,dp]).astype(object);grad=np.array([zero,zero,iv.j*q*u],object);T[0,1:]=(mm-vel)*w-grad*K;T[1:,0]=vel*w+(mm+grad)*K
        C4=-z*(l+tr)/2+iv.j*q*mm[2];utt=-(3*b+Kt/K)*ut-(q*q+3*b*b)*u+C4-(3*b+Kt/(2*K))*l
        vtt=mm*z+vt*b-v*b*b;vtt[2]+=iv.j*q*(iv.j*q*v[2]/3-tr/6-l/2)
        K1=-3*T+eye*sum(T[j,j] for j in range(4));dn=np.full((5,5),zero,object);dn[:4,:4]=2*E[:4,:4]@K1+h@K0-K0@h+(E[:4,:4]@K0)*p[4,4];dn=(dn+dn.T)/2
        dn[4,4]=sum((E[:4,:4]@dn[:4,:4])[j,j] for j in range(4))-2*tau*p[4,4]+2*sum((K0@E[:4,:4]@h)[j,j] for j in range(4))
        # orthonormal connections at the wall
        cc=np.full((5,5,5),zero,object);cc[0,4,0]=cc[0,0,4]=-1/B
        for j in range(1,4):cc[j,0,j]=cc[j,j,0]=b;cc[j,4,j]=B;cc[j,j,4]=-B
        deriv=[pt,np.full((5,5),zero,object),np.full((5,5),zero,object),p*(iv.j*q),pn]
        cov=[deriv[j]-cc[j].T@p-p@cc[j] for j in range(5)]
        G=[sum(E[a,a]*cov[a][a,j] for a in range(5))-sum(E[a,a]*deriv[j][a,a] for a in range(5))/2 for j in range(5)]
        cols.append(np.r_[w93.owner.pack(p)[w93.MIX],w93.owner.pack(pn-dn)[w93.NEU]/s,(m*z*z-np.r_[utt,vtt])/(s*s),np.array(G,object)/s])
    return mat_interval(np.array(cols,object).T)


def left_inverse(A,e):
    T=np.linalg.pinv(A);tn=norm(T);an=norm(A);defect=norm(np.eye(A.shape[1])-mm(T,A));delta=add(add(add(defect,mul(GAMMA,add(1,mul(tn,an)))),mul(tn,e)),TINY)
    return dict(delta=delta,approx_inverse_norm=tn,inverse_bound=div(tn,math.nextafter(1-delta,-math.inf)) if delta<1 else None,certified=delta<1)

def main():
    p=argparse.ArgumentParser();p.add_argument('--receipt',type=Path,required=True);p.add_argument('--allow-extracted',action='store_true');p.add_argument('--radius',default='0.000001');a=p.parse_args();pins=w93.pins(a.allow_extracted)
    rows=[];t=iv.mpf(1);k=iv.mpf(32);z0=iv.mpc('0.4884245637','18.29849587');r=iv.mpf(a.radius);rr=iv.mpf([-1,1])*r;z=z0+iv.mpc(rr,rr)
    # Compare coefficient and wall midpoint against actual pinned owners.
    coeff=w93.owner.coefficients();c=w93.Collar(1.,32.,24,coeff);zc=complex(.4884245637,18.29849587)
    ks,_,_,_,_=scalar_jets(t,k,z0,0);x=.125;aa,cc,N,Nn,Nt=w93.owner.geo(1.,x);Bt,_,_,B3,V=coeff(1.,x);assert norm(ks[0]+d*c.normal(zc,(aa,cc,N,Nn,Nt,Bt,B3,V)))<1e-12
    W,we=wall_columns(t,k,z);W0,_=wall_columns(t,k,z0)
    # Compare every raw metric and material wall column, not only p columns.
    allcols=[]
    for j in range(34):
        y=np.zeros(30,complex);m=np.zeros(4,complex)
        if j<30:y[j]=1
        else:m[j-30]=1
        p0=w93.owner.unpack(y[:15]);pn=w93.owner.unpack(32*y[15:]);g,acc,_,_=w93.owner.boundary(1.,32.,p0,zc*p0,m,zc*m,np.zeros((4,4)),np.zeros(4))
        G=w93.owner.divtrace(1.,32.,0,p0,zc*p0,pn)/32
        allcols.append(np.r_[w93.owner.pack(p0)[w93.MIX],w93.owner.pack(pn-g)[w93.NEU]/32,(zc*zc*m-acc)/1024,G])
    assert norm(W0-np.array(allcols).T)<1e-12
    for outer in ('incoming','dirichlet'):
        Y,ye,info=transfer(t,k,z,outer,NORDER);embed=np.zeros((34,19),complex);embed[:30,:15]=Y;embed[30:,15:]=np.eye(4);A=mm(W,embed)
        ae=add(add(add(mul(add(norm(W),we),ye),mul(we,norm(embed))),mul(GAMMA,mul(norm(W),norm(embed)))),TINY)
        result=dict(outer=outer,frame_error=ye,wall_error=we,operator_error=ae,transfer=info,frame_inverse=left_inverse(Y,ye),joint_inverse=left_inverse(A,ae));rows.append(result);print(result,flush=True)
    a.receipt.write_text(json.dumps(dict(pins=pins,order=NORDER,center=['0.4884245637','18.29849587'],box_radius=a.radius,t='1',k='32',rows=rows,scope='original frozen normal and harmonic rows only; no time evolution or physical admission'),indent=2)+'\n')
    assert all(x['joint_inverse']['certified'] and x['frame_inverse']['certified'] for x in rows)
if __name__=='__main__':main()
