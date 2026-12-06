#!/usr/bin/env python3
"""Conditional W69/W74 pointwise magnetic profile and W73 signed receiver bounds."""
from fractions import Fraction as Q
from pathlib import Path
import argparse,hashlib,json
import sympy as s
import check_engineered_gravity_w63_fastflow as b
import check_engineered_gravity_w65_variation as f
I=b.I
HASH={3:'7d7133addd9d98a199172db81d60486cb2abbc266f1bf50e51bdef50707c9dc5',4:'e84bf6a7fe5231e9dda33863eb8696e53e7142420e20e59963395c2eefd0cb44'}
def lo(x):return x.bounds()[0]
def hi(x):return x.bounds()[1]
def ab(x):return max(abs(lo(x)),abs(hi(x)))
def root(x):return hi(b.sqrt(I(x)))
def sq(x):return I(0 if x.lo<=0<=x.hi else min(lo(x)**2,hi(x)**2),max(lo(x)**2,hi(x)**2))
def nonneg(x):return b.pos(x)
def cum(rows):
    n=len(rows);pre=[I(0)];suf=[I(0)]*(n+1)
    for i,h in enumerate(rows):
        l,r=Q(i,n),Q(i+1,n);pre.append(pre[-1]+h*(r**5-l**5)/5)
    for i in reversed(range(n)):
        l,r=Q(i,n),Q(i+1,n);suf[i]=suf[i+1]+rows[i]*(r*r-l*l)/2
    return pre,suf

def green(pre,suf,rows,i):
    n=len(rows);l,r=Q(i,n),Q(i+1,n);R=I(l,r)
    # U=integral_0^r s^4 h(s) ds/r^3; first cell no singular division.
    U=I(lo(pre[i]),hi(pre[i+1]))/R**3 if i else I(0,hi(rows[i])*r*r/5)
    V=I(lo(suf[i+1]),hi(suf[i]));return (U+V)/3,U

def green_variable(pre,rows,Ps,exterior):
    # Integral of pre(s)/(P(s)s^4) from each grid endpoint to infinity.
    n=len(rows); out=[I(0)]*n+[exterior]
    for i in reversed(range(n)):
        l,r=Q(i,n),Q(i+1,n)
        j=(l**-3-r**-3)/3 if i else Q(0)
        v=pre[i]*j+rows[i]*((r*r-l*l)/2-l**5*j)/5
        out[i]=out[i+1]+v/Ps[i]
    return out

def curvature(q,nu,C,w,ec,rho,S):
    E=b.ex(b.alpha*q);bb=1+(E-1)/b.f;delta=bb-1;bp=b.alpha*E/b.f
    P=b.poly(b.k[2:],delta)*delta**2+b.K9*delta**9
    Pp=b.poly([j*b.k[j] for j in range(2,9)],delta)*delta+9*b.K9*delta**8
    Ppp=b.poly([j*(j-1)*b.k[j] for j in range(2,9)],delta)+72*b.K9*delta**7
    J=P/bb**4;Jp=Pp/bb**4-4*P/bb**5;Jpp=Ppp/bb**4-8*Pp/bb**5+20*P/bb**6
    Vqq=b.fac0*b.ex(-2*b.alpha*q)*(Jpp*bp**2-3*b.alpha*Jp*bp+4*b.alpha**2*J)
    m,mq=b.mass(q,w);N=b.ex(nu);we=(w/bb**2)/(1-w+w/bb**2);j=bp/bb;log1=-b.alpha/2-we*j;log2=2*we*(1-we)*j*j+we*(j*j-b.alpha*j)
    t=nonneg((ec/(N*m))**2-1);pp=m*b.sqrt(t);vol=4*b.pi*pp**3/3
    # int f*m²/e = S/(m'/m); remaining positive term <= t/(1+t) times this integral.
    T=nonneg(S/log1);direct=(sq(log1)+log2)*T+sq(log1)*I(0,hi(T*t/(1+t)))
    # integral e_q² lies between mq²*vol/(1+t) and mq²*vol.
    relax=C*N*sq(mq)*vol
    Sq=direct-I(lo(relax/(1+t)),hi(relax))
    return Vqq+Sq

def signed_product_integral(C,l,r,x,y,dx,dy,power):
    # Partition at every zero of either linear factor before coefficient enclosure.
    knots=[l,r]
    for z,dz in ((x,dx),(y,dy)):
        if dz:
            t=l-z/dz
            if l<t<r:knots.append(t)
    out=I(0);a=x-dx*l;v=y-dy*l
    for u,t in zip(sorted(set(knots)),sorted(set(knots))[1:]):
        J=[(t**(power+k+1)-u**(power+k+1))/(power+k+1) for k in range(3)]
        out+=C*(a*v*J[0]+(a*dy+v*dx)*J[1]+dx*dy*J[2])
    return out

def coupled_goal(blocks,edge,ext,fn):
    # Floating finite-element proposal; acceptance below is exact rational residual.
    import numpy as np
    from scipy.sparse import coo_matrix
    from scipy.sparse.linalg import spsolve
    n=len(blocks); grid=[Q(i,n) for i in range(n+1)]+[1+Q(i,50) for i in range(1,951)]
    U,S,V0,V1=ext
    cells=list(blocks)
    for l,r in zip(grid[n:],grid[n+1:]):
        R=I(l,r);A=W=I('.999','1.001');aa=I(0,2*V0+4*Q('.000102')**2/l**2)
        cc=I('-.002','.002');dd=I('.0357',Q('.0403')+2*Q('.0013')**2/l**4)
        cells.append((A,W,aa,cc,dd,I(-U/l**6,U/l**6),I(-S/l**5,S/l**5)))
    # use fixed canonical metric diag(2,1) in (u,Q) coordinates.
    D=np.diag([2.,1.]);mid=lambda x:float((lo(x)+hi(x))/2)
    rr=[];cc=[];vv=[];M=len(grid)
    for i,(A,W,a,c,d,*_) in enumerate(cells):
        l,r=map(float,grid[i:i+2]);h=r-l;rm=(r+l)/2
        C=mid(W)*np.array([[2*(6+mid(a)),mid(c)],[mid(c),6+rm*rm*mid(d)]])
        K=mid(A)*(r**3-l**3)/3/h**2*D
        for j in range(2):
            for k in range(2):
                mat=(K if j==k else -K)+h*(2 if j==k else 1)*C/6
                for x in range(2):
                    for y in range(2):rr.append(2*(i+j)+x);cc.append(2*(i+k)+y);vv.append(mat[x,y])
    L=coo_matrix((vv,(rr,cc)),shape=(2*M,2*M)).tocsr();rhs=np.zeros(2*M)
    lam,amp=edge;lam0=Q(round(mid(lam)*10**8),10**8);rhs[2*n:2*n+2]=[1,float(lam0)]
    w=np.zeros(2*M);w[2:-2]=spsolve(L[2:-2,2:-2],rhs[2:-2]);w=w.reshape(M,2)
    # Freeze exact rationals. Flux proposal from cell slopes, with prescribed jump.
    wq=[[Q(round(float(x)*10**14),10**14) for x in v] for v in w]
    slopes=[[(wq[i+1][j]-wq[i][j])/(grid[i+1]-grid[i]) for j in range(2)] for i in range(M-1)]
    # Reconstruct flux by integrating the midpoint potential, imposing exact trace jump.
    goal=[Q(1),lam0];flux=[[Q(0),Q(0)]];left=None
    for i,(A,W,a,c,d,*_) in enumerate(cells):
        l,r=grid[i:i+2];h=r-l;rm=(r+l)/2
        wm=[(wq[i][j]+wq[i+1][j])/2 for j in range(2)]
        mv=np.array([[2*(6+mid(a)),mid(c)],[mid(c),6+float(rm*rm)*mid(d)]])@np.array([float(x) for x in wm])*mid(W)
        v=[x+Q(round(float(h)*float(y)*10**14),10**14) for x,y in zip(flux[-1],mv)]
        if i==n-1:left=v[:];v=[x-y for x,y in zip(v,goal)]
        flux.append(v)
    endflux=flux[-1][:]
    for i,r in enumerate(grid):
        if r>10:flux[i]=[x-y*(r-10)/(grid[-1]-10) for x,y in zip(flux[i],endflux)]
    assert flux[-1]==[0,0]
    res2=Q(0);sg=I(0)
    for i,(A,W,a,c,d,su,sv) in enumerate(cells):
        l,r=grid[i:i+2];h=r-l;R=I(l,r);wl,wr=wq[i:i+2];wI=[I(min(x,y),max(x,y)) for x,y in zip(wl,wr)]
        gl=flux[i][:];gr=flux[i+1][:]
        if i==n-1:gr=left[:]
        pot=[W*(2*(6+a)*wI[0]+c*wI[1]),W*(c*wI[0]+(6+R*R*d)*wI[1])]
        for j,metric in enumerate((2,1)):
            # linear G/r monotone; at zero G(0)=0, take exact limiting ratio.
            ends=[gl[j]/l if l else gr[j]/r,gr[j]/r];Gover=I(min(ends),max(ends));der=(gr[j]-gl[j])/h
            res2+=h*(ab(metric*R*A*slopes[i][j]-Gover)**2/Q('.999')+ab(pot[j]-der)**2/(6*Q('.999')))/metric
        # signed integral of each linear trial component with r² exactly.
        sg-=signed_product_integral(2*W*su,l,r,wl[0],Q(1),slopes[i][0],Q(0),2)
        sg-=signed_product_integral(W*sv,l,r,wl[1],Q(1),slopes[i][1],Q(0),2)
    # Outside trial support G=w=0, zero residual. Exact trace mismatch lambda.
    delta=ab(lam-lam0)/b.sqrt(I(5*Q('.999'))).bounds()[0]
    residual=root(res2)+delta;err=fn/Q(73,300)*residual
    j=amp*(sg+I(-err,err));print('coupled goal lambda',lam,'factor',amp,'signed',sg,'residual',float(residual),'remainder',float(err),'Jordan',j,flush=True)
    # Primal proposal in scaled coordinates, for a product-of-residuals goal error.
    scale=10**12;rhs=np.zeros(2*M)
    for i,(A,W,a,c,d,su,sv) in enumerate(cells):
        l,r=map(float,grid[i:i+2]);h=r-l;rm=(r+l)/2
        v=-scale*rm*rm*mid(W)*np.array([2*mid(su),mid(sv)])*h/2
        rhs[2*i:2*i+2]+=v;rhs[2*i+2:2*i+4]+=v
    z=np.zeros(2*M);z[2:-2]=spsolve(L[2:-2,2:-2],rhs[2:-2]);z=z.reshape(M,2)
    zq=[[Q(round(float(x)*10**12),10**12) for x in v] for v in z]
    zs=[[(zq[i+1][j]-zq[i][j])/(grid[i+1]-grid[i]) for j in range(2)] for i in range(M-1)]
    pf=[[Q(0),Q(0)]]
    for i,(A,W,a,c,d,su,sv) in enumerate(cells):
        l,r=grid[i:i+2];h=r-l;rm=(r+l)/2
        zm=[float((zq[i][j]+zq[i+1][j])/2) for j in range(2)]
        mv=mid(W)*(np.array([[2*(6+mid(a)),mid(c)],[mid(c),6+float(rm*rm)*mid(d)]])@np.array(zm)+scale*float(rm*rm)*np.array([2*mid(su),mid(sv)]))
        pf.append([x+Q(round(float(h)*float(y)*10**12),10**12) for x,y in zip(pf[-1],mv)])
    end=pf[-1][:]
    for i,r in enumerate(grid):
        if r>10:pf[i]=[x-y*(r-10)/(grid[-1]-10) for x,y in zip(pf[i],end)]
    assert pf[-1]==[0,0]
    pr2=Q(0);pair=I(0)
    for i,(A,W,a,c,d,su,sv) in enumerate(cells):
        l,r=grid[i:i+2];h=r-l;R=I(l,r);zl,zr=zq[i:i+2];ZI=[I(min(x,y),max(x,y)) for x,y in zip(zl,zr)]
        gl,gr=pf[i:i+2];pot=[W*(2*(6+a)*ZI[0]+c*ZI[1]+2*scale*R*R*su),W*(c*ZI[0]+(6+R*R*d)*ZI[1]+scale*R*R*sv)]
        for k,metric in enumerate((2,1)):
            ends=[gl[k]/l if l else gr[k]/r,gr[k]/r];Gover=I(min(ends),max(ends));der=(gr[k]-gl[k])/h
            pr2+=h*(ab(metric*R*A*zs[i][k]-Gover)**2/Q('.999')+ab(pot[k]-der)**2/(6*Q('.999')))/metric
        # Signed B(z0,w0) with exact polynomial moments; interval coefficient uncertainty retained.
        wl=wq[i];sr=(r**3-l**3)/3
        pair+=A*sr*(2*zs[i][0]*slopes[i][0]+zs[i][1]*slopes[i][1])
        pp=lambda C,x,y,k:signed_product_integral(W*C,l,r,zl[x],wl[y],zs[i][x],slopes[i][y],k)
        pair+=pp(2*(6+a),0,0,0)+pp(c,0,1,0)+pp(c,1,0,0)+pp(I(6),1,1,0)+pp(d,1,1,2)
    # Primal trial and flux vanish after r=L, but actual source does not.
    Rmax=grid[-1];pr2+=scale**2*Q('1.001')*(2*U**2/(7*Rmax**7)+S**2/(5*Rmax**5))/6
    pr=root(pr2)/scale;goal0=(zq[n][0]+lam*zq[n][1])/scale
    corrected=goal0+sg-pair/scale;product=pr*residual/Q(73,300);jc=amp*(corrected+I(-product,product))
    # Intersection of independently valid bounds; never claim a sign from a proposal.
    final=I(max(lo(j),lo(jc)),min(hi(j),hi(jc)))
    print('primal goal',goal0,'primal residual',float(pr),'signed correction',sg-pair/scale,'product remainder',float(product),'Jordan',final,flush=True)
    return {k:str(v) for k,v in dict(coupled_signed_lo=lo(sg),coupled_signed_hi=hi(sg),coupled_residual=residual,coupled_jordan_lo=lo(j),coupled_jordan_hi=hi(j),primal_residual=pr,product_remainder=product,primal_goal_lo=lo(goal0),primal_goal_hi=hi(goal0),corrected_jordan_lo=lo(final),corrected_jordan_hi=hi(final)).items()}

def identities():
    r=s.symbols('r',positive=True);P,K,h=s.symbols('P K h',cls=s.Function);v=s.Function('v')(r)
    a=r*r*v;lhs=-s.diff(P(r)*s.diff(a,r),r)+2*K(r)*a/r**2
    rhs=(-s.diff(r**4*P(r)*s.diff(v,r),r)+2*r*r*(K(r)-P(r)-r*s.diff(P(r),r))*v)/r**2
    assert s.expand(lhs-rhs)==0
    # Exterior and interior coefficient bounds used below.
    assert Q('1.001')*Q('1.034')**3<Q('1.11')
    assert Q('1.001')*Q('1.009')**3<Q('1.03')
    assert 2*Q('1.03')*(Q('.0403')*Q('.0014')**2/2*10+25*Q('.0013'))<Q('.068') # r^2 V times r <= bound using exponential tail
    assert Q('.999')>0
    # Negative control: sign-changing factor cannot be integrated before uncertain weight.
    assert signed_product_integral(I(1,2),Q(0),Q(1),Q(-1),Q(1),Q(2),Q(0),0).bounds()==(Q(-1,4),Q(1,4))
    assert signed_product_integral(I(1,2),Q(0),Q(1),Q(1),Q(1),Q(-2),Q(-2),0).bounds()[0]<=Q(1,3)

def run(rootdir,mode):
    raw=(rootdir/f'mode{mode}'/'tubes.json').read_bytes();assert hashlib.sha256(raw).hexdigest()==HASH[mode]
    data=json.loads(raw);n=data['steps'];assert data['mode']==mode and n==2400 and len(data['rows'])==n
    rows=[]
    for i,row in enumerate(data['rows']):
        r=I(Q(i,n),Q(i+1,n));q,nu,u,z=[I.raw(*a)*v for a,v in zip(row,f.scales)];C,w,ec=[I.raw(*a) for a in row[4:]]
        F=1-2*r*r*u;N=b.ex(nu);A=N*b.sqrt(F);W=N/b.sqrt(F);exp=b.ex(b.alpha*q);bb=1+(exp-1)/b.f;Z=bb**3;Zq=3*b.alpha*exp/(b.f*bb)
        rho,p,S=b.matter(q,nu,C,w,ec);rho,p=nonneg(rho),nonneg(p);V,Vq=b.potential(q);V,Vq=nonneg(V),nonneg(Vq)
        qr_r=z/A;nr_r=u/F+(p-V)/(2*F)+r*r*sq(qr_r)/4
        P=A*Z;K=W*Z;h=W*p
        kap=nonneg(2*K*((rho-p)/2+V-F*Zq*qr_r));g2=2*w/b.f
        assert lo(P)>Q('.999') and hi(P)<Q('1.11') and hi(W)<=Q('1.001') and hi(Zq)<25 and hi(g2)<20
        rows.append((r,F,N,A,W,Z,Zq,rho,p,S,V,Vq,qr_r,nr_r,P,h,kap,g2))
    hs=[r[15] for r in rows];pre,suf=cum(hs)
    bext=hi(pre[-1])/(3*Q('.999'))
    # Positive transformed potential: v=a/r^2 <= pressure-only Green(Pmin).
    Ps=[r[14] for r in rows]
    B=green_variable(pre,hs,Ps,pre[-1]/(3*I('.999','1.03')))
    up=[hi(B[i]) for i in range(n)]
    gs=[I(0,hi(row[16])*u) for row,u in zip(rows,up)];pg,sg=cum(gs)
    # Exterior kappa <= .068/r^3 and v<=bext/r^3; Green correction inside <= integral_1^inf r*kappa*v/3.
    tail=Q('.068')*bext/12
    Gvar=green_variable(pg,gs,Ps,I(0,(hi(pg[-1])/3+tail)/Q('.999')))
    fun2=Q(0);signed=I(0);adj2=Q(0);maxv=Q(0);maxar=Q(0); blocks=[]
    for i,row in enumerate(rows):
        r,F,N,A,W,Z,Zq,rho,p,S,V,Vq,qr_r,nr_r,P,h,kap,g2=row
        H,U=green(pre,suf,hs,i);G,T=green(pg,sg,gs,i)
        v=I(max(Q(0),lo(B[i+1])-hi(Gvar[i])),up[i]); ar=2*v-(U-T)/P # a'/r
        maxv=max(maxv,hi(v));maxar=max(maxar,ab(ar))
        J=2*g2*Z*F*r*r*sq(ar)/3;UB=g2*Z*(4*sq(v)/3-F*sq(ar)/3);Hsrc=2*g2*r*r*v/3
        # D*nu' and D*q': remove singular 1/r analytically.
        D_r=-J*(r*r*(Zq*qr_r/2+2*nr_r)+1)-2*g2*r**4*p*ar/3
        su=-(rho+3*p)*Hsrc/2+UB+J*(rho+3*p-2*V)/2+F*D_r*nr_r
        sv=-S*Hsrc+Zq*UB+J*(Vq+S)+F*D_r*qr_r
        l,rr=Q(i,n),Q(i+1,n);weight=(rr**5-l**5)/5
        fun2+=weight*hi(W)*(2*ab(su)**2+ab(sv)**2)/6
        # flat u-only adjoint w_z=(r^2/(5sqrt(2)),0), target u(1).
        signed-=W*su*weight/5
        # residual for this adjoint, bound A-1, W-1 and r²a, r²c via original moment identities.
        m,mq=b.mass(I.raw(*data['rows'][i][0])*f.scales[0],I.raw(*data['rows'][i][5]));C=I.raw(*data['rows'][i][4]);ec=I.raw(*data['rows'][i][6]);t=nonneg((ec/(N*m))**2-1);pp=m*b.sqrt(t);vol=4*b.pi*pp**3/3
        an=-C*N*4*b.pi*(m*m*pp**3/3+2*pp**5/5)/2-(rho+3*p-2*V)+4*F*r*r*sq(nr_r)
        cn=-C*N*m*mq*vol-2*S-2*Vq+4*F*r*r*nr_r*qr_r
        # Note derivative norm uses lower A, W. w'=2r/(5sqrt2), w=r²/(5sqrt2).
        q,nu=[I.raw(*data['rows'][i][k])*f.scales[k] for k in (0,1)]
        dn=curvature(q,nu,C,I.raw(*data['rows'][i][5]),ec,rho,S)+2*F*r*r*sq(qr_r)
        blocks.append((A,W,r*r*an,r*r*cn,dn,su,sv))
        c1=ab(A-1);c2=ab(6*(W-1)+W*r*r*an);c3=ab(W*r*r*cn)
        adj2+=weight*(2*c1*c1/25/Q('.999')+(c2*c2+c3*c3/2)/50/6/Q('.999'))
    # Vacuum: a<=bext/r, |a'|<=dext/r² from original flux and K<=1.03.
    dext=Q('1.03')*bext/Q('.999')
    # |UB|<= U/r^6, J<= J0/r^4, |rD|<= D0/r^4, |V|<=V0/r², |V'|<=V1/r, |q'|<=.0013/r².
    zmax=Q('1.009')**3;U=20*zmax*(4*bext*bext+dext*dext)/3;J=40*zmax*dext*dext/3
    D=J*(1+25*Q('.0013')/2+2*Q('.000102'))
    V0=Q('.0403')*Q('.0014')**2/2;V1=Q('.0403')*Q('.0014')
    su=U+J*V0+D*Q('.000102');sv=25*U+J*V1+D*Q('.0013') # Q forcing J*V' decays r^-5, not r^-6
    fun2+=Q('1.001')*(2*su**2/7+sv**2/5)/6
    # Flat u-only goal exterior w=r^-3/(5sqrt2). UB sign not assumed, absolute tail bound.
    signed+=I(-1,1)*Q('1.001')*su/30
    # exterior r²a <= 2 V0+4 nu'^2 r², |r²c|<=.002; |A-1|,|W-1|<=.001.
    c1=Q('.001');c2=6*Q('.001')+Q('1.001')*(2*V0+4*Q('.000102')**2);c3=Q('1.001')*Q('.002')
    adj2+=(9*c1*c1/50/Q('.999')+(c2*c2+c3*c3/2)/50/6/Q('.999'))/5
    fn=root(fun2);zn=fn/Q(73,300);adj=root(adj2);err=zn*adj
    ul,uh=lo(signed)-err,hi(signed)+err
    # W72 receiver U_s=A_u(u + nu'/|q'| Q), A_u positive <=1. Q trace bound.
    qerr=Q('.065')*zn/b.sqrt(I(5*Q('.999'))).bounds()[0]
    # Conservative U_s: multiplier in [0,1].
    jl=min(Q(0),ul-qerr);jh=max(Q(0),uh+qerr)
    print('mode',mode,'bext',float(bext),'v',float(maxv),'ar',float(maxar),'forcing norm',float(fn),'response norm',float(zn),'flat signed',float(lo(signed)),float(hi(signed)),'adjoint residual',float(adj),'u enclosure',float(ul),float(uh),'Jordan enclosure',float(jl),float(jh),flush=True)
    # Actual W69 last cell contains r=1. Use exact matched edge q and p=0.
    row=data['rows'][-1];mass=I.raw(*row[2])*f.scales[2];F=1-2*mass
    qabs=I('.001198856221592','.001198873478480');V,_=b.potential(I('.001'));nuprime=(mass+F*sq(qabs)/4-V/2)/F
    lam=nuprime/qabs;m,mq=b.mass(I('.001'),I.raw(*row[5]));beta=mq/m;gamma=b.sqrt(I(Q(1,6)));amp=-(beta+gamma)/(lam-beta)
    assert lo(amp)>0 and hi(amp)<1
    dual=coupled_goal(blocks,(lam,amp),(su,sv,V0,V1),fn)
    return {**dual,**{k:str(v) for k,v in dict(mode=mode,cells=n,bext=bext,v_max=maxv,ar_max=maxar,forcing_norm=fn,response_norm=zn,signed_lo=lo(signed),signed_hi=hi(signed),adjoint_residual=adj,u_lo=ul,u_hi=uh,jordan_lo=jl,jordan_hi=jh).items()}}
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('root',type=Path);p.add_argument('--receipt',type=Path);a=p.parse_args();identities();out=[run(a.root,n) for n in (3,4)];
    if a.receipt:a.receipt.write_text(json.dumps(out,indent=2)+'\n')
