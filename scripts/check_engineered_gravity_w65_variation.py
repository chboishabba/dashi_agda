#!/usr/bin/env python3
"""Interval variational transport for the W63 regular integral equations."""
import check_engineered_gravity_w63_fastflow as b
from check_engineered_gravity_w63_fastflow import I,Q,S
import sys

# First derivatives of exact functions, not derivatives of interval approximants.
class D:
    def __init__(self,x,d=None):self.x=b.cast(x); self.d=[I(0)]*6 if d is None else d
    def __add__(self,o):
        o=dual(o); return D(self.x+o.x,[x+y for x,y in zip(self.d,o.d)])
    __radd__=__add__
    def __neg__(self):return D(-self.x,[-x for x in self.d])
    def __sub__(self,o):return self+-dual(o)
    def __rsub__(self,o):return dual(o)+-self
    def __mul__(self,o):
        o=dual(o); return D(self.x*o.x,[x*o.x+self.x*y for x,y in zip(self.d,o.d)])
    __rmul__=__mul__
    def __truediv__(self,o):
        o=dual(o); v=self.x/o.x; return D(v,[(x-v*y)/o.x for x,y in zip(self.d,o.d)])
    def __rtruediv__(self,o):return dual(o)/self
    def __pow__(self,k):
        if k==0:return D(1)
        return lift(self,self.x**k,k*self.x**(k-1))
def dual(x):return x if isinstance(x,D) else D(x)
def lift(x,v,d):return D(v,[d*y for y in x.d])
def variable(x,j):return D(x,[I(int(i==j)) for i in range(6)])
def exp(x):
    v=b.ex(x.x); return lift(x,v,v)
def sqrt(x):
    v=b.sqrt(x.x); return lift(x,v,1/(2*v))
def pp(x,k):
    t=b.pos(x.x); v=t**k*b.sqrt(t); return lift(x,v,Q(2*k+1,2)*t**(k-1)*b.sqrt(t))
def moment_factor(x,j,i):
    c=b.coef[i]; T=b.T
    e=T**15*(Q(16*19)/(1-T)+35*T/(1-T)**2+T*(1+T)/(1-T)**3)/(j+1)
    return lift(x,b.poly(c,x.x)+I(-b.err[i],b.err[i]),b.poly([k*c[k] for k in range(1,len(c))],x.x)+I(-e,e))
def potential(q):
    V,Vq=b.potential(q.x); d=(b.ex(b.alpha*q.x)-1)/b.f; B=1+d; bp=b.alpha*b.ex(b.alpha*q.x)/b.f
    P=b.poly(b.k[2:],d)*d**2+b.K9*d**9
    P1=b.poly([j*b.k[j] for j in range(2,9)],d)*d+9*b.K9*d**8
    P2=b.poly([j*(j-1)*b.k[j] for j in range(2,9)],d)+72*b.K9*d**7
    J=P/B**4; Jp=P1/B**4-4*J/B; Jpp=P2/B**4-8*P1/B**5+20*P/B**6
    Vqq=b.fac0*b.ex(-2*b.alpha*q.x)*(Jpp*bp**2-3*b.alpha*Jp*bp+4*b.alpha*b.alpha*J)
    return lift(q,V,Vq),lift(q,Vq,Vqq)
def source(r,X,C,w,ec):
    # scaled states, scaled C=Cref*p3. C is in physical normalization here.
    q,nu,u,z=[variable(x,i)*s for i,(x,s) in enumerate(zip(X,scales))]
    r=variable(r,5); C=variable(C,4)
    F=1-2*r*r*u; N=exp(nu); A=N*sqrt(F); W=N/sqrt(F); v=z/A
    m,mq=b.mass(q.x,w); E=b.ex(b.alpha*q.x); B=1+(E-1)/b.f; j=b.alpha*E/(b.f*B); k=w/B**2; frac=k/(1-w+k)
    ls=-b.alpha/2-frac*j; lt=2*frac*(1-frac)*j*j-frac*(b.alpha*j-j*j); mqq=m*(ls*ls+lt)
    m,mq=lift(q,m,mq),lift(q,mq,mqq)
    t=(dual(ec)/(N*m))**2-1; assert t.x.hi<=Q('.1')*S
    # Moment factors use the positive cutoff. Composite moments are C1 at zero.
    tp=D(b.pos(t.x),t.d if t.x.lo>=0 else [I(0) if t.x.hi<=0 else b.hull(I(0),v) for v in t.d])
    P=C*N*m**5*pp(t,2)*dual(4*b.pi)
    rho=P*moment_factor(tp,2,0); pr=P*tp*moment_factor(tp,4,1)/3; Sq=P*mq/m*moment_factor(tp,2,2)
    V,Vq=potential(q)
    g=[v,u/F+(pr-V)/(2*F)+r*r*v*v/4,(rho+F*r*r*v*v/2+V)/6,W*(Sq+Vq)/3]
    return [v/s for v,s in zip(g,scales)]
scales=[Q('.001'),Q('.0001'),Q('.0001'),Q('.001')]

def combine(X,G,dt,lam):return [X[0]+dt*G[0],X[1]+dt*G[1],lam*X[2]+(1-lam)*G[2],lam*X[3]+(1-lam)*G[3]]
def tube(X,endpoint):
    Y=[b.inflate(x) for x in X]
    for _ in range(40):
        E=endpoint(Y); H=[b.hull(x,e) for x,e in zip(X,E)]
        if all(b.contains(y,t) for y,t in zip(Y,H)):return Y,E
        Y=[y if b.contains(y,t) else b.inflate(b.hull(y,t)) for y,t in zip(Y,H)]
    raise ValueError('tube inclusion failed')
def matvec(G,v,Cref,j):return [sum(g.d[i]*v[i] for i in range(4))+g.d[4]*Cref*int(j==2) for g in G]
def intersect(a,c):return I.raw(max(a.lo,c.lo),min(a.hi,c.hi))
def run(n,steps=400,h=Q('.001'),sens=True,observe=None,require_match=True,resume=None,checkpoint=None):
    # p=(q0/.001,nu0/.0001,C/Cref), centered on W61 estimates.
    p=[Q('3.8497239452603713'),Q('-1.7729745200398075'),Q(1)] if n==3 else [Q('3.8497615020981932'),Q('-1.7669443206591193'),Q(1)]
    Cref=Q('24.82456765') if n==3 else Q('24.53569581')
    P=[I(x-h,x+h) for x in p]; C=Cref*P[2]; w=n*n/(n*n+(b.z/(2*b.pi))**2); ec=b.mass(I(b.qe),w)[0]
    X=[P[0],P[1],I(0),I(0)]; g=source(I(0),X,C,w,ec); X[2:]=[g[2].x,g[3].x]
    V=[[I(int(i==j)) for i in range(4)] for j in range(3)]
    if sens:
        for j in range(3):
            V[j][2:]=matvec(g,V[j],Cref,j)[2:]
    minF=Q(1); minA=Q(1); maxT=Q(0); maxV=Q(-1); minNu=Q(1); H=I(0); a2=I(0); be=I(0)
    assert Q(".0038")<= (P[0]*scales[0]).bounds()[0] and (P[0]*scales[0]).bounds()[1]<=Q(".0039")
    assert Q("-.00019")<= (P[1]*scales[1]).bounds()[0] and (P[1]*scales[1]).bounds()[1]<=Q("-.00016")
    assert Q(24)<=C.bounds()[0] and C.bounds()[1]<=Q(26)
    Xc=[I(p[0]),I(p[1]),I(0),I(0)]; gc=source(I(0),Xc,I(Cref),w,ec); Xc[2:]=[gc[2].x,gc[3].x]
    start=0
    if resume is not None:
        start,X,Xc,V,minF,minA,maxT,maxV,minNu,H,a2,be=resume
        assert 0<=start<=steps
    for i in range(start,steps):
        a=Q(i,steps); c=Q(i+1,steps); r=I(a,c); dt=(c*c-a*a)/2; lam=(a/c)**3
        def advance(X,C):
            def endpoint(Y):return combine(X,[g.x for g in source(r,Y,C,w,ec)],dt,lam)
            Y,E=tube(X,endpoint); G=source(r,Y,C,w,ec)
            if a>0:
                ga=source(I(a),X,C,w,ec); deriv=[r*G[0].x,r*G[1].x,3*(G[2].x-Y[2])/r,3*(G[3].x-Y[3])/r]
                dg=[sum(g.d[j]*deriv[j] for j in range(4))+g.d[5] for g in G]
                w1=(c**3-a**3)/3-a*dt; w2=3*(c**4-a**4)/(4*c**3)-a*(1-lam)
                R=combine(X,[g.x for g in ga],dt,lam)
                E=[intersect(x,y+ww*d) for x,y,ww,d in zip(E,R,[w1,w1,w2,w2],dg)]
            return Y,E,G
        Y,E,G=advance(X,C)
        q,nu,u,zf=[v*s for v,s in zip(Y,scales)]; F=1-2*r*r*u; N=b.ex(nu); A=N*b.sqrt(F); W=N/b.sqrt(F)
        m,_=b.mass(q,w); t=b.pos((ec/(N*m))**2-1); Pmax=m*b.sqrt(t)
        minF=min(minF,F.bounds()[0]); minA=min(minA,A.bounds()[0]); maxT=max(maxT,t.bounds()[1]); maxV=max(maxV,(G[0].x*scales[0]).bounds()[1]); minNu=min(minNu,(G[1].x*scales[1]).bounds()[0])
        A0=4*b.pi*C*(m*m*Pmax**3/3+Pmax**5/5)
        A1=4*b.pi*C*(m*m*Pmax**3/3+Pmax**5/3+Pmax**7/(35*m*m)); A2=b.matter(q,nu,C,w,ec)[0]/4
        H+=(c**3-a**3)/3*(W**2*b.sqrt(F)*A0); a2+=(c-a)*I.raw(0,H.hi)*(A1/(F*b.sqrt(F))); be+=(c-a)*I.raw(0,H.hi)*(A2/(F**2*W))
        sensitivity_tubes=[]
        if sens:
            for j in range(3):
                old=V[j]
                T,E0=tube(old,lambda v:combine(old,matvec(G,v,Cref,j),dt,lam))
                sensitivity_tubes.append(T)
                gv=matvec(G,T,Cref,j); wgt=[dt,dt,1-lam,1-lam]; keep=[Q(1),Q(1),lam,lam]
                diff=[I(0,dt)*gv[i] if i<2 else I(0,1-lam)*(gv[i]-old[i]) for i in range(4)]
                # Evaluate the signed affine map on the initial sensitivity box
                # before adding the whole-cell variation remainder.
                E1=[sum((I(int(i==k)*keep[i])+wgt[i]*G[i].d[k])*old[k] for k in range(4))+wgt[i]*(G[i].d[4]*Cref*int(j==2)+sum(G[i].d[k]*diff[k] for k in range(4))) for i in range(4)]
                V[j]=[intersect(v,e) for v,e in zip(E0,E1)]
        Yc,Xc,_=advance(Xc,I(Cref))
        if sens:
            E=[intersect(e,xc+sum(v[k]*I(-h,h) for v in V)) for k,(e,xc) in enumerate(zip(E,Xc))]
        X=E
        if observe is not None:
            # Mean-value enclosure at EVERY radius in this cell, not just its endpoint.
            tight=[intersect(y,yc+sum(T[k]*I(-h,h) for T in sensitivity_tubes)) for k,(y,yc) in enumerate(zip(Y,Yc))] if sens else Y
            observe(i,a,c,tight,C,w,ec)
        if checkpoint is not None:
            checkpoint((i+1,X,Xc,V,minF,minA,maxT,maxV,minNu,H,a2,be))
        if (i+1)%100==0:print('progress',n,i+1,'of',steps,'q',X[0],flush=True)
    q,nu,u,z=[x*s for x,s in zip(X,scales)]; A=b.ex(nu)*b.sqrt(1-2*u); d=z/A
    R=[X[0]-1,X[1],d/scales[3]-I('-1.198873478480','-1.198856221592')]
    qc,nuc,uc,zc=[x*s for x,s in zip(Xc,scales)]; dc=zc/(b.ex(nuc)*b.sqrt(1-2*uc)); Rc=[Xc[0]-1,Xc[1],dc/scales[3]-I('-1.198873478480','-1.198856221592')]
    print('mode',n,'h',float(h),'mass',u,'residual',R,'center residual',Rc,flush=True)
    if sens:
        J=[]
        for v in V:
            # D_s mass dependence separately Lipschitz bounded in scaled mass.
            dp=v[3]/A+d*(-v[1]*scales[1]+v[2]*scales[2]/(1-2*u))/scales[3]
            J.append([v[0],v[1],dp])
        print('Jacobian columns (excluding exterior map)',J,'mass sensitivities',[v[2] for v in V],flush=True)
        # Inverse of a rational midpoint, only used as fixed preconditioner.
        import sympy as sp
        B=sp.Matrix(3,3,lambda i,j:Q(J[j][i].lo+J[j][i].hi,2*S)).inv()
        B=[[Q(B[i,j]) for j in range(3)] for i in range(3)]
        mag=lambda x:max(abs(v) for v in x.bounds())
        center=max(mag(sum(B[i][j]*Rc[j] for j in range(3))) for i in range(3))
        lip=Q('.0268754') # W62 surface derivative Lipschitz divided by .001, m/.0001
        masslip=sum(mag(v[2]) for v in V)
        defect=max(sum(mag(I(int(i==j))-sum(B[i][k]*J[j][k] for k in range(3))) for j in range(3))+abs(B[i][2])*lip*masslip for i in range(3))
        print('center',float(center),'increment factor',float(defect),'h',float(h),'budget',float(center+defect*h), 'preconditioner',[[float(x) for x in row] for row in B],flush=True)
        ok=center+defect*h<h and u.lo>=Q('.000073')*S and u.hi<=Q('.000076')*S
        kinetic=1-b.sqrt(I.raw(0,a2.hi)).bounds()[1]-be.bounds()[1]
        print('full cube coefficient bounds F,A,t,qprime/r,nuprime/r,a0',*[float(x) for x in (minF,minA,maxT,maxV,minNu,kinetic)],flush=True)
        print('Brouwer budget pass',ok,flush=True)
        assert minF>Q('.999') and minA>Q('.999') and maxT<Q('.1') and maxV<0 and minNu>0 and kinetic>Q('.94')
        if require_match:
            assert ok
            print('PASS: matched root existence and kinetic lower coefficient on the whole cube, conditional on W59/W62/W64 certificates',flush=True)
        else:
            print('PASS: whole-cell tube export guards; no new matching-root assertion',flush=True)
    return R
if __name__=='__main__':
    run(int(sys.argv[1]),int(sys.argv[2]),Q(sys.argv[3]))
