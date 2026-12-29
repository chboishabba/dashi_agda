#!/usr/bin/env python3
"""Exact finite positive-transfer tests; not continuous Wilson integration."""
from itertools import product
import sympy as S
Q=S.Rational
count=0
def check(ok):
    global count
    assert ok
    count+=1

def inner(u,v):return sum(a*b for a,b in zip(u,v))
def power_dot(K,J,n):
    return sum((K**i*J*K**(n-1-i) for i in range(n)),S.zeros(K.rows))

def case(lams,t,L,k,w):
    K=S.diag(*lams); n=K.rows; M=L+2*w; l=L-t
    A=S.Matrix([[2,-1,3],[-1,-2,1],[3,1,1]])
    for i,j in product(range(n),repeat=2):
        if i!=j and lams[i]==lams[j]:A[i,j]=0
    J=(A*K+K*A)/2
    X=S.Matrix(n,n,lambda i,j: J[i,j]/(lams[j]-lams[i]) if lams[i]!=lams[j] else 0)
    check(X.T==-X);check(J==S.diag(*(lams[i]*A[i,i] for i in range(n)))+X*K-K*X)
    H=S.Matrix([[1,2,-1],[3,-2,1],[1,0,2]])
    Hd=S.Matrix([[0,1,2],[-2,1,-1],[3,1,0]])
    Z=S.trace(K**M); Zd=S.trace(power_dot(K,J,M)); mu=Zd/(M*Z)
    V=[];Vd=[]; f=[];fd=[]
    Cs=[]; Cds=[]
    for off in (-2,-1,0,1,2):
        b=t+off*k; c=L-b; P=K**c; R=K**b
        Pd=power_dot(K,J,c);Rd=power_dot(K,J,b)
        N=Nd=0
        for h,hd in ((H,Hd),(H.T,Hd.T)):
            N+=S.trace(h.T*P*h*R)
            Nd+=S.trace(hd.T*P*h*R+h.T*Pd*h*R+h.T*P*hd*R+h.T*P*h*Rd)
        Cs.append(N/Z); Cds.append(Nd/Z-N*Zd/Z**2)
    for h,hd in ((H,Hd),(H.T,Hd.T)):
        hd=hd-X*h+h*X
        for i,j in product(range(n),repeat=2):
            if not lams[i] or not lams[j]:continue
            b=lams[i]**(l//2)*lams[j]**(t//2)
            u=(lams[i]/lams[j])**(k//2);v=1/u
            g=u-v;gd=Q(k,2)*(u+v)*(A[i,i]-A[j,j])
            V.append(b*g*h[i,j]);f.append(g*g);fd.append(2*g*gd)
            Vd.append(b*(g*hd[i,j]+gd*h[i,j]+g*h[i,j]*(l*A[i,i]+t*A[j,j]-M*mu)/2))
    D=Cs[1]-2*Cs[2]+Cs[3];E=Cs[0]-4*Cs[1]+6*Cs[2]-4*Cs[3]+Cs[4]
    Dd=Cds[1]-2*Cds[2]+Cds[3];Ed=Cds[0]-4*Cds[1]+6*Cds[2]-4*Cds[3]+Cds[4]
    N=inner(V,V);Nd=2*inner(V,Vd)
    check(D==N/Z);check(Dd==Nd/Z)
    check(E==sum(x*x*y for x,y in zip(V,f))/Z)
    check(Ed==sum(2*x*xd*y+x*x*yd for x,xd,y,yd in zip(V,Vd,f,fd))/Z)
    if not D:return
    R=E/D;Rdot=(Ed-R*Dd)/D
    drift=sum(x*x*yd for x,yd in zip(V,fd))/N
    U=[(y-R)*x for x,y in zip(V,f)]
    radial=inner(V,Vd)/N; T=[xd-radial*x for x,xd in zip(V,Vd)]
    check(inner(U,V)==0);check(inner(T,V)==0)
    check(Rdot==drift+2*inner(U,T)/N)
    var=inner(U,U)/N; speed=inner(T,T)/N
    check((Rdot-drift)**2<=4*var*speed)
    # Same witness-scale regularization as B2: f/(1+f/4), extra f=1.
    eps=Q(1,16); reg=(E+eps)/(D+E/4+eps)
    den=N+sum(x*x*y/4 for x,y in zip(V,f))+eps*Z
    ws=[x*x*(1+y/4) for x,y in zip(V,f)]+[eps*Z]
    fs=[y/(1+y/4) for y in f]+[S.Integer(1)]
    check(sum(ws)==den);check(sum(x*y for x,y in zip(ws,fs))/den==reg)
    # Vd includes the common-normalizer derivative; epsilon is fixed.
    wds=[2*x*xd*(1+y/4)+x*x*yd/4 for x,xd,y,yd in zip(V,Vd,f,fd)]+[0]
    fds=[yd/(1+y/4)**2 for y,yd in zip(f,fd)]+[0]
    regdot=(Ed-reg*(Dd+Ed/4))/(D+E/4+eps)
    check(regdot==sum(x*yd+xd*(y-reg) for x,xd,y,yd in zip(ws,wds,fs,fds))/den)
    varreg=sum(x*(y-reg)**2 for x,y in zip(ws,fs))/den
    check(varreg<=reg*(4-reg))

if __name__=='__main__':
    for lams,t,L,k,w in product([(Q(3),Q(2),Q(1)),(Q(2),Q(2),Q(1)),(Q(3),Q(1),Q(0)),(Q(1),Q(1),Q(1))],[6,8],[16,18],[2],[0,1]):
        case(lams,t,L,k,w)
    print('PASS',count,'exact rational controls')

# Exact folded late-moment tail, including the closing arc.
for j,J in product(range(2,15),range(0,9)):
    ys=[Q(1,5),Q(1,2),Q(4,5),Q(9,10),Q(19,20)]
    ws=[Q(2),Q(1,3),Q(3,2),Q(4),Q(1)]
    masses=[w*y**j*(1+y**J) for y,w in zip(ys,ws)]
    loss=[(1-y)**2/y for y in ys];D=sum(masses);R=inner(masses,loss)/D
    var=inner(masses,[(f-R)**2 for f in loss])/D
    for v in (Q(1,2),Q(4,5),Q(9,10)):
        cap=(1-v)**2/v;tail=2*v**(j-2)*sum(ws)/D
        check(sum(w*f*f for y,w,f in zip(ys,masses,loss) if y<v)/D<=tail)
        check(var<=cap*R-R*R+tail)
print('PASS',count,'total exact rational controls including folded tail')
