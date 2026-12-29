#!/usr/bin/env python3
"""Exact finite transfer controls; no continuous Wilson or continuum claim."""
import sympy as S
from itertools import product
Q=S.Rational
checks=0

def check(ok):
    global checks
    assert ok
    checks+=1

def vacuum():
    for weights,f0,lam,mu in product([(1,2,3),(2,3,5),(1,1,1)],[(1,0,-1),(0,2,-1),(3,-2,1)],[Q(1,5),Q(2,5),Q(3,5)],[Q(0),Q(1,10)]):
        p=S.Matrix([Q(x,sum(weights)) for x in weights]); W=S.diag(*p); one=S.ones(3,1); Pi=one*p.T
        inn=lambda x,y:(x.T*W*y)[0]
        f=S.Matrix(f0);f=f-one*inn(one,f);n=inn(f,f)
        if not n:continue
        P=mu*S.eye(3)+(1-mu)*Pi+(lam-mu)*f*f.T*W/n
        if min(P)<=0:continue
        check(P*one==one);check(P.T*W==W*P);check(P*f==lam*f)
        z=S.Matrix([x*x/n-1 for x in f]);m4=sum(p[i]*f[i]**4/n**2 for i in range(3));E=S.eye(3)-P
        fourth=sum(p[i]*P[i,j]*(f[i]-f[j])**4/n**2 for i,j in product(range(3),repeat=2))
        e=inn(z,E*z);check(e==Q(4,3)*(1-lam)*m4-fourth/6)
        L=(S.eye(3)+P)*(E+Pi).inv(); Ldual=E*(S.eye(3)+P).inv()
        check(0<=inn(z,Ldual*z)<=e)
        for a in ((0,-1,-3),(-3,-1,0),(-1,-1,-1),(0,-2,-1)):
            A=S.diag(*a);B=S.Matrix(a)-one*inn(one,S.Matrix(a));J=(A*P+P*A)/2
            hdot=L*B/2;check(E*hdot==J*one-one*inn(one,J*one));check(inn(one,hdot)==0)
            psi2=inn(B,L*B);check(psi2==2*inn(B,hdot));check(psi2>=0)
            drift=inn(B,z);check(drift**2<=psi2*inn(z,Ldual*z));check(drift**2<=Q(4,3)*(1-lam)*m4*psi2)
            check(drift==inn(f,A*f)/n-inn(one,A*one))

def pd(K,J,n):return sum((K**j*J*K**(n-1-j) for j in range(n)),S.zeros(K.rows))
def fixed_frame():
    for K,A,H,Hd,t,L,k,w in product([S.Matrix([[2,1],[1,2]]),S.diag(2,2),S.diag(2,0)],[S.diag(-1,-3),S.Matrix([[0,1],[1,0]])],[S.Matrix([[1,2],[-1,3]])],[S.Matrix([[0,1],[2,-1]])],[6,8],[16],[2],[0,1]):
        M=L+2*w;J=(A*K+K*A)/2;Z=S.trace(K**M);Zd=S.trace(pd(K,J,M));Cs=[];Cd=[];Bs=[];Bd=[]
        for off in (-2,-1,0,1,2):
            b=t+off*k;c=L-b;P=K**(c//2);Qm=K**(b//2)
            B=P*H*Qm;T=pd(K,J,c//2)*H*Qm+P*Hd*Qm+P*H*pd(K,J,b//2)-Zd/(2*Z)*B
            Bs.append(B);Bd.append(T)
            C=S.trace(B.T*B)/Z;Cdot=2*S.trace(B.T*T)/Z
            Cs.append(C);Cd.append(Cdot)
        V=Bs[1]-Bs[3];U=Bs[0]-2*Bs[2]+Bs[4];Vd=Bd[1]-Bd[3];Ud=Bd[0]-2*Bd[2]+Bd[4]
        inner=lambda X,Y:S.trace(X.T*Y)/Z
        D=Cs[1]-2*Cs[2]+Cs[3];E=Cs[0]-4*Cs[1]+6*Cs[2]-4*Cs[3]+Cs[4]
        Dd=Cd[1]-2*Cd[2]+Cd[3];Ed=Cd[0]-4*Cd[1]+6*Cd[2]-4*Cd[3]+Cd[4]
        check(D==inner(V,V));check(E==inner(U,U));check(Dd==2*inner(V,Vd));check(Ed==2*inner(U,Ud))
        if D:
            R=E/D;Rdot=(Ed-R*Dd)/D
            check(Rdot==2*(inner(U,Ud)-R*inner(V,Vd))/D)
            check(Rdot==2*(inner(U,Ud+3*U)-R*inner(V,Vd+3*V))/D)

if __name__=='__main__':
    vacuum(); n=checks; fixed_frame(); print(f'PASS {checks} exact rational controls: {n} vacuum intensity, {checks-n} fixed frame')
