#!/usr/bin/env python3
"""Combined Wilson blank-arc log-amplitude and electric current controls.
Finite algebra and literal SU2 single-loop quadrature, not a physical-gap test.
"""
from fractions import Fraction as F
from random import Random
import numpy as np
from scipy.integrate import quad_vec
from scipy.linalg import expm
from scipy.special import ive, kve
from scipy.integrate import quad


def exact():
    rng = Random(408); checks = 0
    for _ in range(256):
        w, v, fx, fy, gx, gy, c, d, ja, je = [F(rng.randrange(1, 10), rng.randrange(1, 10)) for i in range(10)]
        # d denotes log(v/w); only the algebraic tanh(d/2) identity is used here.
        s = w+v; t = (v-w)/s; q = fx*gy; qp = fy*gx
        zx = fx*gx-c; zy = fy*gy-c; df = (fx-fy)*(gx-gy)
        j = v*(qp-c)-w*(q-c)
        raw = ja*d*j/4+je*(w-v)*(qp-q)/4+je*s*df/4
        potential = ja*d*(v-w)*(zx+zy)/8
        current = s*(ja*d-2*je*t)*(qp-q)/8
        mixed = s*(je/4-ja*d*t/8)*df
        assert raw == potential+current+mixed; checks += 1
        assert qp+q-2*c == zx+zy-df; checks += 1
        assert j == (s*(qp-q)+(v-w)*(qp+q-2*c))/2; checks += 1
    print('PASS', checks, 'exact joint current/potential identities')
    return checks


def stage(A, E, a0, b1, p0, q1, Z, c, step):
    JA = -A.copy(); JE = -E.copy()
    np.fill_diagonal(JA, 0); np.fill_diagonal(JE, 0)
    def state(r):
        a = step(r)@a0; b = step(1-r)@b1
        p = step(r)@p0; q = step(1-r)@q1
        return a,b,p/a,q/b
    def boundary(r):
        a,b,f,g = state(r); mu = a*b/Z
        return np.dot(mu*(f*g-c), np.log(b/a)), np.dot(mu,f*f), np.dot(mu,g*g)
    def terms(r):
        a,b,f,g = state(r); mu = a*b/Z; z = f*g-c
        W = np.outer(a,b)/Z; V = W.T; S = W+V; D = V-W
        ell = np.log(b/a); d = ell[:,None]-ell[None,:]; t = D/S
        Q = np.outer(f,g); Qp = Q.T
        df = f[:,None]-f[None,:]; dg = g[:,None]-g[None,:]
        j = V*(Qp-c)-W*(Q-c)
        va = (A@a/a+A@b/b)/2; ve = (E@a/a+E@b/b)/2
        elec = (np.dot(a*f,E@(b*g))-c*np.dot(a,E@b))/Z
        currentA = np.sum(JA*d*j)/4
        currentE = np.sum(JE*W*(Qp-Q))/2
        potential = np.dot(mu*z,va+ve)+np.sum(JA*d*D*(z[:,None]+z[None,:]))/8
        current = np.sum(S*(JA*d-2*JE*t)*(Qp-Q))/8
        mixed = np.sum(S*(JE/4-JA*d*t/8)*df*dg)
        # Symmetric geometric mean; nonlinear vacuum asymmetry starts at fourth order.
        geom=np.sqrt(a*b); H=d/2
        gpot=np.dot(mu*z,(A@geom+E@geom)/geom)
        fac=np.outer(geom,geom)/Z
        quart=np.sum(fac*JA*(H*np.sinh(H)-2*(np.cosh(H)-1))*z[:,None])
        mismatch=np.sum(fac*(JA-JE)*(np.cosh(H)-1)*z[:,None])
        assert abs(potential-gpot-quart-mismatch)<2e-8*max(1,abs(potential))
        cube=np.sum(fac*JA*(H*np.cosh(H)-np.sinh(H))*(Qp-Q))/2
        cmis=np.sum(fac*(JA-JE)*np.sinh(H)*(Qp-Q))/2
        assert abs(current-cube-cmis)<2e-8*max(1,abs(current))
        raw = np.dot(mu*z,va)+currentA+elec
        assert abs(raw-potential-current-mixed) < 2e-8*max(1,abs(raw))
        assert abs(elec-np.dot(mu*z,ve)-currentE-np.sum(JE*W*df*dg)/2)<2e-8*max(1,abs(elec))
        return np.array([potential,current,mixed,raw,elec,currentA,currentE,np.sum(JA*W*df*df),np.sum(JA*W*dg*dg),gpot,quart,mismatch,cube,cmis])
    for r in (.1,.3,.5,.7,.9): terms(r)
    t0,t1 = boundary(0),boundary(1)
    out = quad_vec(terms,0,1,epsabs=2e-9,epsrel=2e-9)[0]
    assert abs(out[3]-out[4]-(t1[0]-t0[0])/2)<2e-7*max(1,abs(out[3]),abs(out[4]))
    assert abs(out[7]-(t0[1]-t1[1]))<2e-7*max(1,abs(t0[1]))
    assert abs(out[8]-(t1[2]-t0[2]))<2e-7*max(1,abs(t1[2]))
    return out,t0,t1


def ring(A,E,C,step,bscore,f,g,length,separation,check_bound):
    n=len(f);m=np.exp(-bscore)
    def value(marked, derivative=False):
        P=np.eye(n);V=np.zeros_like(P)
        for i in range(length):
            wt=m.copy()
            if marked and i==1:wt*=f
            if marked and i==1+separation:wt*=g
            fac=wt[:,None]*C
            dot=wt[:,None]*(C@E)-bscore[:,None]*fac
            V=V@fac+P@dot;P=P@fac
        return np.trace(P),np.trace(V)
    Z,Zd=value(False);num,numd=value(True);c=num/Z
    direct=(numd-c*Zd)/Z
    full=np.zeros(14);bd=0.;loss=np.zeros(2);jump=0.;checks=0
    def arc(Fm,Gm,sep):
        total=np.zeros(14);bound=0.;drop=np.zeros(2);mag=0.;contact=0.;localchecks=0;maxd=0.
        for xi in range(n):
            u=np.eye(n)[xi];a=m*(C@(m*u));p=a*Fm
            b=u
            for _ in range(length-(1+sep)):b=m*(C@b)
            q=b*Gm
            bs=[b];qs=[q]
            for _ in range(sep-1):bs.append(m*(C@bs[-1]));qs.append(m*(C@qs[-1]))
            bs=bs[::-1];qs=qs[::-1]
            # Magnetic contact at the initial marked slice (once for each arc).
            contact+=np.dot(bscore,p*(C@qs[0])-c*a*(C@bs[0]))/Z
            first=None;last=None
            for i in range(sep):
                out,t0,t1=stage(A,E,a,bs[i],p,qs[i],Z,c,step)
                total+=out;localchecks+=23
                if first is None:first=t0
                last=t1
                if check_bound:
                    # Sampled d is not a certified max. A deterministic bound
                    # follows from positive C and the maximum magnetic ratio:
                    # a,b after full C have coordinate ratio <=max C/min C.
                    maxd=2*(np.log(C.max()/C.min())+np.ptp(bscore))
                aa=C@a;pp=C@p
                if i<sep-1:
                    z=pp*qs[i]-c*aa*bs[i];mag+=np.dot(z,bscore)/Z
                    a=m*aa;p=m*pp
                else:a=aa;p=pp
            bound+=last[0]-first[0]
            drop+=np.array([first[1]-last[1],last[2]-first[2]])
        assert np.max(abs(total[7:9]-drop))<2e-8;localchecks+=1
        pred=-bound/2+total[:3].sum()
        assert abs(pred-(total[4]-mag))<2e-8;localchecks+=1
        if check_bound:
            JA=-A.copy();JE=-E.copy();np.fill_diagonal(JA,0);np.fill_diagonal(JE,0)
            K=np.max(JE[JA>0]/JA[JA>0]);assert min(drop)>-1e-10
            assert abs(total[2])<=(K/2+maxd/4)*np.sqrt(max(0.,np.prod(drop)))+1e-9
            localchecks+=2
        return pred,contact,total,localchecks
    # Rotate the same periodic law for the other blank arc, preserving Z and c.
    u=arc(f,g,separation);v=arc(g,f,length-separation)
    pred=u[0]+v[0]-u[1]-v[1]
    assert abs(pred-direct)<2e-8*max(1,abs(direct)),(pred,direct)
    return c,direct,pred,u[3]+v[3]+1


def periodic():
    rng = np.random.default_rng(369); checks = 0
    for length in (8,12,16):
        for _ in range(3):
            n=4;j=rng.uniform(.1,1,(n,n));j=(j+j.T)/2;np.fill_diagonal(j,0)
            A=np.diag(j.sum(1))-j;E=np.eye(n)-expm(-.7*A);C=expm(-A)
            bscore=rng.uniform(0,2,n);f=rng.uniform(-2,2,n);g=rng.uniform(-2,2,n)
            result=ring(A,E,C,lambda r:expm(-r*A),bscore,f,g,length,length//2-1,True)
            checks+=result[-1]
    print('PASS',checks,'finite full periodic two-arc and contact controls')
    return checks


def moments():
    # Initial Riccati barriers for r=I0/I1 at beta=4.
    from math import factorial
    def bounds(n):
        p=sum(F(2)**(2*k+n)/factorial(k)/factorial(k+n) for k in range(6))
        t=F(2)**(12+n)/factorial(6)/factorial(6+n)
        return p,p+t/(1-F(4,7*(7+n)))
    l0,u0=bounds(0);l1,u1=bounds(1)
    assert l0/u1>F(17,16) and u0/l1<F(19,16);checks=2
    for beta in np.geomspace(4,512,25):
        r=ive(0,beta)/ive(1,beta); k=kve(1,beta)/ive(1,beta)*np.exp(-2*beta)
        em=(r*r-1-np.exp(-2*beta)/ive(1,beta)**2)/2
        am=(r/beta-k)/2
        def y(x):
            t=beta*np.exp(-x)
            return ive(1,t)/ive(1,beta)*np.exp(t-beta)
        got=quad(lambda u:y(u/beta)**2/beta,0,50,epsabs=1e-12)[0]+quad(lambda x:y(x)**2,50/beta,50,epsabs=1e-13)[0]
        assert abs(got-em)<2e-12;checks+=1
        assert abs(em-am)<=5/beta**2;checks+=1
        assert 0<=em<=1/beta;checks+=1
        assert 1+1/(2*beta)-1/beta**2<=r<=1+1/(2*beta)+1/beta**2;checks+=1
        # Exact inverse-order upper enclosure for the second jump moment.
        m2cap=2*(quad(lambda u:y(u/beta)**2/(1+(beta*np.exp(-u/beta))**2)/beta,0,50,epsabs=1e-13)[0]+quad(lambda x:y(x)**2/(1+(beta*np.exp(-x))**2),50/beta,50,epsabs=1e-13)[0])
        assert m2cap<=20/beta**3;checks+=1
    print('PASS',checks,'Bessel moment and Riccati controls')
    return checks

def su2():
    checks=0
    for beta,n in ((1.,10),(4.,18),(12.,30)):
        theta=np.arange(1,n+1)*np.pi/(n+1);weight=2*np.sin(theta)**2/(n+1)
        basis=np.sqrt(weight[:,None])*np.sin(theta[:,None]*np.arange(1,n+1))/np.sin(theta[:,None])
        j=np.arange(n);lam=(ive(j+1,beta)/ive(1,beta))**4
        A=(basis*(-np.log(lam)))@basis.T
        score=4*(j+1+beta*ive(j+2,beta)/ive(j+1,beta)-(1+beta*ive(2,beta)/ive(1,beta)))
        E=(basis*score)@basis.T
        B=1-np.cos(theta);M=np.exp(-beta*B/2);C=(basis*lam)@basis.T
        K=M[:,None]*C*M[None,:];vals,vec=np.linalg.eigh(K);L,l=vals[-1],vals[-2]
        h,p=vec[:,-1],vec[:,-2];h*=np.sign(h.sum());rho=l/L
        v=M*h;w=M*p
        out,t0,t1=stage(A,E,v,v,w,w,L,rho,lambda r:(basis*lam**r)@basis.T)
        ah=(basis*lam**.5)@basis.T@v;ph=(basis*lam**.5)@basis.T@w
        tang=beta*np.dot(p*p-h*h,B)-(np.dot(ph,E@ph)/l-np.dot(ah,E@ah)/L)
        assert abs(-out[:3].sum()/rho-tang)<2e-7
        assert abs(out[7]-(1-rho*rho))<2e-8
        assert abs((t1[0]-t0[0])/2+rho*beta*np.dot(p*p-h*h,B))<2e-8
        print('SU2 beta',beta,'rho',rho,'tangent',tang,'potential/current/mixed',out[:3]/rho,'separate A/E currents',out[5:7]/rho)
        checks+=26
        print('  geometric/quartic/mismatch potential',out[9:12]/rho,'cubic/mismatch current',out[12:14]/rho)
    # Literal single-loop SU2 class-function transfer; five placements on the
    # same periodic law with all electric stages and both magnetic contacts.
    beta=4.;n=10;theta=np.arange(1,n+1)*np.pi/(n+1);weight=2*np.sin(theta)**2/(n+1)
    basis=np.sqrt(weight[:,None])*np.sin(theta[:,None]*np.arange(1,n+1))/np.sin(theta[:,None])
    j=np.arange(n);lam=(ive(j+1,beta)/ive(1,beta))**4
    A=(basis*(-np.log(lam)))@basis.T
    es=4*(j+1+beta*ive(j+2,beta)/ive(j+1,beta)-(1+beta*ive(2,beta)/ive(1,beta)))
    E=(basis*es)@basis.T;C=(basis*lam)@basis.T
    # Finite spectral quadrature: not a positivity certificate for all J.
    f=np.cos(theta);values=[];tangents=[];preds=[]
    for sep in (2,4,6,8,10):
        v,d,p,count=ring(A,E,C,lambda r:(basis*lam**r)@basis.T,beta*(1-np.cos(theta)),f,f,12,sep,False)
        values.append(v);tangents.append(d);preds.append(p);checks+=count
    coeff=np.array([[0,1,-2,1,0],[1,-4,6,-4,1]])
    D,F4=coeff@values;dd,de=coeff@tangents;pd,pe=coeff@preds
    assert D>0 and F4>=0 and np.max(abs(np.array([dd-pd,de-pe])))<2e-8;checks+=1
    ratio_dot=(de*D-F4*dd)/D**2; ratio_pred=(pe*D-F4*pd)/D**2
    assert abs(ratio_dot-ratio_pred)<2e-5*max(1,abs(ratio_dot));checks+=1
    print('periodic SU2 five placements D/E',D,F4,'ratio tangent',ratio_dot,'replay error',abs(ratio_dot-ratio_pred))
    print('PASS',checks,'finite SU2 joint tangent diagnostics')
    return checks


if __name__=='__main__':
    print('TOTAL',exact()+moments()+periodic()+su2())
