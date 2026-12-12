"""Exact reflected marked loss-transport checks.
Finite Q8 temporal Wilson/staple restriction and small path controls only.
Not a continuous SU(2) Wilson ensemble or a continuum lower bound.
"""
from itertools import product
import sympy as s

Q=s.Rational
checks=0
def eq(a,b):
    global checks
    assert a==b,(a,b)
    checks+=1

def ok(a):
    global checks
    assert a
    checks+=1

def hs(a,b): return sum(x*y for x,y in zip(a,b))
def ratio(Hd,Hm,L,eps):return (hs(Hd,Hd)+eps*hs(L,L))/(hs(Hm,Hm)+eps*hs(L,L))
def score(H,J,L,Lp,eps):return (hs(H,J)+eps*hs(L,Lp))/(hs(H,H)+eps*hs(L,L))

def finite_group():
    # Q8 elements +/-1,+/-i,+/-j,+/-k as unit quaternions.
    G=[tuple(sign*(i==k) for i in range(4)) for k in range(4) for sign in (1,-1)]
    trace=lambda x:x[0]
    # Re(x^-1 y) = Euclidean quaternion dot product. Positive definite
    # temporal Wilson restriction on Q8; diagonal multiplication represents
    # a fixed spatial staple at both endpoints.
    C=s.Matrix(8,8,lambda i,j:Q(2)**sum(a*b for a,b in zip(G[i],G[j])))
    ok(C.is_positive_definite)
    A=s.diag(*map(trace,G));n=8
    # F at three actual placements in one half history.
    coeffs_m={2:Q(1,2),6:Q(-1,2)}
    coeffs_d={2:1,4:-2,6:1}
    for t in (Q(1),Q(3,2),Q(2),Q(3)):
        K=s.Matrix(8,8,lambda i,j:C[i,j]*t**(trace(G[i])+trace(G[j])))
        Kp=A*K+K*A
        P=[s.eye(8)];J=[s.zeros(8)]
        for k in range(n):
            P.append(P[-1]*K);J.append(J[-1]*K+P[-2]*Kp)
        L,Lp=P[n],J[n]
        eq(Lp,sum((P[k]*Kp*P[n-1-k] for k in range(n)),s.zeros(8)))
        def mark(c):
            H=sum((v*P[k]*A*P[n-k] for k,v in c.items()),s.zeros(8))
            Hp=sum((v*(J[k]*A*P[n-k]+P[k]*A*J[n-k]) for k,v in c.items()),s.zeros(8))
            # Explicit insertion of the score at each of the two endpoints
            # of every temporal bond, on either side of the mark.
            parts=[]
            for q in range(n):
                T=s.zeros(8)
                for k,v in c.items():
                    if q<k:T+=v*P[q]*Kp*P[k-q-1]*A*P[n-k]
                    else:T+=v*P[k]*A*P[q-k]*Kp*P[n-q-1]
                parts.append(T)
            eq(Hp,sum(parts,s.zeros(8)))
            return H,Hp,parts
        Hd,Dp,DS=mark(coeffs_d);Hm,Mp,MS=mark(coeffs_m)
        X=Hm+Hd/2;Y=Hm-Hd/2;Z=hs(L,L)
        E=hs(Hd,Hd)/Z;M=hs(Hm,Hm)/Z;D=hs(X,Y)/Z
        eq(D,M-E/4);ok(D>=0)
        for eps in (Q(1,100),Q(1,10**6)):
            R=ratio(Hd,Hm,L,eps)
            Nd=hs(Hd,Hd)+eps*Z;Nm=hs(Hm,Hm)+eps*Z
            raw=2*(hs(Hd,Dp)+eps*hs(L,Lp))/Nd-2*(hs(Hm,Mp)+eps*hs(L,Lp))/Nm
            eq(raw,2*(score(Hd,Dp,L,Lp,eps)-score(Hm,Mp,L,Lp,eps)))
            parts=[]
            for q in range(n):
                S=P[q]*Kp*P[n-q-1]
                parts.append(score(Hm,MS[q],L,S,eps)-score(Hd,DS[q],L,S,eps))
            eq(raw,-2*sum(parts))
            # Every common scalar shift of the half source cancels.
            for c in (-3,2,17):
                eq(score(Hm,Mp+c*Hm,L,Lp+c*L,eps)-score(Hd,Dp+c*Hd,L,Lp+c*L,eps),sum(parts))
            r=R/2
            ok(E>=r*M-(1-r)*eps)
            ok((1-r/4)*E>=r*D-(1-r)*eps)
        print('Q8 t=',t,'unregularized E/M=',float(E/M),flush=True)

def signed_path_controls():
    # Literal finite half path enumeration, with a mark depending on internal
    # coordinates. Compare signed source marginals against derivatives.
    for t in (Q(1),Q(3,2),Q(2),Q(4)):
        states=range(3);bdy=list(product(states,repeat=2));eps=Q(1,37)
        paths=[]
        for x,z,y in product(states,repeat=3):
            a=(x+2*z-y, (z-y)**2)
            W=Q(1,1+abs(x-z)+abs(z-y))*t**sum(a)
            paths.append(((x,y),W,a,Q(z-x),Q(y-z+1)))
        L={b:sum(w for b0,w,a,d,m in paths if b0==b) for b in bdy}
        for idx in (3,4):
            H={b:sum(row[1]*row[idx] for row in paths if row[0]==b) for b in bdy}
            N=sum(H[b]**2+eps*L[b]**2 for b in bdy)
            eta=[w*(H[b]*row[idx]+eps*L[b])/N for row in paths for b,w,a,d,m in (row,)]
            eq(sum(eta),1)
            for k in (0,1):
                J={b:sum(row[1]*row[idx]*row[2][k] for row in paths if row[0]==b) for b in bdy}
                Lp={b:sum(row[1]*row[2][k] for row in paths if row[0]==b) for b in bdy}
                actual=sum(e*row[2][k] for e,row in zip(eta,paths))
                eq(actual,sum(H[b]*J[b]+eps*L[b]*Lp[b] for b in bdy)/N)
                # Conditional-density plus moving-mark split, both actual terms.
                c={b:J[b]/L[b]-(H[b]/L[b])*(Lp[b]/L[b]) for b in bdy}
                density=sum((H[b]**2+eps*L[b]**2)*Lp[b]/L[b] for b in bdy)/N
                shape=sum(H[b]*L[b]*c[b] for b in bdy)/N
                eq(actual,density+shape)
    # Positive half path weights with both signed marks zero at anchor;
    # ratio goes to zero as source increases despite regularization.
    eps=Q(1,1000)
    for t in (Q(1),Q(2),Q(10),Q(100)):
        L=1+t+t*t;Hd=t-1;Hm=t*t-1
        R=(Hd*Hd+eps*L*L)/(Hm*Hm+eps*L*L)
        if t==1:eq(R,1)
        else:ok(R<1)
        if t==100:ok(R<Q(1,100))
    # With epsilon going to zero after the anchor, no uniform bound follows.
    for t in (10,100,1000):
        eps=Q(1,t**4);L=1+t+t*t;Hd=t-1;Hm=t*t-1
        R=(Hd*Hd+eps*L*L)/(Hm*Hm+eps*L*L)
        ok(R<Q(2,t*t))

if __name__=='__main__':
    finite_group();signed_path_controls();print('PASS',checks,'exact rational controls')
