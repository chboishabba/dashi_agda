"""TG181: magnetic block saturation; finite diagnostics, not a mass gap."""
import sympy as s
import numpy as np
from scipy.special import ive, roots_jacobi
from itertools import product
Q=s.Rational
exact=num=0
for p,e,N in product([Q(1,3),Q(1,9),Q(1,27),Q(1,2)], [Q(0),Q(1,100),Q(1,10),Q(1,4)], [2,4,6,8]):
    K=s.diag(1,Q(3,4)); D=p*e*s.Matrix([[1,Q(1,2)],[Q(1,2),-1]])/2
    A=p*K+D; B=K-A; Z=s.trace(K**N); eps=p*e
    assert A.det()>0 and B.det()>0; exact+=1
    assert s.trace(A*B*K**(N-2))==p*(1-p)*Z+(1-2*p)*s.trace(D*K**(N-1))-s.trace(D**2*K**(N-2)); exact+=1
    assert s.trace(D**N)<=eps**N*Z; exact+=1
    assert s.trace(A*B*K**(N-2))>=(p-eps)*(1-p+eps)*Z; exact+=1
    assert s.trace((A*B)**(N//2))**2 >= ((1-e)/(1+e))**(2*N)*s.trace(A**N)*s.trace(B**N); exact+=1
    assert s.trace((A*B)**(N//2))**2 <= s.trace(A**N)*s.trace(B**N); exact+=1
    if e==0:
        assert s.trace((A*B)**(N//2))== (p*(1-p))**(N//2)*Z; exact+=1

def sn(A,N):
    x=np.linalg.svd(A,compute_uv=False); return np.linalg.norm(x,ord=N)
def sqrtm(A):
    d,V=np.linalg.eigh((A+A.T)/2); return (V*np.sqrt(np.maximum(d,0)))@V.T
def check(K,A,N,p):
    global num
    B=K-A; scale=sn(K,N); a=sn(A,N)/scale; b=sn(B,N)/scale
    c=sn(sqrtm(A)@sqrtm(B),N)/scale; eps=sn(A-p*K,N)/scale
    lower=max(0,p*(1-p)-abs(1-2*p)*eps-eps**2)
    assert c<=sqrt(a*b)+1e-10; num+=1
    assert c*sqrt(a*b)>=lower-1e-10; num+=1
    assert c>=lower/sqrt((p+eps)*(1-p+eps))-1e-10; num+=1
    if eps<p<=.5:
        assert c/sqrt(a*b)>=(p-eps)/(p+eps)-1e-10; num+=1
    return eps/p,c/sqrt(a*b)
from math import sqrt
rng=np.random.default_rng(181)
for N,p in product([2,4,8,16],[1/3,1/9,1/27,.5]):
    for _ in range(12):
        X=rng.normal(size=(6,6)); K=X@X.T+np.eye(6); K/=sn(K,N)
        Y=rng.normal(size=(6,6)); Y=(Y+Y.T)/2; Y/=np.linalg.norm(Y,2)
        A=sqrtm(K)@(p*np.eye(6)+p*.25*Y)@sqrtm(K)
        check(K,A,N,p)
# One gauge-invariant SU2 square: character basis; four electric links,
# full projected exponential magnetic half and one raw C3 residue projector.
for beta in [2,4,8,16,32,64,128]:
    x,w=roots_jacobi(256,.5,.5); n=48; H=np.ones((n,len(x))); H[1]=2*x
    for j in range(2,n): H[j]=2*x*H[j-1]-H[j-2]
    M=(H*(w*2/np.pi*np.exp(beta*(x-1)/2)))@H.T
    cs=ive(np.arange(1,n+1),beta)/ive(1,beta)
    S=cs[:,None]**2*M; K=S.T@S
    f=np.array([sum(k%3==0 for k in range(-j,j+1,2))/(j+1) for j in range(n)])
    A=S.T@(f[:,None]*S)
    u,ratio=check(K,A,12,1/3)
    print(f'beta={beta:3d} u={u:.8g} cross={ratio:.8g}')
print(f'PASS {exact} exact assertions; {num} floating checks')
