"""TG68: exact reflection controls and continuous frozen SU(2) fibre diagnostic."""
from itertools import product
import numpy as np
from scipy.optimize import brentq
from scipy.special import ive
import sympy as sp

# Dic_3, a nonabelian subgroup of SU(2); exact scaled Wilson weights beta=4 log 2.
G=list(product(range(6),range(2)))
def mul(a,b):
    k,l=a; m,n=b
    return ((k+(-1)**l*m+3*l*n)%6,l^n)
def inv(a):
    return next(b for b in G if mul(a,b)==(0,0))
def tr(a):
    return (2,1,-1,-2,-1,1)[a[0]] if a[1]==0 else 0
def conj(g,a): return mul(mul(g,a),inv(g))
def comm(a,b): return mul(mul(mul(a,b),inv(a)),inv(b))
def electric(a,b): return 2**(4+2*tr(mul(inv(a),b)))
X=list(product(G,repeat=2)); idx={x:i for i,x in enumerate(X)}
swap=np.array([idx[x[::-1]] for x in X]); h=np.array([tr(a)-tr(b) for a,b in X],dtype=object)
M=[2**(2+tr(comm(a,b))) for a,b in X]
conjugates=[[tuple(conj(g,a) for a in y) for g in G] for y in X]
K=np.array([[M[i]*M[j]*sum(electric(x[0],a)*electric(x[1],b) for a,b in conjugates[j]) for j in range(len(X))] for i,x in enumerate(X)],dtype=object)
assert np.array_equal(K,K.T) and np.array_equal(K,K[np.ix_(swap,swap)])
assert np.array_equal(h[swap],-h)
count=0; noncommuting=0
for b in (1,2):
    T=K if b==1 else K@K
    Q=T@T
    J=T*(h[:,None]-h[None,:]); R=Q*(h[:,None]+h[None,:])-2*((T*h[None,:])@T)
    assert np.array_equal(R,-R.T[np.ix_(swap,swap)])
    assert np.array_equal(J,J.T[np.ix_(swap,swap)])
    for i,j in enumerate(swap):
        assert R[i,j]==0
        assert J[i,j]==2*T[i,j]*h[i]
        count+=2
        if h[i]!=0 and comm(*X[i])!=(0,0):
            assert J[i,j]!=0; noncommuting+=1
    # Coherent equal padding preserves the odd/even composite parity.
    U=K@R@K; V=K@J@K
    assert np.array_equal(U,-U.T[np.ix_(swap,swap)])
    assert np.array_equal(V,V.T[np.ix_(swap,swap)])
    assert all(U[i,j]==0 for i,j in enumerate(swap))
    count+=len(X)
assert noncommuting>0
print(f'exact reflected-pair checks: {count}; noncommuting nonzero contrasts: {noncommuting}')

# One actual central spatial link conditioned on its six Wilson staples.
# Four spatial staples in two noncommuting transverse directions, two time endpoints.
# S^3 mean m(t)=I_2(t)/I_1(t). Mark is the first spatial plaquette trace.
alpha=1.0
rows=[]
for beta in (16,64,256,1024,4096):
    phi=alpha/np.sqrt(beta); cp=np.cos(phi); sp_=np.sin(phi)
    def mean(t): return ive(2,t)/ive(1,t)
    c=brentq(lambda c:c-mean(beta*(2*c+4*cp)),0.0,1.0,xtol=1e-15)
    t=beta*(2*c+4*cp); m=mean(t); sn=np.sqrt(1-c*c)
    contrast=2*beta*sp_*sn; defect=2*beta*cp*(c-m)
    var=beta**2*(cp**2*(1-m*m-3*m/t)+sp_**2*m/t)
    # Both signs occur near the root, at fixed regular staples.
    lo=c-(1-c)/4; hi=c+(1-c)/4
    assert lo-mean(beta*(2*lo+4*cp))<0<hi-mean(beta*(2*hi+4*cp))
    assert abs(defect)<1e-9 and contrast>1 and var>0
    rows.append((beta,contrast,defect,var))
assert abs(rows[-1][1]-np.sqrt(2)*alpha)<0.002
assert abs(rows[-1][3]-(1/24+alpha**2/6))<0.002
for row in rows: print('frozen fibre beta, scaled contrast, defect, variance:',*row)
# Leading quadratic normal form, componentwise exact polynomial identity.
a,b,s,v=sp.symbols('a b s v',real=True)
assert sp.expand(((a-s)**2-(b-s)**2)/2-(a-b)*((a+b)/2-s))==0
assert sp.expand(((a-s)**2+(b-s)**2)/2-((a+b)/2-s)**2-((a-b)/2)**2)==0
print('2 symbolic normal-form checks PASS')

# Five placements on ONE fully padded original bridge; unequal padding included.
A=np.array([[5,2,1],[2,6,2],[1,2,4]],dtype=object)
hh=np.array([2,-1,3],dtype=object)
P=[np.eye(3,dtype=object)]
for _ in range(7): P.append(P[-1]@A)
H=np.diag(hh); checks=0
for u,v in ((1,1),(1,2),(2,1)):
    L=u+4+v
    W=np.zeros((3,3),dtype=object); S=W.copy(); T=W.copy(); SS=W.copy(); TT=W.copy()
    for path in product(range(3),repeat=L+1):
        w=1
        for a,b in zip(path,path[1:]): w*=A[a,b]
        p=(path[0],path[-1]); U=hh[path[u]]-2*hh[path[u+2]]+hh[path[u+4]]
        V=hh[path[u+1]]-hh[path[u+3]]
        W[p]+=w; S[p]+=w*U; T[p]+=w*V; SS[p]+=w*U*U; TT[p]+=w*V*V
    assert np.array_equal(W,P[L])
    assert np.array_equal(S,P[u]@(H@P[4]+P[4]@H-2*P[2]@H@P[2])@P[v])
    assert np.array_equal(T,P[u+1]@(H@P[2]-P[2]@H)@P[v+1])
    for p in product(range(3),repeat=2):
        assert W[p]*SS[p]>=S[p]**2 and W[p]*TT[p]>=T[p]**2
        checks+=2
    # Common periodic normalization: sum W^2 = Tr(A^(2L)).
    assert sum(z*z for z in W.flat)==sum((P[L]@P[L]).diagonal())
    checks+=4
print(f'five-placement exact controls: {checks}')
