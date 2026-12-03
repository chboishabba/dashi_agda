"""Exact directional jets of the native L=2 averaged chart.
Reuse Path13 log/dexp and quaternion conventions; independent Fraction oracle.
No full Bloch loop, continuum or kernel acceptance claim.
"""
from fractions import Fraction as F
from itertools import product
from math import factorial
import sympy as S

N=4
zero=(F(0),)*4
one=(F(1),F(0),F(0),F(0))
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def scale(a,c): return tuple(c*x for x in a)
def mul(a,b):
    x,y,z,w=a; X,Y,Z,W=b
    return (x*X-y*Y-z*Z-w*W,x*Y+y*X+z*W-w*Z,x*Z-y*W+z*X+w*Y,x*W+y*Z-z*Y+w*X)
def plus(a,b):
    out=dict(a)
    for k,v in b.items(): out[k]=add(out.get(k,zero),v)
    return {k:v for k,v in out.items() if any(v)}
def sm(a,c): return {k:scale(v,c) for k,v in a.items() if c and any(v)}
def pm(a,b):
    out={}
    for (i,j),v in a.items():
        for (k,l),w in b.items():
            if i+k<=N and j+l<=1 and i+j+k+l<=N:
                key=(i+k,j+l);out[key]=add(out.get(key,zero),mul(v,w))
    return {k:v for k,v in out.items() if any(v)}
I={(0,0):one}
def chain(*args):
    out=I
    for a in args: out=pm(out,a)
    return out
def exp(a):
    assert (0,0) not in a
    out=I; power=I
    for n in range(1,N+1):
        power=pm(power,a);out=plus(out,sm(power,F(1,factorial(n))))
    return out
def log(a):
    assert a.get((0,0))==one
    u=plus(a,sm(I,-1));out={};power=I
    for n in range(1,N+1):
        power=pm(power,u);out=plus(out,sm(power,F((-1)**(n+1),n)))
    assert all(v[0]==0 for v in out.values());return out
def inv(a): return {k:(v[0],-v[1],-v[2],-v[3]) for k,v in a.items()}
def mean(ps):
    out={}
    for p in ps: out=plus(out,p)
    return sm(out,F(1,len(ps)))
def residual(paths,W,Q): return mean([log(chain(L,W,R,inv(Q))) for L,R in paths])
def inverse_mean(paths,Q):
    w={}
    for n in range(1,N+1):
        e=residual(paths,exp(w),Q).get((n,0),zero)
        if any(e): w[n,0]=scale(e,-1)
    W=exp(w); assert not residual(paths,W,Q)
    return W,w

def comm(a,b): return plus(pm(a,b),sm(pm(b,a),-1))
def explicit_mean_difference(paths,W,Q):
    hs=[log(chain(L,W,R,inv(W))) for L,R in paths]
    h=mean(hs); m=log(pm(Q,inv(W)))
    first=lambda a:{(1,0):a.get((1,0),zero)}
    h1=first(h)
    correction=sm(mean([comm(first(a),comm(first(a),h1)) for a in hs]),F(-1,12))
    assert all(m.get((n,0),zero)==plus(h,correction).get((n,0),zero) for n in (1,2,3))
    return bool(correction)

def ad(v):
    x,y,z=v[1:];return S.Matrix([[0,-2*z,2*y],[2*z,0,-2*x],[-2*y,2*x,0]])
def logdet2(a,b): return S.trace(b-a*a/2)
def qvec(i): return tuple(F(k==i) for k in range(4))
def matrix_jet(cols,n): return S.Matrix.hstack(*(S.Matrix(c.get((n,1),zero)[1:]) for c in cols))
def jacobian_check(paths,W,Q):
    # Independent residual derivative, via a nilpotent left perturbation s.
    left=[]; right=[]
    for i in range(1,4):
        e=exp({(0,1):qvec(i)})
        left.append(residual(paths,pm(e,W),Q))
        right.append(sm(residual(paths,W,pm(e,Q)),-1))
    B=[matrix_jet(left,n) for n in range(3)]
    A=[matrix_jet(right,n) for n in range(3)]
    assert A[0]==B[0]==S.eye(3)
    assert S.trace(B[1]-A[1])==0
    lhs=logdet2(B[1],B[2])-logdet2(A[1],A[2])
    ls=[ad(L.get((1,0),zero)) for L,R in paths];rs=[ad(R.get((1,0),zero)) for L,R in paths]
    avg=lambda ms:sum(ms,S.zeros(3))/len(ms)
    expected=-S.trace(avg([l*r for l,r in zip(ls,rs)])-avg(ls)*avg(rs))/2
    assert lhs==expected
    return lhs

def main():
    counts=0; signs=set(); distinct=0
    offsets=list(product((0,1),repeat=4))
    for seed in range(5):
        for axis in range(4):
            # Real parity path incidence: internal tree links are identity;
            # V crossing W0 and possible adjacent internal V in next block.
            def v(root,p):
                if p[axis]==0 and all(p[j]==0 for j in range(axis+1,4)): return I
                if p[axis]==1 and all(p[j]==0 for j in range(4) if j!=axis): return I
                vals=tuple(F(((seed+3*axis+2*root+sum((j+1)*x for j,x in enumerate(p))+k*k)%7)-3,8) for k in (1,2,3))
                return exp({(1,0):(F(0),)+vals})
            paths=[]
            for p in offsets:
                z=list(p);z[axis]=1-p[axis];z=tuple(z)
                if p[axis]==0: paths.append((pm(v(0,p),v(0,z)),I))
                else: paths.append((v(0,p),v(1,z)))
            Q=exp({(1,0):scale(qvec(1+(seed+axis)%3),F(1,5))})
            W,w=inverse_mean(paths,Q);counts+=N
            lin=plus(log(Q),sm(mean([plus(log(L),log(R)) for L,R in paths]),-1))
            assert w.get((1,0),zero)==lin.get((1,0),zero);counts+=1
            assert pm(W,inv(W))==I;counts+=1
            c=jacobian_check(paths,W,Q);counts+=4
            signs.add(S.sign(c))
            distinct+=explicit_mean_difference(paths,W,Q);counts+=3
    # Left-only or right-only variation: equivariance makes W map a translation.
    for side in (0,1):
        vals=[exp({(1,0):scale(qvec(i),F(i,7))}) for i in range(1,4)]
        paths=[(a,I) if side==0 else (I,a) for a in vals]
        W,w=inverse_mean(paths,I);assert jacobian_check(paths,W,I)==0;counts+=4
    assert distinct>0;counts+=1
    print('EXACT',counts,'PASS; native parity inverse mean through order 4; Jacobian signs',sorted(signs))
    print('explicit versus implicit cubic difference:',distinct,'of 20 native directions')
    print('No full lattice quantum coefficient evaluated.')
if __name__=='__main__': main()
