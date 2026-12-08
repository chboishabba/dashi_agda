"""JMD/DASHI: exact rational pleccative/Hopf diagonal carrier replay.
Classical Eisenstein/Hamilton algebra and Hopf Gram projection retained.
Independent coordinate checks, not an Agda or Lean kernel receipt.
"""
from fractions import Fraction as Q
from itertools import product
from math import isqrt

Z=(Q(0),Q(0)); O=(Q(1),Q(0)); W=(Q(0),Q(1)); V=(-Q(1),-Q(1))
RAYS=(O,W,V)
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def scale(x,k):return tuple(k*a for a in x)
def sub(x,y):return add(x,scale(y,-1))
def bar(x):a,b=x;return a-b,-b
def mul(x,y):a,b=x;c,d=y;return a*c-b*d,a*d+b*c-b*d
def norm(x):a,b=x;return a*a-a*b+b*b
def coarse(x):a,b=x;return max(a,b)-max(b,0),max(a,b)-max(a,0)
def opposite(x):return coarse(scale(x,-1))
def embed(x):a,b=x;return a-b/2,b/2,b/2,b/2
def read(q):return q[0]+q[1],2*q[1]
def qmul(x,y):
    a,b,c,d=x;e,f,g,h=y
    return a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e

def gaps(x):
    vals=sorted(enumerate((*x,Q(0))),key=lambda p:(p[1],p[0]))
    lo,mid,hi=vals
    return hi[1]-mid[1],mid[1]-lo[1],hi[0],lo[0]

def root(q):
    a,b=isqrt(q.numerator),isqrt(q.denominator)
    assert a*a==q.numerator and b*b==q.denominator
    return Q(a,b)

def decode_radius(c,N,loser):
    m=root(norm(c));n=(root(4*N-3*m*m)-m)/2
    return sub(c,scale(RAYS[loser],n))

def intensity(x,y,r):return norm(add(x,mul(y,r)))
def decode_reads(i,j,k):return (i-j)/3,(k-j)/3
def paired_reads(x,y):return tuple(sum(intensity(a,b,r) for a,b in zip(x,y)) for r in RAYS)

def hopf(x):a,b=x;return scale(mul(a,bar(b)),2),norm(a)-norm(b)
def phase(x,y):return add(mul(bar(x[0]),y[0]),mul(bar(x[1]),y[1]))
def action(x,u):return tuple(mul(a,u) for a in x)
def normpair(x):return sum(map(norm,x))
def spinor(t,u,v):
    s=3*t*t+u*u+3*v*v;d=1+s
    a,b,c,e=(1-s)/d,2*t/d,2*u/d,2*v/d
    return (a+b,2*b),(c+e,2*e)

def main():
    points=list(product((Q(i,3) for i in range(-6,7)),repeat=2))
    for x in points:
        assert read(embed(x))==x and sum(t*t for t in embed(x))==norm(x)
        assert embed(bar(x))==(embed(x)[0],)+scale(embed(x)[1:],-1)
        m,n,i,j=gaps(x);assert i!=j and m>=0 and n>=0
        assert coarse(x)==scale(RAYS[i],m) and opposite(x)==scale(RAYS[j],n)
        assert norm(x)==m*m+n*n+m*n
        assert decode_radius(coarse(x),norm(x),j)==x
        for r in RAYS:assert coarse(mul(r,x))==mul(r,coarse(x))
        for y in points:assert qmul(embed(x),embed(y))==embed(mul(x,y))
    # Every fixed-radius fibre is recovered from its winning ray and losing label.
    # Test all candidate branches, including three-way zero and one-way maxima.
    for m,n in product(map(Q,range(5)),repeat=2):
        for i in range(3):
            c=scale(RAYS[i],m);N=m*m+n*n+m*n
            expected={sub(c,scale(RAYS[j],n)) for j in range(3) if m==0 or n==0 or j!=i}
            actual={decode_radius(c,N,j) for j in range(3)}
            actual={x for x in actual if norm(x)==N and coarse(x)==c}
            assert actual==expected
            assert len(actual)==(1 if n==0 else 3 if m==0 else 2)
    # Actual existing spin rotor, C3 phase square, and central sign.
    q=(Q(1,2),)*4;assert qmul(q,q)==embed(W)
    assert q==embed(scale(V,-1)) and qmul(qmul(q,q),q)==(-Q(1),Q(0),Q(0),Q(0))
    assert len({coarse(scale(v,-1)) for v in RAYS})==1
    # Nonzero unit reflection collision; energy and all C3 re-observations fail.
    x=(Q(15,13),Q(7,13));y=bar(x)
    assert x!=y and norm(x)==norm(y)==1 and coarse(x)==coarse(y)
    assert all(coarse(mul(r,x))==coarse(mul(r,y)) for r in RAYS)
    units={spinor(Q(i,7),Q(0),Q(0))[0] for i in range(-7,8)}|set(RAYS)|{scale(v,-1) for v in RAYS}
    assert all(norm(u)==1 for u in units)
    states=[(O,Z),(Z,O)]+[spinor(Q(i,7),Q(j,5),Q(k,3)) for i,j,k in product(range(-1,2),repeat=3)]
    for x in states:
        assert normpair(x)==1
        h,s=hopf(x);i,j,k=(intensity(x[1],x[0],r) for r in RAYS)
        assert i+j+k==3 and scale(decode_reads(i,j,3-i-j),2)==h
        assert norm(h)==1-s*s
        for u in units:
            y=action(x,u);p=phase(x,y)
            assert hopf(x)==hopf(y) and p==u and norm(p)==1
            assert action(x,sub(coarse(p),opposite(p)))==y
            i,j,k=paired_reads(x,y);assert i+j+k==6
            assert decode_reads(i,j,6-i-j)==p
            assert action(x,decode_reads(i,j,6-i-j))==y
            assert coarse((i-j,k-j))==scale(coarse(p),3)
        for y in states:
            p=phase(x,y);v=action(x,p);h,s=hopf(x);k,t=hopf(y)
            assert normpair(tuple(sub(a,b) for a,b in zip(y,v)))==1-norm(p)
            assert norm(sub(h,k))+(s-t)**2==4*(1-norm(p))
            assert (hopf(x)==hopf(y))==(v==y and norm(p)==1)
    # Two fixed normalized reads, actual decoder error under independent errors.
    errors=[Q(i,8) for i in range(-8,9)]
    for e,f in product(errors,repeat=2):
        d=decode_reads(e,f,-e-f)
        assert norm(d)==(e*e+e*f+f*f)/3<=1
    assert norm(decode_reads(Q(1),Q(1),Q(-2)))==1
    for e,f,g in product(errors,repeat=3):
        assert norm(decode_reads(e,f,g))<=Q(4,9)
    # Each fixed single phase read has a unit phase collision, even at a pole.
    for r in RAYS:
        u,v=mul(bar(r),W),mul(bar(r),V)
        assert u!=v and norm(u)==norm(v)==1
        assert intensity(O,u,r)==intensity(O,v,r)
    print('PASS 289 two-read noise controls; 4913 three-read noise controls; 3 single-read counterexamples')
    print(f'PASS {len(points)} gap/radius/embedding controls; {len(points)**2} ring products; 75 fixed-gap fibres; {len(states)*len(units)} anchored Hopf readbacks; {len(states)**2} metric/base comparisons')

if __name__=='__main__':main()
