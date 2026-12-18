"""Exact paired quaternion channel bound and literal private-link ribbon geometry.
No continuous Wilson integration or physical mass-gap assertion.
"""
from fractions import Fraction as F
from itertools import product, combinations
from random import Random

def dot(x,y): return sum(a*b for a,b in zip(x,y))
def norm(x): return dot(x,x)
def conj(x): return (x[0], *(-v for v in x[1:]))
def mul(x,y):
    a,b,c,d=x; e,f,g,h=y
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def unit(v):
    s=norm(v); return ((1-s)/(1+s),*(2*x/(1+s) for x in v))
def channel(x,r): return (x[0],*(r*v for v in x[1:]))

def algebra():
    rng=Random(369); n=0
    for _ in range(4000):
        a,b=[unit(tuple(F(rng.randint(-5,5),6) for _ in range(3))) for _ in range(2)]
        x=tuple(F(rng.randint(-9,9),7) for _ in range(4))
        r=F(rng.randint(0,19),20)
        r1,r2=r*F(rng.randint(0,10),10),r*F(rng.randint(0,10),10)
        def rotate(v): return mul(mul(a,v),conj(b))
        rel=mul(a,conj(b)); delta=norm(rel[1:]); y=channel(x,r1); z=rotate(y); w=channel(z,r2)
        assert norm(a)==norm(b)==1 and norm(z)==norm(y); n+=1
        assert delta==1-rel[0]**2; n+=1
        assert norm(x)-norm(w)==(1-r1*r1)*norm(x[1:])+(1-r2*r2)*norm(z[1:]); n+=1
        assert norm(x)-norm(w)>=(1-r*r)*delta*norm(x)/16; n+=1
        assert norm(w)<=norm(x); n+=1
    return n

def geometry(m):
    shape=(8*m+8,4,4,4)
    def step(x,i):
        y=list(x); y[i]=(y[i]+1)%shape[i]; return tuple(y)
    def edge(t,x=0,i=0): return ((t,x,0,0),i)
    a=[]; b=[]; chosen=[]; pivots=[]; bridges=[]
    for k in range(m):
        t=8*k
        a.extend(edge(t+j) for j in range(8))
        # Each item is (positive edge, orientation); direction-1 return is inverse.
        b.extend([(edge(t),1),(edge(t+1),1),(edge(t+2,0,1),1),
                  *((edge(t+j,1),1) for j in (2,3,4)),(edge(t+5,0,1),-1),
                  *((edge(t+j),1) for j in (5,6,7))])
        pivots.extend([edge(t),edge(t+6)]); bridges.append(edge(t+3,1))
        chosen.extend([edge(t),edge(t+6),edge(t+3,1)])
    assert len(set(chosen))==3*m
    assert [e for e in a if e in pivots]==pivots
    assert [e for e,s in b if e in pivots]==pivots
    assert all(a.count(e)==0 and sum(f==e for f,s in b)==1 for e in bridges)
    end=(8*m,0,0,0); cur=(0,0,0,0)
    for (x,i),s in b:
        if s==1: assert cur==x; cur=step(x,i)
        else: assert cur==step(x,i); cur=x
    assert cur==end
    chosen=set(chosen); n=5
    for x in product(*(range(k) for k in shape)):
        for i,j in combinations(range(4),2):
            face={(x,i),(step(x,i),j),(step(x,j),i),(x,j)}
            assert len(face&chosen)<=1; n+=1
    return n

if __name__=='__main__':
    print(f'{algebra()+sum(geometry(m) for m in range(1,9))} exact assertions PASS')
