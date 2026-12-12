from collections import Counter
import sympy as s


def symbolic():
    x,w=s.symbols('x w'); l=1-w
    f=w*w+w+1
    def rem(p): return s.rem(s.expand(p),f,w)
    assert rem(l*l+3*w)==0
    assert rem(l**6+27)==0
    assert s.expand((x**3+1)*(x**3-8)**2-(x**3+4)**3+27*x**6)==0
    # Clear the denominators in the secant x and y formulas.
    assert rem(4*(x**3+1)-(1+w)*l*l*x**3-(x**3+4))==0
    assert rem(2*(l*l*x**3-(x**3+4))-l**3*x**3-(x**3-8))==0
    print('PASS 5 exact symbolic identities')


def check(p):
    w=next(a for a in range(2,p) if (a*a+a+1)%p==0)
    l=(1-w)%p
    pts=[None]+[(x,y) for x in range(p) for y in range(p) if (y*y-x**3-1)%p==0]
    def neg(P): return None if P is None else (P[0],-P[1]%p)
    def add(P,Q):
        if P is None:return Q
        if Q is None:return P
        x,y=P;u,v=Q
        if x==u and (y+v)%p==0:return None
        m=((3*x*x)*pow(2*y,-1,p) if x==u else (v-y)*pow(u-x,-1,p))%p
        X=(m*m-x-u)%p
        return X,(m*(x-X)-y)%p
    def phi(P):return None if P is None else (w*P[0]%p,P[1])
    def L(P):return add(P,neg(phi(P)))
    def formula(P):
        if P is None or P[0]==0:return None
        x,y=P
        return ((x**3+4)*pow(l*l*x*x,-1,p)%p,y*(x**3-8)*pow(l**3*x**3,-1,p)%p)
    for P in pts:
        assert L(P)==formula(P) and L(P) in pts
        assert L(L(P))==neg(add(add(phi(P),phi(P)),phi(P)))
    assert {P for P in pts if L(P) is None}=={None,(0,1),(0,p-1)}
    assert set(Counter(map(L,pts)).values())=={3}
    for P in pts:
        for Q in pts:assert L(add(P,Q))==add(L(P),L(Q))
    return len(pts),len(pts)**2

if __name__=='__main__':
    symbolic(); a=b=0
    for p in (7,13,19,31,37,43,61,73,97):
        n,k=check(p);a+=n;b+=k;print(p,n,k)
    print('PASS',a,'point checks;',b,'group law pairs; finite field controls only')
