"""Independent exact replay of the native binomial/Bezout family induction.
No derivative, polynomial gcd or cyclotomic oracle in witness construction.
"""
from fractions import Fraction as Q
from check_shor_native_general_cyclotomic import add,scale,mul,divide,build
from sympy import Poly,QQ,Symbol,cyclotomic_poly

ONE=[Q(1)]
ZERO=[]

def neg(a):return scale(a,-1)
def shift(a,k):return a+[Q(0)]*k if a else []
def binomial(n):return [Q(1)]+[Q(0)]*(n-1)+[Q(-1)] if n else []
def product(ps):
    out=ONE
    for p in reversed(ps):out=mul(p,out)
    return out

def bezout(p,q,u,v):return add(mul(p,u),mul(q,v))

def geometric(d,k):
    G,H=ZERO,ZERO
    for j in range(k):
        G=add(ONE,shift(G,d))
        H=add([Q(j)],shift(H,d))
    assert G==add([Q(k)],mul(binomial(d),H))
    assert mul(binomial(d),G)==binomial(d*k)
    return G,H

def common(d,e):
    # Same subtractive exponent induction and transported polynomial relation.
    assert d>0 and e>0
    if d==e:return d,1,1,ONE,ZERO
    if d>e:
        g,b,a,v,u=common(e,d)
        return g,a,b,u,v
    r=e-d;g,a,b,u,v=common(d,r)
    return g,a,a+b,add(u,neg(shift(v,r))),v

def multiply_apart(p,q,r,u,v,s,t):
    # (p*u+r*v)(q*s+r*t)=1.
    a=mul(u,s);b=add(add(mul(mul(p,u),t),mul(mul(q,s),v)),mul(mul(r,v),t))
    assert bezout(mul(p,q),r,a,b)==ONE
    return a,b

def product_divides(f,ds,table,individual,apart):
    if not ds:return ONE,f
    d,*tail=ds;p=table[d];a=individual[d]
    q,b=product_divides(f,tail,table,individual,apart)
    # Construct apartness of p from the actual trailing product.
    r=ONE;u,v=ONE,ZERO  # r*u+p*v=1
    for j in reversed(tail):
        s,t=apart(j,d)
        u,v=multiply_apart(table[j],r,p,s,t,u,v)
        r=mul(table[j],r)
    assert r==q and bezout(q,p,u,v)==ONE
    # p*v+q*u=1; f=p*a=q*b; product quotient v*b+u*a.
    c=add(mul(v,b),mul(u,a));pq=mul(p,q)
    assert mul(pq,c)==f
    return pq,c

def construct(limit):
    table={};prior={};pairs={};counts={'common':0,'geom':0,'apart':0,'product':0,'monic':0}
    def apart(d,e):
        if d<e:return pairs[d,e]
        v,u=pairs[e,d];return u,v
    for n in range(1,limit+1):
        f=binomial(n);ds=[d for d in reversed(table) if n%d==0]
        individual={}
        for d in ds:
            G,_=geometric(d,n//d);counts['geom']+=1
            individual[d]=mul(prior[d],G)
            assert mul(table[d],individual[d])==f
        P,phi=product_divides(f,ds,table,individual,apart);counts['product']+=1
        assert phi and phi[0]==1;counts['monic']+=1
        # Independently run the original sequential monic consumer.
        q=f
        for d in ds:
            q,r=divide(table[d],q);assert not r and q and q[0]==1
            counts['monic']+=1
        assert q==phi and P==product([table[d] for d in ds])
        for d,p in table.items():
            g,a,b,u,v=common(d,n);assert g*a==d and g*b==n and g<=d<n
            assert bezout(binomial(d),f,u,v)==binomial(g);counts['common']+=1
            G,H=geometric(g,b);counts['geom']+=1
            R=product([table[j] for j in ds if g%j!=0])
            assert product([table[j] for j in ds if g%j==0])==binomial(g)
            assert P==mul(binomial(g),R) and G==mul(phi,R)
            l=scale(H,-Q(1,b));r=scale(R,Q(1,b))
            assert bezout(binomial(g),phi,l,r)==ONE
            U=mul(mul(prior[d],u),l);V=add(mul(mul(P,v),l),r)
            assert bezout(p,phi,U,V)==ONE
            pairs[d,n]=U,V;counts['apart']+=1
        table[n]=phi;prior[n]=P
        if n%8==0:print('constructed',n,'orders',flush=True)
    return table,counts

def main():
    limit=32;table,counts=construct(limit)
    assert table==build(limit)
    x=Symbol('x')
    for n,p in table.items():assert p==[Q(c) for c in Poly(cyclotomic_poly(n,x),x,domain=QQ).all_coeffs()]
    print('PASS',counts,';',limit,'original-build and independent cyclotomic matches',flush=True)
if __name__=='__main__':main()
