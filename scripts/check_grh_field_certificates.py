"""DASHI certificate generator/replay using SymPy; CompPoly is the Lean receiver.
No kernel receipt or efficient candidate-acquisition claim.
"""
from itertools import product
from math import isqrt
import json
import sympy as S

X = S.Symbol('X')
MODELS = [(1,2,0,1),(1,0,1,1,1),(1,0,0,0,2,1),(1,0,0,0,1,1,1)]

def poly(a,p): return S.Poly.from_list(list(reversed(a)),X,modulus=p)
def coeff(f,p): return [int(c)%p for c in reversed(f.all_coeffs())]
def factors(n): return [i for i in range(2,n+1) if n%i==0 and all(i%j for j in range(2,isqrt(i)+1))]

def chain(f,p,e):
    cur=poly([0,1],p); steps=[]
    for bit in bin(e)[3:]:
        q,cur=(cur*cur).div(f); steps.append([False,coeff(q,p),coeff(cur,p)])
        if bit=='1':
            q,cur=(cur*poly([0,1],p)).div(f); steps.append([True,coeff(q,p),coeff(cur,p)])
    return coeff(cur,p),steps

def build(a,p):
    f=poly(a,p); d=f.degree(); assert d>=2 and a[-1]==1
    rp,trace=chain(f,p,p**d); cs=[]
    if rp!=[0,1]: return None
    for ell in factors(d):
        m=d//ell; r,steps=chain(f,p,p**m); w=poly(r,p)-poly([0,1],p)
        if w.is_zero: return None
        u,v,g=S.gcdex(f,w)
        if not g.is_one: return None
        cs.append([m,steps,r,coeff(w,p),coeff(u,p),coeff(v,p)])
    return [list(a),trace,cs]

def replay(cert,p):
    a,trace,cs=cert; d=len(a)-1; f=poly(a,p); assert [c[0] for c in cs]==[d//ell for ell in factors(d)]
    def run(steps,expected,e):
        cur=poly([0,1],p); n=1
        for mx,q,r in steps:
            lhs=cur*poly([0,1],p) if mx else cur*cur
            n=n+1 if mx else 2*n
            cur=poly(r,p); assert lhs==poly(q,p)*f+cur and cur.degree()<d
        assert coeff(cur,p)==expected and n==e
    run(trace,[0,1],p**d)
    for m,steps,r,w,u,v in cs:
        run(steps,r,p**m)
        assert poly(r,p)==poly(w,p)+poly([0,1],p)
        assert poly(u,p)*f+poly(v,p)*poly(w,p)==poly([1],p)

def first_model(p,d,cap):
    for i,a in enumerate(product(range(p),repeat=d)):
        if i>=cap: return None
        c=build((*a,1),p)
        if c is not None: return c
    return None

def main():
    data=[build(a,3) for a in MODELS]; assert all(data)
    for c in data: replay(c,3)
    assert build((2,1,0,1),3) is None
    f=poly(MODELS[0],3)*poly((2,2,0,1),3)
    assert build(tuple(coeff(f,3)),3) is None
    count=0
    for p,limit in [(2,6),(3,5),(5,3)]:
        for d in range(2,limit+1):
            for a in product(range(p),repeat=d):
                a=(*a,1); c=build(a,p)
                # independent oracle: enumerate all monic factors of degree <= d/2
                f=poly(a,p)
                expected=not any(f.rem(poly((*b,1),p)).is_zero for k in range(1,d//2+1) for b in product(range(p),repeat=k))
                assert (c is not None)==expected
                if c is not None: replay(c,p)
                count+=1
    assert first_model(3,3,0) is None
    c=first_model(3,3,27); assert c is not None; replay(c,3)
    print(f'PASS candidates={count} selected=4 controls=4')
    print(json.dumps(data,separators=(',',':')))
if __name__=='__main__': main()
