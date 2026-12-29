"""Exact one-variable F3 proof-degree boundary; Johl Brown / DASHI.
PC3 rule convention: PEqualNP ProofComplexityPC3.lean at 4db4bf95.
"""
from itertools import product
import sympy as s

x=s.symbols("x")
P=lambda e:s.Poly(e,x,modulus=3)
f=P(x*x+1)
g=P(x**3-x)
def strict_closure(cap):
    # Fixed point over finite coefficient space, no quotient reduction.
    def key(p):
        return tuple(int(p.nth(i))%3 for i in range(cap+1))
    def poly(k):
        return P(sum(a*x**i for i,a in enumerate(k)))
    S={key(P(0))}
    for p in [f,g]:
        if p.degree()<=cap:S.add(key(p))
    while True:
        old=set(S)
        for a in old:
            p=poly(a)
            for c in range(3):S.add(key(c*p))
            q=P(x)*p
            if q.is_zero or q.degree()<=cap:S.add(key(q))
            for b in old:S.add(key(p+poly(b)))
        if S==old:return S
def main():
    assert [int(f.eval(a))%3 for a in range(3)]==[1,2,2]
    S2=strict_closure(2)
    S3=strict_closure(3)
    assert S2=={(a,0,a) for a in range(3)}
    assert (1,0,0,0) in S3
    # Reduced multiplication silently uses degree-three field axiom.
    h=(P(x)*f).rem(g)
    assert h==P(2*x)
    assert (P(x)*P(2)*h).rem(g)==P(x*x)
    assert f-P(x*x)==P(1)
    print({"strict_cap2_lines":len(S2),"strict_cap3_lines":len(S3),
           "cap2_refutation":False,"cap3_refutation":True,
           "reduced_cap2_refutation":True,"status":"PASS"})
if __name__=="__main__":main()
