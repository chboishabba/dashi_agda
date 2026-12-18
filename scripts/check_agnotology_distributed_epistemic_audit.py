#!/usr/bin/env python3
"""Synthetic distributed epistemic audit controls, not empirical or Agda acceptance."""
from itertools import product

def main():
    W = list(product((0,1), repeat=4))
    a = lambda w: (w[0],w[2])
    b = lambda w: (w[1],w[3])
    q = lambda w: w[2]
    r = lambda w: w[3]
    assert any(a(x)==a(y) and x[1]!=y[1] for x,y in product(W,repeat=2))
    assert any(b(x)==b(y) and q(x)!=q(y) for x,y in product(W,repeat=2))
    assert all((a(x),b(x))!=(a(y),b(y)) or (q(x),r(x))==(q(y),r(y))
               for x,y in product(W,repeat=2))
    obs = list(product((0,1),repeat=4))
    dec = list(product((0,1),repeat=2))
    n = 0
    for o,p,f,g in product(obs,obs,dec,dec):
        Q=tuple(f[i] for i in o); R=tuple(g[i] for i in p)
        assert all((o[i],p[i])!=(o[j],p[j]) or (Q[i],R[i])==(Q[j],R[j])
                   for i,j in product(range(4),repeat=2))
        n+=1
    n2=ncut=0
    for feasible,ctl in product(product((0,1),repeat=3),product((0,1),repeat=6)):
        routes=[i for i in range(3) if feasible[i]]
        if not routes:
            continue
        independent=all(any(not ctl[3*a+i] for i in routes) for a in range(2))
        common=any(all(ctl[3*a+i] for i in routes) for a in range(2))
        assert common == (not independent)
        n2+=1; ncut+=common
    assert (n,n2,ncut)==(4096,448,243)
    print(f"PASS: {len(W)} audit states; {n} joined decoder configurations; "
          f"{n2} nonempty feasibility/control configurations; {ncut} common cuts")

if __name__ == "__main__":
    main()
