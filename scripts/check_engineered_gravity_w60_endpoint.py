#!/usr/bin/env python3
"""Numerical W51 outer endpoint audit; not a validated interior trajectory."""
import numpy as np
import check_engineered_gravity_w51_tower as base


def run(n):
    old=base.solve_bvp; saved=[]
    def capture(*a,**k):
        s=old(*a,**k); saved.append(s); return s
    base.solve_bvp=capture
    try: info=base.solve(n,L=50.,tol=1e-8,order=64,eps=2.5e-6)
    finally: base.solve_bvp=old
    s,=saved; q,qp,m,nu=s.sol(1.)[4:]; q*=.001; qp*=.001
    W=np.exp(nu)/np.sqrt(1-2*m/50)
    w=info['w']
    def mass(q): return np.exp(-q/np.sqrt(6))*np.sqrt(1-w+w/(1+np.expm1(base.alpha*q)/.1)**2)
    gap=np.exp(nu)*mass(q)-mass(.001)
    assert 0<=q<=1.5e-9 and 5e-5<=m<=9e-5 and .9995<=W<=1.0005 and gap>0
    print(n,'q',q,'qprime',qp,'m',m,'W',W,'gap',gap,'Robin',qp+.22*q,'q0',info['qcenter'],flush=True)

if __name__=='__main__':
    for n in (3,4): run(n)
    print('PASS: sampled endpoints in vacuum contraction data box; not exact matching')
