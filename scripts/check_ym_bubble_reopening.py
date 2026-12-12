#!/usr/bin/env python3
"""Standalone numerical matrix controls; not generated Wilson data."""
import numpy as np
from ym_bubble_reopening import BubbleSpace, solve_matrix

def main():
    rng=np.random.default_rng(369); count=0
    for n,m in ((2,3),(4,7),(8,12)):
        for _ in range(8):
            a=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
            b=rng.normal(size=(m,m))+1j*rng.normal(size=(m,m))
            L=a@a.conj().T+np.eye(n);R=b@b.conj().T+np.eye(m)
            B=rng.normal(size=(n,m))+1j*rng.normal(size=(n,m))
            C=rng.normal(size=(n,m))+1j*rng.normal(size=(n,m))
            space=BubbleSpace(max_rank=2)
            for i,src in enumerate((B,2*B,C,B+C,B-C)):
                val,rec=space.evaluate(L,R,src)
                truth=np.vdot(src,solve_matrix(L,R,src)).real
                assert abs(val-truth)<1e-8*max(1,abs(truth));count+=1
                assert rec['residual_after']<=rec['threshold'];count+=1
                assert rec['rank_after']==(1 if i<2 else 2);count+=1
                assert rec['opened']==(i in (0,2));count+=1
                assert not rec['fallback'];count+=1
            for space in (BubbleSpace(max_rank=0),BubbleSpace(max_rank=1)):
                space.evaluate(L,R,B);val,rec=space.evaluate(L,R,C)
                assert rec['fallback'] and rec['residual_after']<=rec['threshold'];count+=1
                assert abs(val-np.vdot(C,solve_matrix(L,R,C)).real)<1e-8;count+=1
    space=BubbleSpace();val,rec=space.evaluate(np.eye(2),np.eye(3),np.zeros((2,3)))
    assert val==0 and rec['rank_after']==0;count+=1
    for L in (np.diag([-1.,2.]),np.array([[1.,1.],[0.,1.]])):
        try:space.evaluate(L,np.eye(3),np.ones((2,3)))
        except ValueError:count+=1
        else:raise AssertionError('invalid stiffness admitted')
    print(f'{count} floating assertions PASS')
if __name__=='__main__':main()
