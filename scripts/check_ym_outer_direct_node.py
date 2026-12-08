#!/usr/bin/env python3
"""Actual dyadic outer-shell direct representation coefficient per Bloch node.
Float64 reference, no directed interval or nonlinear adjoint computation.
"""
from itertools import product
from fractions import Fraction
import numpy as np
from check_ym_orientation_low_rank import node, PLANES, adjacent_direct_reference
from ym_outer_rank45 import outer_rank45


def outer_geometry_reference(L,k,w):
    """Difference on the SAME fine alias carrier; L is cumulative ratio."""
    if not isinstance(L,int) or L<2 or L&(L-1):
        raise ValueError('dyadic cumulative ratio >=2 required')
    k=np.asarray(k,float); w=np.asarray(w,float)
    if k.shape!=(4,) or not np.all(np.isfinite(k)):
        raise ValueError('finite four-vector momentum required')
    k=(k+np.pi)%(2*np.pi)-np.pi
    d,J=node(L,k,w)
    for b in product(range(2),repeat=4):
        p=(k+2*np.pi*np.asarray(b))/2
        a,B=node(L//2,p,w);d-=a;J-=B
    if abs(d.sum()-45)>1e-7 or d.min()<-1e-7:
        raise ArithmeticError('incremental curvature rank/positivity failure')
    if np.linalg.norm(J,2)>22.5+1e-7 or np.max(abs(J.sum(axis=1)))>1e-7:
        raise ArithmeticError('incremental leakage bound failed')
    return d/L**4,J/L**4


def outer_geometry(L,k,w):
    """Fixed-rank receiver; cumulative subtraction kept only as reference."""
    return outer_rank45(L,k,w)


def outer_direct_node(L,k,w,ca=8.,c1=3.,c2=9.,casimir=False):
    """Unmarked p^2 and marked p^2 lambda by external orientation.

    Only plane-constant original face weights; same original Lie metric for
    all Casimir metadata. No replacement of finite node by integrated trace.
    """
    w=np.asarray(w,float)
    if w.shape!=(6,) or not np.all(np.isfinite(w)):
        raise ValueError('six finite plane weights required')
    if not np.all(np.isfinite([ca,c1,c2])) or ca<=0 or c1<0 or c2<c1*c1-1e-12:
        raise ValueError('inconsistent Casimir moments')
    d,J=outer_geometry(L,k,np.ones(6)); pref=(ca-6*c1)/24
    base=pref*d
    mark=pref*(J@w)*(c1 if casimir else 1.)
    if casimir:mark-=.25*(c2-c1*c1)*w*d
    return base,mark


def split_su2_node(total,L,k,mu,nu,w):
    """Subtract whole direct term, not merely -C_R piece; retain other jets."""
    I=PLANES.index(tuple(sorted((mu,nu))))
    base,mark=outer_direct_node(L,k,w)
    if (2,0) not in total or (2,1) not in total:
        raise ValueError('complete marked p^2 coefficients required')
    direct={(2,0):float(base[I]),(2,1):float(mark[I])}
    pure={a:(float(total[a])-v)/8 for a,v in direct.items()}
    return direct,pure


def main():
    # Independent pinned §51 literal first-shell original chart receipts.
    expected=['15/32','46/105','46/105','5/12','839/1680','15/32','15/32','107/240','839/1680','15/32','15/32','107/240','25/48','59/120','59/120','15/32']
    count=0;w=np.eye(6)[0]
    for b,value in zip(product(range(2),repeat=4),expected):
        k=np.pi*np.array(b);d,J=outer_geometry(2,k,np.ones(6))
        assert abs(d[0]-float(Fraction(value)))<1e-12;count+=1
        a,m=outer_direct_node(2,k,w);assert abs(a[0]+5/12*float(Fraction(value)))<1e-12;count+=1
    for L,M in ((2,2),(4,1),(4,2),(8,1)):
        vals=[outer_direct_node(L,2*np.pi*np.array(b)/M,w) for b in product(range(M),repeat=4)]
        a,m=np.mean(vals,axis=0);x,y=adjacent_direct_reference(L,M,w)
        assert np.max(abs(a-x))<1e-12;count+=1
        assert np.max(abs(m-y))<1e-12;count+=1
    k=np.array([.17,.41,.9,1.3]);w0=np.array([1.,1.3,.9,1.1,.8,1.4]);h=1e-5
    for L in (2,4,8):
        d,J=outer_geometry(L,k,w0)
        for j in range(6):
            v=np.eye(6)[j]*h
            a,_=outer_geometry(L,k,w0*np.exp(v));b,_=outer_geometry(L,k,w0*np.exp(-v))
            assert np.max(abs((a-b)/(2*h)-J[:,j]))<1e-7;count+=1
        for j in range(4):
            a,b=outer_geometry(L,k+2*np.pi*np.eye(4)[j],w0)
            assert np.max(abs(a-d))<1e-10 and np.max(abs(b-J))<1e-10;count+=1
    total={(2,0):-.765803677352019,(2,1):.100073555947264}
    direct,pure=split_su2_node(total,4,np.zeros(4),0,1,w)
    assert abs(direct[2,0]+(5/12)*(15/512))<1e-12;count+=1
    assert abs(direct[2,1]+(5/12)*(77/9216))<1e-12;count+=1
    for a in direct:assert abs(total[a]-direct[a]-8*pure[a])<1e-14;count+=1
    print('P88 depth-two central recorded total',total,'direct',direct,'pure adjoint per CA',pure,flush=True)
    print(count,'finite-node floating checks PASS',flush=True)

if __name__=='__main__':main()
