#!/usr/bin/env python3
"""Finite affine history windows: exact shared-variable join, count, reopen."""
from itertools import product
import numpy as np


def solve(A,b,n):
    A=np.asarray(A,dtype=np.int64).reshape(len(b),n)%3
    M=np.column_stack((A,np.asarray(b,dtype=np.int64)%3)); piv=[]
    for j in range(n):
        k=next((k for k in range(len(piv),len(M)) if M[k,j]),None)
        if k is None: continue
        i=len(piv); M[[i,k]]=M[[k,i]]; M[i]=M[i]*M[i,j]%3
        v=M[:,j].copy(); v[i]=0; M=(M-v[:,None]*M[i])%3; piv.append(j)
    if np.any(M[len(piv):,-1]): return None
    x=np.zeros(n,dtype=np.int64); x[piv]=M[:len(piv),-1]
    free=[j for j in range(n) if j not in piv]; B=np.zeros((len(free),n),dtype=np.int64)
    for i,j in enumerate(free):
        B[i,j]=1; B[i,piv]=-M[:len(piv),j]%3
    return x,B


def window(keys,A,b):
    assert len(set(keys))==len(keys)
    return tuple(keys), np.asarray(A,dtype=np.int64).reshape(len(b),len(keys)),np.asarray(b,dtype=np.int64)


def join(L,R):
    lk,A,a=L; rk,B,b=R; shared=[k for k in lk if k in rk]
    l=solve(A,a,len(lk)); r=solve(B,b,len(rk))
    if l is None or r is None:return 0,None
    x,U=l; y,V=r; li=[lk.index(k) for k in shared]; ri=[rk.index(k) for k in shared]
    # Coefficient pair system retains exactly the actual shared variables.
    D=np.column_stack((U[:,li].T,-V[:,ri].T)); t=(y[ri]-x[li])%3
    fibre=solve(D,t,len(U)+len(V))
    if fibre is None:return 0,None
    q,F=fibre; left=(x+q[:len(U)]@U)%3; right=(y+q[len(U):]@V)%3
    assert np.array_equal(left[li],right[ri])
    assert np.array_equal(A@left%3,a%3) and np.array_equal(B@right%3,b%3)
    return 3**len(F),dict(zip(lk,left))|dict(zip(rk,right))


def explicit(L,R):
    lk,A,a=L; rk,B,b=R; keys=tuple(dict.fromkeys(lk+rk)); out=[]
    for v in product(range(3),repeat=len(keys)):
        d=dict(zip(keys,v)); x=np.array([d[k] for k in lk]); y=np.array([d[k] for k in rk])
        if np.array_equal(A@x%3,a%3) and np.array_equal(B@y%3,b%3):out.append(d)
    return out


def phase_window(start,end,guards):
    keys=[('x',t) for t in range(start,end+1)]+[('u',t) for t in range(start,end)]
    rows=[]; rhs=[]
    for t in range(start,end):
        row=np.zeros(len(keys),dtype=np.int64)
        row[keys.index(('x',t+1))]=1;row[keys.index(('x',t))]=-1;row[keys.index(('u',t))]=-1
        rows.append(row);rhs.append(0)
    for k,v in guards.items():
        if k in keys:
            row=np.zeros(len(keys),dtype=np.int64);row[keys.index(k)]=1;rows.append(row);rhs.append(v)
    return window(keys,rows,rhs)


def main():
    rng=np.random.default_rng(369); checks=positive=empty=0
    for _ in range(720):
        lk=('a','b','c');rk=('b','c','d')
        A=rng.integers(0,3,(int(rng.integers(0,5)),3)); B=rng.integers(0,3,(int(rng.integers(0,5)),3))
        a=rng.integers(0,3,len(A));b=rng.integers(0,3,len(B));L=window(lk,A,a);R=window(rk,B,b)
        count,w=join(L,R); ref=explicit(L,R)
        assert count==len(ref) and (w is not None)==bool(ref)
        if w is not None: assert w in ref;positive+=1
        else:empty+=1
        checks+=1
    # Same terminal phase, incompatible actual overlapping history.
    L=phase_window(0,2,{('x',0):0,('x',1):1,('x',2):0})
    R=phase_window(1,3,{('x',1):2,('x',2):0,('x',3):1})
    assert join(L,R)==(0,None)
    # Endpoint-only projection would see the same phase 0 at t=2.
    R=phase_window(1,3,{('x',1):1,('x',2):0,('x',3):1})
    assert join(L,R)[0]==1
    # 96 chronological steps, two overlapping windows. A common time
    # coordinate is one variable, not two independently sampled histories.
    L=phase_window(0,64,{('x',0):0});R=phase_window(32,96,{('x',96):0})
    count,w=join(L,R); assert count==3**95
    assert all((w[('x',t)]+w[('u',t)])%3==w[('x',t+1)] for t in range(96))
    # A changed constraint on an actual shared time cuts one dimension.
    R=phase_window(32,96,{('x',96):0,('x',48):2})
    smaller,w=join(L,R);assert smaller==3**94 and w[('x',48)]==2
    print('PASS',checks,'small joins;',positive,'positive;',empty,'empty; incompatible overlap rejected')
    print('PASS 96-step history:',count,'histories;',smaller,'after shared constraint; witness replay')


if __name__=='__main__':main()
