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


class WindowFactor:
    """One local solve; project independent boundary directions with source rows."""
    def __init__(self,W):
        self.keys,self.A,self.b=W
        self.solution=solve(self.A,self.b,len(self.keys))
        self.views={}

    def view(self,shared):
        if shared in self.views:return self.views[shared]
        x,U=self.solution; cols=[self.keys.index(k) for k in shared]
        rows=[]; chosen=[]
        for i,v in enumerate(U[:,cols]):
            r=v.copy()
            for p,w in rows:r=(r-r[p]*w)%3
            hits=np.flatnonzero(r)
            if len(hits):
                p=int(hits[0]);rows.append((p,r*r[p]%3));rows.sort(key=lambda x:x[0]);chosen.append(i)
        B=U[chosen]; view=(x[cols],B[:,cols],B,len(U)-len(B))
        self.views[shared]=view;return view


def factor_join(L,R):
    if L.solution is None or R.solution is None:return 0,None,0
    shared=tuple(k for k in L.keys if k in R.keys)
    a,P,U,k=L.view(shared);b,Q,V,l=R.view(shared)
    m,n=len(P),len(Q)
    fibre=solve(np.column_stack((P.T,-Q.T)),(b-a)%3,m+n)
    if fibre is None:return 0,None,m+n
    z,F=fibre;x=(L.solution[0]+z[:m]@U)%3;y=(R.solution[0]+z[m:]@V)%3
    assert all(x[L.keys.index(t)]==y[R.keys.index(t)] for t in shared)
    assert np.array_equal(L.A@x%3,L.b%3) and np.array_equal(R.A@y%3,R.b%3)
    return 3**(len(F)+k+l),dict(zip(L.keys,x))|dict(zip(R.keys,y)),m+n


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
        fc,fw,_=factor_join(WindowFactor(L),WindowFactor(R))
        assert fc==count and (fw is None if not ref else fw in ref)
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
    left=WindowFactor(L); right=WindowFactor(R)
    fc,fw,columns=factor_join(left,right);assert fc==count and columns==66
    assert all((fw[('x',t)]+fw[('u',t)])%3==fw[('x',t+1)] for t in range(96))
    oldview=next(iter(left.views.values()))
    assert all((w[('x',t)]+w[('u',t)])%3==w[('x',t+1)] for t in range(96))
    # A changed constraint on an actual shared time cuts one dimension.
    R=phase_window(32,96,{('x',96):0,('x',48):2})
    smaller,w=join(L,R);assert smaller==3**94 and w[('x',48)]==2
    fc,fw,updated_columns=factor_join(left,WindowFactor(R))
    assert fc==smaller and updated_columns==65 and fw[('x',48)]==2
    assert next(iter(left.views.values())) is oldview
    assert all((fw[('x',t)]+fw[('u',t)])%3==fw[('x',t+1)] for t in range(96))
    print('PASS factor-only boundary columns:',columns,'then',updated_columns,'; left factor reused')
    print('PASS',checks,'small joins;',positive,'positive;',empty,'empty; incompatible overlap rejected')
    print('PASS 96-step history:',count,'histories;',smaller,'after shared constraint; witness replay')


if __name__=='__main__':main()
