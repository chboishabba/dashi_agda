#!/usr/bin/env python3
"""Actual first-shell directed grid, conjugate orbits and resumable shards.
Reuse the pinned Laurent source and rational-root/binary64 ball owner.
The finite grid is not the integral: merge adds the separately paid winding.
"""
import argparse, hashlib, json, math
from fractions import Fraction as Q
from pathlib import Path
import numpy as np
import check_ym_verified_loop_grid as core
import check_ym_corrected_loop_budget as assembler

SOURCE = 'bfd4e182f2b923b9b371454cea36f0b988ddffff8e038eac0f0807136bc36eb3'
VERSION = 1

def digest(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def owners(): return [digest(__file__), digest(core.__file__), digest(assembler.__file__)]

def variational_loop(h,h1,h2,b0,b1,b2,c2):
    """Pointwise bubble/tadpole variational objective, quadratic residual error."""
    hs,bs=[h,h1,h2],[b0,b1,b2]
    up,norm,add,mul,adj,tr,eta=core.up,core.norm,core.add,core.mul,core.adj,core.tr,core.eta
    p0=np.linalg.inv(h[0]); p1=-p0@h1[0]@p0
    p2=p0@h1[0]@p0@h1[0]@p0-p0@h2[0]@p0
    ps=[(p,0.) for p in (p0,p1,p2)]; p=ps[0]; d=p0.shape[-1]
    r=add((np.eye(d),0.),mul(h,p),-1)
    r0=up(norm(r[0])+r[1]); assert r0<1,'inverse residual not contractive'
    g=up(norm(p0)/(1-r0)) # local bound, no assumed spectral floor needed
    rel=[]
    for a in hs[1:]:
        v=mul(a,p);rel.append(up((norm(v[0])+v[1])/(1-r0)))
    L=add(p,mul(adj(p),r)); tad,te=tr(L,c2)
    te=up(te+d*g*(norm(c2[0])+c2[1])*r0*r0)
    def sum_balls(seq):
        out=seq[0]
        for v in seq[1:]:out=add(out,v)
        return out
    # Numerical solutions are proposals, not trusted inverse jets.
    X=[(p0@sum((bs[i][0]@ps[j-i][0] for i in range(j+1))),0.) for j in range(3)]
    R=[add(bs[j],mul(h,sum_balls([mul(X[i],hs[j-i]) for i in range(j+1)])),-1) for j in range(3)]
    # Variational coefficient = Re <X,B+R>_2, with R=B-AX.
    vals=[tr(adj(X[j]),add(bs[2-j],R[2-j])) for j in range(3)]
    b=sum(v for v,e in vals); be=sum(e for v,e in vals)
    size=sum(float(np.abs(v).max()) for v,e in vals)+float(np.abs(tad).max())
    e=[up((math.isqrt(d-1)+1)*g*(norm(v[0])+v[1])) for v in R]
    rem=up((e[1]+rel[0]*e[0])**2+2*e[0]*e[2]+rel[1]*e[0]**2)
    return (tad-b)/2+33/64,up((te+be+rem)/2+eta(12)*(1+size))

def bounds(M,index,count):
    assert M>0 and 0<=index<count<=M**4
    return M**4*index//count,M**4*(index+1)//count

def orbit(M,lo,hi):
    n=np.arange(lo,hi,dtype=np.int64)
    k=np.array(np.unravel_index(n,(M,)*4)).T
    rev=((-k)%M)@np.array([M**3,M**2,M,1],dtype=np.int64)
    keep=n<=rev
    return k[keep],np.where(n[keep]==rev[keep],1,2)

def coverage(M,lo,hi):
    reps=mass=0
    for j in range(lo,hi,65536):
        _,w=orbit(M,j,min(j+65536,hi));reps+=len(w);mass+=int(w.sum())
    return reps,mass

def write_atomic(path,s):
    tmp=path.with_suffix(path.suffix+'.tmp');tmp.write_text(json.dumps(s,indent=2)+'\n');tmp.replace(path)

def run(checkpoint,output,M,index,count,batch,max_batches):
    raw=Path(checkpoint).read_bytes();sha=hashlib.sha256(raw).hexdigest();assert sha==SOURCE
    assert batch>0 and max_batches>=0
    first,last=bounds(M,index,count);path=Path(output)
    key=dict(version=VERSION,source=sha,owners=owners(),M=M,index=index,count=count,first=first,last=last)
    s=json.loads(path.read_text()) if path.exists() else dict(key,next=first,reps=0,mass=0,sum='0',radius='0')
    assert all(s[k]==v for k,v in key.items()) and first<=s['next']<=last
    assert (s['reps'],s['mass'])==coverage(M,first,s['next'])
    total,err=Q(s['sum']),Q(s['radius']);assert err>=0
    pol=core.source(json.loads(raw));z=core.roots(M);done=0
    for lo in range(s['next'],last,batch):
        hi=min(lo+batch,last);idx,w=orbit(M,lo,hi)
        if len(w):
            v,e=variational_loop(*(p(idx,z) for p in pol))
            total+=sum((int(a)*Q(float(b)) for a,b in zip(w,v)),Q(0));err+=int(w.sum())*Q(e)
        s.update(next=hi,reps=s['reps']+len(w),mass=s['mass']+int(w.sum()),sum=str(total),radius=str(err));write_atomic(path,s)
        done+=1
        if max_batches and done>=max_batches:break
    print('shard',index,'raw progress',s['next'],'/',last,'represented mass',s['mass'],flush=True)

def merge_rows(rows):
    assert rows
    a=rows[0]; M,count=a['M'],a['count']; assert a['source']==SOURCE and a['version']==VERSION
    assert len(rows)==count and {s['index'] for s in rows}==set(range(count))
    total=err=Q(0);mass=reps=0
    for s in rows:
        assert all(s[k]==a[k] for k in ('version','source','owners','M','count'))
        first,last=bounds(M,s['index'],count)
        assert (s['first'],s['last'],s['next'])==(first,last,last)
        assert (s['reps'],s['mass'])==coverage(M,first,last)
        v,e=Q(s['sum']),Q(s['radius']);assert e>=0
        total+=v;err+=e;mass+=s['mass'];reps+=s['reps']
    fixed=math.gcd(M,2)**4
    assert mass==M**4 and reps==(M**4+fixed)//2
    lo,hi=(total-err)/mass,(total+err)/mass
    return M,lo,hi,reps

def merge(paths):
    rows=[json.loads(Path(p).read_text()) for p in paths];assert all(r['owners']==owners() for r in rows)
    M,lo,hi,reps=merge_rows(rows)
    print('directed finite grid',M,reps,str(lo),str(hi),float(lo),float(hi),flush=True)
    if M==2:assert lo<=-Q(1486855541,10160640000)<=hi
    if M==48:
        w=Q(3573,10**6);lo-=w;hi+=w
        print('first-shell CT interval',str(lo),str(hi),'bracket negative',hi<-Q(25,128),'adjoint incl direct positive',lo>-Q(45,128),flush=True)

def selftest():
    import sympy as S
    I=S.I; H=S.Matrix([[3,1+I],[1-I,4]]);H1=S.Matrix([[1,I],[-I,0]]);H2=S.Matrix([[0,1],[1,1]])
    B=[S.Matrix([[1,I],[2,1]]),S.Matrix([[I,2],[0,1]]),S.Matrix([[1,1],[I,0]])];C=S.Matrix([[2,I],[-I,-1]])
    def ball(m):return np.array(m.tolist(),dtype=complex)[None,:,:],0.
    v,e=variational_loop(*map(ball,[H,H1,H2,*B,C]));assert abs(Q(float(v[0]))-Q(1397,8000))<=Q(e)
    checks=1
    for M in range(1,9):
        for count in range(1,min(M**4,17)+1):
            rows=[]
            for i in range(count):
                first,last=bounds(M,i,count);r,m=coverage(M,first,last)
                rows.append(dict(version=VERSION,source=SOURCE,owners=['fixture'],M=M,count=count,index=i,first=first,last=last,next=last,reps=r,mass=m,sum=str(m),radius='0'))
            assert merge_rows(rows)[1:3]==(1,1);checks+=1
            if count>1:
                try:merge_rows(rows[:-1]);raise RuntimeError('missing shard admitted')
                except AssertionError:checks+=1
    print('PASS',checks,'variational comparator/orbit/merge assertions',float(v[0]),e)

if __name__=='__main__':
    p=argparse.ArgumentParser();sub=p.add_subparsers(dest='cmd',required=True)
    r=sub.add_parser('run');r.add_argument('checkpoint');r.add_argument('output');r.add_argument('--M',type=int,default=48);r.add_argument('--index',type=int,default=0);r.add_argument('--count',type=int,default=1);r.add_argument('--batch',type=int,default=32);r.add_argument('--max-batches',type=int,default=0)
    m=sub.add_parser('merge');m.add_argument('receipts',nargs='+');sub.add_parser('selftest');a=p.parse_args()
    if a.cmd=='run':run(a.checkpoint,a.output,a.M,a.index,a.count,a.batch,a.max_batches)
    elif a.cmd=='merge':merge(a.receipts)
    else:selftest()
