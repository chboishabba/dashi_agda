"""Exact finite controls for projected powers and the return resolvent.
Not a proof-kernel, physical-source or infinite-dimensional test.
"""
from fractions import Fraction as F
from itertools import product
from random import Random
import json


def mat(r,c,fun): return tuple(tuple(fun(i,j) for j in range(c)) for i in range(r))
def eye(n): return mat(n,n,lambda i,j:F(i==j))
def zero(r,c): return mat(r,c,lambda i,j:F(0))
def add(a,b): return mat(len(a),len(a[0]),lambda i,j:a[i][j]+b[i][j])
def neg(a): return mat(len(a),len(a[0]),lambda i,j:-a[i][j])
def sub(a,b): return add(a,neg(b))
def mul(a,b): return mat(len(a),len(b[0]),lambda i,j:sum((a[i][k]*b[k][j] for k in range(len(b))),F(0)))
def tr(a): return tuple(zip(*a))
def scale(s,a): return mat(len(a),len(a[0]),lambda i,j:s*a[i][j])
def frob2(a): return sum((x*x for row in a for x in row),F(0))
def block(a,r0,r1,c0,c1): return tuple(tuple(row[c0:c1]) for row in a[r0:r1])
def inverse(a):
    n=len(a); rows=[list(x)+list(y) for x,y in zip(a,eye(n))]
    for k in range(n):
        i=next(i for i in range(k,n) if rows[i][k]); rows[i],rows[k]=rows[k],rows[i]
        v=rows[k][k]; rows[k]=[x/v for x in rows[k]]
        for i in range(n):
            if i!=k:
                v=rows[i][k]; rows[i]=[x-v*y for x,y in zip(rows[i],rows[k])]
    return tuple(tuple(row[n:]) for row in rows)
def check_bound(e,bound2):
    # Retained dimension is 1 or 2. Exact PSD test of bound² I-E*E.
    n=len(e[0]); m=sub(scale(bound2,eye(n)),mul(tr(e),e))
    assert all(m[i][i]>=0 for i in range(n))
    if n==2: assert m[0][0]*m[1][1]-m[0][1]*m[1][0]>=0

def check(t,r,steps,do_resolvent,counts):
    n=len(t); s=n-r
    # ||T||_2 <= sqrt(||T||_1 ||T||_infty) <=1.
    assert max(sum(map(abs,row)) for row in t)<=1
    assert max(sum(map(abs,row)) for row in tr(t))<=1
    a=block(t,0,r,0,r); b=block(t,r,n,0,r)
    c=block(t,0,r,r,n); d=block(t,r,n,r,n)
    bb=frob2(b); cc=frob2(c)
    full=eye(n); ap=eye(r); previous_x=eye(r); previous_y=zero(s,r)
    ys=[previous_y]; xs=[previous_x]; dp=[eye(s)]; aa=[eye(r)]
    for k in range(1,steps+1):
        full=mul(t,full); ap=mul(a,ap); dp.append(mul(d,dp[-1])); aa.append(ap)
        x=block(full,0,r,0,r); y=block(full,r,n,0,r)
        assert x==add(mul(a,previous_x),mul(c,previous_y))
        assert y==add(mul(b,previous_x),mul(d,previous_y)); counts['recurrences']+=2
        yy=zero(s,r)
        for j in range(k): yy=add(yy,mul(dp[k-1-j],mul(b,xs[j])))
        assert y==yy; counts['exit_identities']+=1
        ee=zero(r,r)
        for i in range(k): ee=add(ee,mul(aa[k-1-i],mul(c,ys[i])))
        err=sub(x,ap); assert err==ee; counts['return_identities']+=1
        check_bound(err,F((k*(k-1)//2)**2)*bb*cc); counts['return_bounds']+=1
        # exit bound operator, retained dimension one or two
        check_bound(y,F(k*k)*bb); counts['exit_bounds']+=1
        if k==2: assert err==mul(c,b); counts['quadratic_defects']+=1
        xs.append(x);ys.append(y);previous_x=x;previous_y=y
    if do_resolvent:
        for z in (F(-1,2),F(1,4),F(1,2),F(3,4)):
            x=block(inverse(sub(eye(n),scale(z,t))),0,r,0,r)
            schur=sub(sub(eye(r),scale(z,a)),scale(z*z,mul(c,mul(inverse(sub(eye(s),scale(z,d))),b))))
            assert x==inverse(schur); counts['schur_resolvents']+=1
            e=sub(x,inverse(sub(eye(r),scale(z,a))))
            check_bound(e,bb*cc*abs(z)**4/(1-abs(z))**6); counts['resolvent_bounds']+=1
    counts['operators']+=1


def campaign():
    counts=dict.fromkeys(['operators','recurrences','exit_identities','return_identities','return_bounds','exit_bounds','quadratic_defects','schur_resolvents','resolvent_bounds'],0)
    for ix,vals in enumerate(product(range(-2,3),repeat=4)):
        t=mat(2,2,lambda i,j:F(vals[2*i+j],4))
        check(t,1,8,ix%25==0,counts)
    rng=Random(369)
    for ix in range(128):
        n=3 if ix<64 else 4; r=1+ix%2
        t=mat(n,n,lambda i,j:F(rng.randrange(-3,4),3*n))
        check(t,r,6,ix%4==0,counts)
    # Invariant range and invariant kernel are different one-way conditions.
    lower=((F(0),F(0)),(F(1),F(0)))
    upper=tr(lower)
    # Both have exact retained powers, but only upper preserves the retained range.
    for t in (lower,upper): check(t,1,6,True,counts)
    # The swap has an invisible one-step retained output but full two-step return.
    swap=((F(0),F(1)),(F(1),F(0)))
    assert mul(swap,swap)==eye(2) and swap[0][0]==0
    check(swap,1,6,True,counts)
    counts['directional_negative_controls']=3
    return counts

if __name__=='__main__': print(json.dumps(campaign(),sort_keys=True))
