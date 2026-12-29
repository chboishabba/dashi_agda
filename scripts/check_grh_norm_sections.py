"""Restricted cyclic norm solver by global sections, not a witness search.
Inputs: odd prime q | N, prime p>q, primitive zeta, monic squarefree F,G
coprime, residue roots R^q=G mod F and S^q=F mod G. G nonconstant.
No general residue-root producer or arbitrary valuation support here.
"""
from check_grh_field_acquisition import trim, mul, divrem, gcd, mpow, rref
from sympy.polys.domains import GF


def kernel(rows,p,n):
    rows,piv=rref(rows,p,n); out=[]
    for j in range(n):
        if j not in piv:
            v=[0]*n;v[j]=1
            for i,k in enumerate(piv):v[k]=-rows[i][j]%p
            out.append(v)
    return out


def solve(rows,y,zero,one):
    n=len(rows[0]); a=[list(r)+[t] for r,t in zip(rows,y)]; piv=[]
    for j in range(n):
        k=next((k for k in range(len(piv),len(a)) if a[k][j]!=zero),None)
        if k is None:continue
        i=len(piv);a[i],a[k]=a[k],a[i];u=a[i][j];a[i]=[v/u for v in a[i]]
        for k in range(len(a)):
            if k!=i and a[k][j]!=zero:
                u=a[k][j];a[k]=[v-u*w for v,w in zip(a[k],a[i])]
        piv.append(j)
    if any(any(r[:n])==False and r[n]!=zero for r in a):raise ValueError('inconsistent')
    x=[zero]*n
    for i,j in enumerate(piv):x[j]=a[i][-1]
    return x


def dot(a,b,p):return sum(x*y for x,y in zip(a,b))%p

def addv(a,b,p):return [(x+y)%p for x,y in zip(a,b)]

def combine(vs,c,p):return [dot(row,c,p) for row in zip(*vs)]

def series_mul(a,b,p,L):return (mul(a,b,p)+[0]*L)[:L]

def series_root(f,q,p,L):
    s=[1];inv=pow(q,-1,p)
    for i in range(1,L):
        v=[1]
        for _ in range(q):v=series_mul(v,s,p,L)
        s.append(((f[i] if i<len(f) else 0)-v[i])*inv%p)
    return s

def series_inv(f,p,L):
    inv=pow(f[0],-1,p);s=[inv]
    for i in range(1,L):s.append(-inv*sum(f[j]*s[i-j] for j in range(1,min(i+1,len(f))))%p)
    return s


def norm_sections(p,q,zeta,F,G,R,S):
    N,D=len(F)-1,len(G)-1; assert N%q==0 and N>0 and D>0 and p>q and q%2
    assert F[-1]==G[-1]==1 and gcd(F,G,p)==[1]
    for H in (F,G):assert gcd(H,trim([i*H[i] for i in range(1,len(H))],p),p)==[1]
    assert pow(zeta,q,p)==1 and zeta!=1
    assert mpow(R,q,F,p)==divrem(G,F,p)[1] and mpow(S,q,G,p)==divrem(F,G,p)[1]
    H=mul(F,G,p);L=D+1; Sinf=series_root(F[::-1],q,p,L)
    cols=[]; finite=[]; infinity=[]
    for a in range(q):
      for b in range(q):
        den=mul(F if a else [1],G if b else [1],p)
        co,rem=divrem(H,den,p);assert not rem
        for k in range(len(den)-a*N//q):
          cols.append((a,b,k,den)); fin=[]; inf=[0]*((D+1)*q*q)
          P=[0]*k+co
          for ram,M,root in ((True,F,R),(False,G,S)):
            d=len(M)-1; v=[0]*(q*q*d)
            for j in range(q):
              if ram:
                if j+a>=q:continue
                i=j+a; w=mpow(root,b,M,p); scalar=pow(zeta,j*b,p)
              else:
                if j+b>=q:continue
                i=j+b;w=mpow(root,a,M,p);scalar=pow(zeta,-i*a,p)
              r=divrem(mul(P,[scalar*x for x in w],p),M,p)[1]
              v[(i*q+j)*d:(i*q+j+1)*d]=r+[0]*(d-len(r))
            fin+=v
          for j in range(q):
            i=(j+b)%q; wrap=int(j+b>=q)
            e=len(den)-1-k-a*N//q-wrap*D
            if e>0:continue
            v=series_inv(den[::-1],p,L)
            for _ in range(a):v=series_mul(v,Sinf,p,L)
            if wrap:v=series_mul(v,G[::-1],p,L)
            scalar=pow(zeta,-i*a,p)
            for h in range(-e+1):inf[(D+e+h)*q*q+i*q+j]=scalar*v[h]%p
          finite.append(fin);infinity.append(inf)
    # The degree restriction includes equality, not just strict inequality.
    constraints=[list(r) for r in zip(*[a+b[:-q*q] for a,b in zip(finite,infinity)])]
    basis=kernel(constraints,p,len(cols));ev=[combine([r[-q*q:] for r in infinity],v,p) for v in basis]
    _,piv=rref([list(r) for r in zip(*ev)],p,len(ev));B=[ev[i] for i in piv]; lifts=[basis[i] for i in piv]
    assert B
    gram=[[sum(a[i*q+j]*b[j*q+i] for i in range(q) for j in range(q))%p for b in B] for a in B]
    rad=[combine(B,v,p) for v in kernel(gram,p,len(B))]
    U=kernel([r[i*q:(i+1)*q] for r in rad for i in range(q)],p,q);assert U
    v=U[0];j=next(i for i,x in enumerate(v) if x);w=[0]*q;w[j]=pow(v[j],-1,p)
    idem=[x*y%p for x in v for y in w]
    # Use field RREF for the lift.
    rows,piv=rref([list(row)+[t] for row,t in zip(zip(*B),idem)],p,len(B))
    assert all(not any(r[:-1]) and r[-1]==0 for r in rows[len(B):]) and len(piv)==len(B)
    c=combine(lifts,[r[-1] for r in rows[:len(B)]],p)
    K=GF(p).frac_field('x');x=K.gens[0];zero=K.zero;one=K.one
    def pol(a):return sum((K(t)*x**i for i,t in enumerate(a)),zero)
    Fk,Gk=pol(F),pol(G);z=K(zeta)
    def unit(a,b):v=[zero]*(q*q);v[a*q+b]=one;return v
    def prod(u,v):
        out=[zero]*(q*q)
        for a in range(q):
          for b in range(q):
            if not u[a*q+b]:continue
            for i in range(q):
              for j in range(q):
                if v[i*q+j]:out[((a+i)%q)*q+(b+j)%q]+=u[a*q+b]*v[i*q+j]*z**(b*i)*Fk**((a+i)//q)*Gk**((b+j)//q)
        return out
    section=[zero]*(q*q)
    for (a,b,k,den),t in zip(cols,c):section[a*q+b]+=K(t)*x**k/pol(den)
    e=unit(0,0)
    for _ in range(q):e=prod(e,section)
    assert all(not (v-w) for v,w in zip(prod(e,e),e)) and not (e[0]*K(q)-one)
    target=prod(unit(0,1),e);matrix=[prod(unit(a,0),e) for a in range(q)]
    h=solve(list(zip(*matrix)),target,zero,one)
    assert all(not (sum((v*t for v,t in zip(row,h)),zero)-y) for row,y in zip(zip(*matrix),target))
    # Independent norm multiplication in the commutative Kummer subfield.
    norm=unit(0,0)
    for j in range(q):norm=prod(norm,[h[a]*z**(j*a) if b==0 else zero for a in range(q) for b in range(q)])
    assert not (norm[0]-Gk) and not any(norm[1:])
    return h,(len(cols),len(basis),len(B))


def main():
    from itertools import combinations
    count=0
    for p,q in ((7,3),(13,3),(19,3),(31,5)):
      z=next(a for a in range(2,p) if pow(a,q,p)==1)
      for roots in list(combinations(range(p),q))[:(1 if q==5 else 6)]:
        F=[1]
        for a in roots:F=mul(F,[-a,1],p)
        for c in (1,2):
          G=F[:];G[0]=(G[0]-pow(c,q,p))%p
          if gcd(G,trim([i*G[i] for i in range(1,len(G))],p),p)!=[1]:continue
          h,stats=norm_sections(p,q,z,F,G,[-c%p],[c]);count+=1
          print('norm',p,q,stats,flush=True)
    # Vary residue roots by component. A known solution is NOT an input.
    # F has three roots 0,1,2; use interpolation for a nonconstant twist.
    p,q,z=7,3,2;F=[0,2,4,1];G=[6,2,4,1]
    R=[6,4,3]  # values at 0,1,2: -1, -1*z, -1*z^2
    # compute the interpolation explicitly to avoid relying on a fixture typo
    from check_grh_field_acquisition import sub
    R=[]
    for i in range(3):
        b=[1];den=1
        for j in range(3):
            if j!=i:b=mul(b,[-j,1],p);den=den*(i-j)%p
        R=sub(R,[x*pow(z,i,p)*pow(den,-1,p)%p for x in b],p)
    if gcd(G,trim([i*G[i] for i in range(1,len(G))],p),p)==[1]:
        _,stats=norm_sections(p,q,z,F,G,R,[1]);print('twisted',stats,flush=True);count+=1
    print('PASS norms=',count,sep='')
if __name__=='__main__':main()
