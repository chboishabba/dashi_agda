"""TG95 exact conditionalization and mixed-log-score controls, not a gap test."""
from fractions import Fraction as F
from itertools import product
from random import Random


def main():
    rng = Random(9501)
    states = list(product(range(2), repeat=4))
    x = [v[:2] for v in states]
    y = [v[2:] for v in states]
    r = [(v[0], v[2]) for v in states]
    n = len(states)
    count = 0
    def norm(v): return sum(map(abs, v))
    def marg(v, labels, k): return sum(v[i] for i in range(n) if labels[i] == k)
    def conditional(v, dv, labels, k):
        m, dm = marg(v, labels, k), marg(dv, labels, k)
        q = [v[i]/m if labels[i] == k else F(0) for i in range(n)]
        dq = [(dv[i]-q[i]*dm)/m if labels[i] == k else F(0) for i in range(n)]
        return q, dq
    def ev(v, h): return sum(a*b for a,b in zip(v,h))
    def cov(v, f, g): return ev(v, [a*b for a,b in zip(f,g)])-ev(v,f)*ev(v,g)
    def dcov(v,dv,f,g):
        return ev(dv,[a*b for a,b in zip(f,g)])-ev(dv,f)*ev(v,g)-ev(v,f)*ev(dv,g)
    def cum(v,f,g,h):
        return ev(v,[(a-ev(v,f))*(b-ev(v,g))*(c-ev(v,h)) for a,b,c in zip(f,g,h)])
    for trial in range(160):
        # Include very unbalanced marginals and small deviations from product.
        wx = {k:rng.randrange(1,20) for k in set(x)}
        wy = {k:rng.randrange(1,20) for k in set(y)}
        w = [wx[a]*wy[b]*(1000+rng.randrange(0,3) if trial%2 else rng.randrange(1,20)) for a,b in zip(x,y)]
        nu = [F(a,sum(w)) for a in w]
        A = [F(rng.randrange(-7,8)) for i in range(n)]; M = max(map(abs,A))
        dnu = [p*(a-ev(nu,A)) for p,a in zip(nu,A)]
        pi = [marg(nu,x,a)*marg(nu,y,b) for a,b in zip(x,y)]
        dpi = [marg(dnu,x,a)*marg(nu,y,b)+marg(nu,x,a)*marg(dnu,y,b) for a,b in zip(x,y)]
        eps0 = norm([a-b for a,b in zip(nu,pi)])
        eps1 = norm([a-b for a,b in zip(dnu,dpi)])
        fx = {k:F(rng.randrange(-5,6)) for k in set(x)}
        gy = {k:F(rng.randrange(-5,6)) for k in set(y)}
        f,g = [fx[k] for k in x],[gy[k] for k in y]
        B = max(map(abs,f))*max(map(abs,g))
        d0=d1=c0=c1=F(0); actual=F(0)
        for k in sorted(set(r)):
            q,dq = conditional(nu,dnu,r,k)
            z,dz = conditional(pi,dpi,r,k)
            m,dm = marg(nu,r,k),marg(dnu,r,k)
            assert sum(q)==sum(z)==1 and sum(dq)==sum(dz)==0; count+=1
            assert norm(dz)<=8*M; count+=1
            assert cov(z,f,g)==dcov(z,dz,f,g)==0; count+=1
            assert dcov(q,dq,f,g)==cum(q,f,g,A); count+=1
            d0+=m*norm([a-b for a,b in zip(q,z)])
            d1+=m*norm([a-b for a,b in zip(dq,dz)])
            c0+=m*abs(cov(q,f,g)); c1+=m*abs(dcov(q,dq,f,g))
            actual+=dm*cov(q,f,g)+m*dcov(q,dq,f,g)
        assert d0<=2*eps0; count+=1
        assert d1<=2*eps1+12*M*eps0; count+=1
        assert c0<=6*B*eps0; count+=1
        assert c1<=B*(6*eps1+68*M*eps0); count+=1
        assert abs(actual)<=B*(6*eps1+80*M*eps0); count+=1
        # Verify the mixed boundary log-score formula by exact differentiation
        # of an unnormalized weight's partial derivatives, at one base point.
        h=[F(rng.randrange(-4,5)) for i in range(n)]
        k=[F(rng.randrange(-4,5)) for i in range(n)]
        j=[F(rng.randrange(-4,5)) for i in range(n)]
        ae=[F(rng.randrange(-4,5)) for i in range(n)]
        af=[F(rng.randrange(-4,5)) for i in range(n)]
        aef=[F(rng.randrange(-4,5)) for i in range(n)]
        ze,zf,zt=ev(nu,h),ev(nu,k),ev(nu,A)
        zef=ev(nu,[a+b*c for a,b,c in zip(j,h,k)])
        zet=ev(nu,[a+b*c for a,b,c in zip(ae,h,A)])
        zft=ev(nu,[a+b*c for a,b,c in zip(af,k,A)])
        zeft=ev(nu,[a+b*c+d*e+f0*g0+i0*j0*k0 for a,b,c,d,e,f0,g0,i0,j0,k0 in zip(aef,j,A,ae,k,af,h,h,k,A)])
        direct=zeft-zef*zt-zet*zf-zft*ze+2*ze*zf*zt
        expanded=ev(nu,aef)+cov(nu,j,A)+cov(nu,ae,k)+cov(nu,h,af)+cum(nu,h,k,A)
        assert direct==expanded; count+=1
    # A shared neutral variable keeps correlation after exact private splitting.
    for n in range(2,50):
        e=F(1,n)
        # Two-state transfer eigenvalue 1-2e; physical contrast ratio -> 0.
        lam=1-2*e
        if lam>0:
            assert (1-lam)**2/lam==4*e*e/(1-2*e); count+=1
    # Conditional independence does not remove a shared neutral carrier.
    for k in range(3,51):
        e=F(1,k)
        # C is uniform ±1; each mark independently flips C with probability e.
        vals=list(product((-1,1),repeat=3))
        p=[F(1,2)*(1-e if a==c else e)*(1-e if b==c else e) for c,a,b in vals]
        f=[a for c,a,b in vals]; g=[b for c,a,b in vals]
        assert ev(p,f)==ev(p,g)==0; count+=1
        assert cov(p,f,g)==(1-2*e)**2; count+=1
        for c0 in (-1,1):
            q=[2*w if c==c0 else F(0) for w,(c,a,b) in zip(p,vals)]
            assert cov(q,f,g)==0; count+=1
    print(f'{count} exact rational controls PASS')

if __name__=='__main__': main()
