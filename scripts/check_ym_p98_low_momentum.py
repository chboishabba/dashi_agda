"""Literal P.98 skeleton: exact affine curvature sector and finite-wave controls.
No Wilson sampling, full averaged-shell integration or mass-gap certification.
"""
from itertools import combinations, product
from collections import Counter
import sympy as s
import numpy as np
from check_ym_p98_cycle_quantum_stiffness import exact

PAIRS=list(combinations(range(4),2))
STAR=[(i,j) for i,j in combinations(range(8),2) if i//2!=j//2]
SIG=(1,-1)

def star_flux():
    return s.Matrix([[SIG[i%2]*SIG[j%2] if (i//2,j//2)==p else 0 for p in PAIRS] for i,j in STAR])


def shift(x,i,N):
    y=list(x);y[i]=(y[i]+1)%N;return tuple(y)


def root(x,b):return all(v%b==0 for v in x)


def selected(x,i,b):return all(v%b==0 for j,v in enumerate(x) if j!=i)


def owner(x,i,b,N):
    if root(x,b):return ('star',x,2*i)
    y=shift(x,i,N)
    if root(y,b):return ('star',y,2*i+1)
    return ('single',(x,i),0)


def incidence(b):
    N=3*b;cnt=Counter(); components={}; checks=0
    for x in product(range(N),repeat=4):
        for i,j in PAIRS:
            es=[(x,i,1),(shift(x,i,N),j,1),(shift(x,j,N),i,-1),(x,j,-1)]
            picked=[(owner(y,k,b,N),c) for y,k,c in es if selected(y,k,b)]
            if not picked:cnt['untouched',i,j]+=1;continue
            assert len(picked) in (1,2);checks+=1
            (kind,key,a),c=picked[0];cnt[kind,i,j]+=1
            if kind=='star':
                assert len(picked)==2;checks+=1
                (kind2,key2,z),d=picked[1];assert kind2==kind and key2==key;checks+=1
                if a>z:a,z,c,d=z,a,d,c
                assert (a,z) in STAR and (a//2,z//2)==(i,j);checks+=1
                orient=SIG[a%2]*SIG[z%2]
                assert c*SIG[a%2]==orient and d*SIG[z%2]==-orient;checks+=1
                row=(a,z)
            else:
                assert len(picked)==1;checks+=1
                # Oriented singleton row, signed original face curl.
                row=(i,j,c)
            components.setdefault((kind,key),Counter())[row]+=1
    nr=3**4
    for kind,key in components:
        rows=components[kind,key]
        if kind=='star':assert rows==Counter(STAR)
        else:
            _,i=key
            assert rows==Counter((min(i,j),max(i,j),sgn) for j in range(4) if j!=i for sgn in (-1,1))
        checks+=1
    assert sum(k[0]=='star' for k in components)==nr;checks+=1
    assert sum(k[0]=='single' for k in components)==4*(b-2)*nr;checks+=1
    for i,j in PAIRS:
        assert cnt['star',i,j]==4*nr;checks+=1
        assert cnt['single',i,j]==4*(b-2)*nr;checks+=1
        assert cnt['untouched',i,j]+cnt['star',i,j]+cnt['single',i,j]==N**4;checks+=1
        density=(s.Rational(71,144)*cnt['star',i,j]+s.Rational(1,4)*cnt['single',i,j])/N**4
        assert density==(s.Integer(b)-s.Rational(1,36))/b**4;checks+=1
    print('b',b,'side',N,'stars',nr,'singletons',4*(b-2)*nr,'per-face shift', (s.Integer(b)-s.Rational(1,36))/b**4,'checks',checks,flush=True)
    return checks


def waves(P,C):
    P=np.asarray(P,float);C=np.asarray(C,float);T=np.asarray(star_flux(),float)
    A=T@T.T/4; rng=np.random.default_rng(369);checks=0;worst=0.
    for _ in range(24):
        direction=rng.normal(size=4);direction/=np.linalg.norm(direction)
        pol=rng.normal(size=4)+1j*rng.normal(size=4)
        for scale in (.2,.1,.05,.025):
            k=scale*direction;hk=2*np.sin(k/2)
            f=np.array([1j*(hk[i]*pol[j]-hk[j]*pol[i]) for i,j in PAIRS]);norm=np.vdot(f,f).real
            v=np.array([SIG[i%2]*SIG[j%2]*f[PAIRS.index((i//2,j//2))]*np.exp(.5j*(SIG[i%2]*k[i//2]+SIG[j%2]*k[j//2])) for i,j in STAR])
            aa=T@np.array([np.cos(k[i]/2)*np.cos(k[j]/2)*z for z,(i,j) in zip(f,PAIRS)])
            assert np.linalg.norm(A@v-aa)<1e-12;checks+=1
            assert np.linalg.norm(A@P@v-aa)<1e-12;checks+=1
            star=np.vdot(v,C@v).real
            assert star>=71/144*np.vdot(aa,aa).real-1e-12;checks+=1
            # All C eigenvalues at most 71/144 and ||v||²=4||f||².
            assert star<=4*71/144*norm+1e-12;checks+=1
            assert 4*71/144*norm-star<=71/144*np.dot(k,k)*norm+1e-12;checks+=1
            ss=0.
            for i in range(4):
                vv=np.array([sgn*(f[PAIRS.index(tuple(sorted((i,j))))] if i<j else -f[PAIRS.index((j,i))])*np.exp(.5j*sgn*k[j]) for j in range(4) if j!=i for sgn in (-1,1)])
                ss+=.25*(np.vdot(vv,vv).real-abs(vv.sum())**2/6)
            assert ss<=norm+1e-12;checks+=1
            assert norm-ss<=.25*np.dot(k,k)*norm+1e-12;checks+=1
            for b in (2,3,4,8):
                dens=(star+(b-2)*ss)/b**4; flat=(b-1/36)/b**4
                assert 0<=flat*norm-dens+1e-12;checks+=1
                assert flat*norm-dens<=((71/144)+(b-2)/4)/b**4*np.dot(k,k)*norm+1e-12;checks+=1
                worst=max(worst,(flat*norm-dens)/(flat*norm))
    print('finite-wave checks',checks,'max sampled relative dispersion correction',worst,flush=True);return checks


if __name__=='__main__':
    B,G,P,C=exact(8,STAR,{s.Rational(15,32):3,s.Rational(71,144):6,s.Rational(23,48):8,s.Integer(0):7})
    T=star_flux();assert B.T*T==s.zeros(8,6);assert T.T*T==4*s.eye(6);assert P*T==T;assert C*T==s.Rational(71,144)*T
    print('PASS 5 inherited exact graph assertions and 4 exact affine matrix identities')
    n=9+sum(incidence(b) for b in (2,3,4))+waves(P,C)
    print('PASS total counted assertions',n)
