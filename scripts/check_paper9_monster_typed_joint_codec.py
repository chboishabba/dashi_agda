#!/usr/bin/env python3
"""Typed full-state Hecke codec; exact arithmetic, not native moduli recognition."""
from dataclasses import dataclass, replace
from itertools import combinations
import random
import json
import sympy as S
from check_paper9_monster_joint_observation import OGG, supersingular, roots, smith, smith_normal_decomp

LEVELS=(2,3,5,7)
DEFAULT=(2,3,5)

@dataclass(frozen=True)
class Observation:
    prime: int
    coordinates: tuple
    mass: int
    levels: tuple
    images: tuple

class Refusal(ValueError):
    pass

class Fibre:
    def __init__(self,p):
        self.p=p; ss=supersingular(p); assert all(b==0 for a,b in ss)
        self.js=tuple(sorted(a for a,b in ss)); self.n=len(self.js); n=self.n
        self.T={l:S.Matrix([roots(p,l,x,self.js) for x in self.js]).T for l in LEVELS if l!=p} if n>1 else {}
        self.B=S.eye(n)[:,1:]
        for i in range(n-1): self.B[0,i]=-1
        self.A={l:(t*self.B)[1:,:] for l,t in self.T.items()}
        self.d={l:t[1:,0] for l,t in self.T.items()}
        self.families={}
        for k in range(1,len(self.T)+1):
            for ls in combinations(self.T,k):
                O=S.Matrix.vstack(*(self.A[l] for l in ls))
                if smith(O)!=[1]*(n-1): continue
                D,U,V=smith_normal_decomp(O,domain=S.ZZ)
                assert U*O*V==D and abs(U.det())==abs(V.det())==1
                L=V*S.diag(*(1/D[i,i] for i in range(n-1)))*U[:n-1,:]
                assert all(x.q==1 for x in L) and L*O==S.eye(n-1)
                P=O*L; assert P*P==P
                self.families[ls]=(O,L)
        if n>1: assert DEFAULT in self.families
        self.minimum=min(self.families,key=lambda ls:(len(ls),ls)) if n>1 else ()

    def encode(self,coordinates,levels=None):
        x=tuple(coordinates)
        if len(x)!=self.n or any(type(v)!=int for v in x): raise Refusal('coordinate shape')
        ls=self.minimum if levels is None else levels
        if (self.n>1 and ls not in self.families) or (self.n==1 and ls!=()): raise Refusal('unsupported observation family')
        return Observation(self.p,self.js,sum(x),ls,tuple(tuple(map(int,self.T[l]*S.Matrix(x))) for l in ls))

    def decode(self,o):
        if o.prime!=self.p or o.coordinates!=self.js: raise Refusal('prime or coordinate mismatch')
        if type(o.mass)!=int: raise Refusal('invalid mass')
        if self.n==1:
            if o.levels or o.images: raise Refusal('unexpected residual observation')
            return (o.mass,)
        if o.levels not in self.families or len(o.images)!=len(o.levels): raise Refusal('unsupported observation family')
        ys=[]
        for l,y in zip(o.levels,o.images):
            if len(y)!=self.n or any(type(v)!=int for v in y): raise Refusal('image shape')
            if sum(y)!=(l+1)*o.mass: raise Refusal('mass equation')
            ys.append(S.Matrix(y[1:])-self.d[l]*o.mass)
        O,L=self.families[o.levels]; y=S.Matrix.vstack(*ys); r=L*y
        if O*r!=y: raise Refusal('outside joint image')
        x=(o.mass-sum(r),*r)
        assert all(v.q==1 for v in x)
        return tuple(map(int,x))


def main():
    rng=random.Random(369); fs=[Fibre(p) for p in OGG]; basis=random_checks=refusals=0
    for f in fs:
        for i in range(f.n):
            for sign in (-1,1):
                x=tuple(sign if j==i else 0 for j in range(f.n))
                assert f.decode(f.encode(x))==x; basis+=1
        for _ in range(100):
            x=tuple(rng.randrange(-10**12,10**12) for _ in f.js)
            assert f.decode(f.encode(x))==x; random_checks+=1
            if f.n>1: assert f.decode(f.encode(x,DEFAULT))==x; random_checks+=1
        o=f.encode((0,)*f.n)
        bad=[replace(o,prime=-1),replace(o,coordinates=()),replace(o,mass='0')]
        if f.n>1:
            bad.append(replace(o,mass=1))
            # A primitive stacked image may still have positive codimension.
            ls=DEFAULT; z=f.encode((0,)*f.n,ls); O,L=f.families[ls]
            for i in range(O.rows):
                e=S.eye(O.rows)[:,i]
                if O*L*e!=e:
                    rows=[list(y) for y in z.images]; block,k=divmod(i,f.n-1)
                    rows[block][k+1]+=1; rows[block][0]-=1
                    bad.append(replace(z,images=tuple(tuple(y) for y in rows))); break
        for b in bad:
            try: f.decode(b)
            except Refusal: refusals+=1
            else: raise AssertionError('corrupt observation accepted')
    assert sum(f.n for f in fs)==42
    print(json.dumps(dict(coordinates=42,strata=15,basis=basis,random=random_checks,refusals=refusals,
                          minimal_families={f.p:f.minimum for f in fs},
                          left_inverses={f.p:{str(ls):L.tolist() for ls,(O,L) in f.families.items()} for f in fs}),default=int))
    print('PASS',basis,random_checks,refusals)

if __name__=='__main__': main()
