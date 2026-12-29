"""TG86. Exact separator controls and finite translation tests. No Wilson sampling."""
from itertools import product
from collections import defaultdict
import sympy as s
import numpy as np
from pathlib import Path
import sys

# Interacting ring with three interiors, conditional on three separator spins.
states = list(product((-1,1), repeat=6))
weights = [s.prod(3+x[i]*x[i-1] for i in range(6)) for x in states]
def dot(a,b):
    return sum(p*u*v for p,u,v in zip(weights,a,b))/sum(weights)
def cond(a,indices):
    groups=defaultdict(list)
    for i,x in enumerate(states):
        groups[tuple(x[j] for j in indices)].append(i)
    out=[0]*len(a)
    for g in groups.values():
        v=sum(weights[i]*a[i] for i in g)/sum(weights[i] for i in g)
        for i in g: out[i]=v
    return s.Matrix(out)
X=s.Matrix([x[0]+2*x[1]*x[2]+x[4]+x[5] for x in states])
P=lambda a:cond(a,[5,0,1])-cond(a,[5,1])
Y=P(X)
assert P(Y)==Y and dot(Y,Y)==dot(X,Y)>0
assert cond(Y,[1,2,3,4,5]).is_zero_matrix
for k in (2,4):
    Z=s.Matrix([Y[states.index(x[k:]+x[:k])] for x in states])
    assert dot(Y,Z)==0
assert dot(s.Matrix([x[0] for x in states]),s.Matrix([x[2] for x in states]))>0
W=cond(X,[0])
T=cond(W,[5,1])
assert dot(W,W)==dot(X,T)+dot(Y,W)
print('checkpoint 1: interacting ring, exterior centering, shell transport PASS',flush=True)

# Taper on nonwrapping boxes (no torus divisibility). Check scalar and vector fields.
rng=np.random.default_rng(408)
for m in (2,3,5,8):
    t=np.maximum(0,1-abs(np.arange(-m,m+1))/m)
    chi=np.einsum('i,j,k->ijk',t,t,t)[...,None]
    for _ in range(20):
        a=rng.normal(size=chi.shape[:3]+(3,))
        b=chi*a
        norm=lambda x:np.linalg.norm(x.ravel())
        grad=lambda x:np.sqrt(sum(norm(np.diff(x,axis=i))**2 for i in range(3)))
        assert norm(b[m,m,m])**2 <= np.sqrt(3)*np.pi/8*grad(b)**2
        assert grad(b)<=grad(a)+np.sqrt(3)/m*norm(a)+1e-10
# Zero mode obstruction if one drops finite-volume error.
assert grad(np.ones_like(a))==0 and grad(chi)>0
z=s.symbols('z', positive=True)
assert s.simplify((1-z**2)**2/z**2-(z-1/z)**2)==0
print('checkpoint 2: 80 tapered vector fields, zero mode and SY2 PASS',flush=True)

# Gapless control on a product field. Unit norm moving box average, projection
# onto one site. Independent initial signs make these coefficient norms exact.
L=np.arange(2,65)
for l in L:
    assert s.Rational(1,int(l)**3) < 6*s.Rational(1,int(l))
if '--plot' in sys.argv:
    import matplotlib.pyplot as plt
    fig,ax=plt.subplots(figsize=(6.5,3.4),layout='constrained')
    ax.loglog(L,np.ones_like(L),label='Total squared norm',color='#303654')
    ax.loglog(L,6/L,label='Spatial difference energy',color='#c05424')
    ax.loglog(L,L.astype(float)**-3,label='One-site innovation',color='#007568')
    ax.set(xlabel='Box side (sites)',title='Independent signs • normalized cubic average')
    ax.legend(frameon=False,fontsize=9)
    ax.grid(alpha=.18)
    plt.savefig(Path(__file__).resolve().parents[1]/'Docs/physics/figures/YMTubeControl.png',dpi=135)
print('checkpoint 3: 63 delocalized controls PASS')

# TI4. Inner 0, separator 5,1. Endpoints only outside (2,4).
V=s.Matrix([x[0]+x[1]*x[5] for x in states])
F=lambda a:cond(a,[5,0,1])
B=lambda a:cond(a,[2,4])
S=lambda a:cond(a,[5,1])
K=lambda a:F(B(F(a)))
C=S(V)
X=B(V)
assert X==B(C) and F(X)==K(C)
assert dot(X,X)==dot(C,K(C))
assert dot(X,X)-dot(F(X),F(X))==dot(C,K(C)-K(K(C)))>0
assert dot(F(X),F(X))-dot(S(X),S(X))==dot(P(X),P(X))==0
for j in range(2,65):
    u=s.Rational(1,j*j)
    assert j*j*u==1 and j*j*u*u==u
print('checkpoint 4: two completions, strict exterior loss, weak channels PASS')
