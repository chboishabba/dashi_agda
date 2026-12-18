#!/usr/bin/env python3
"""W52 local KK collision kinematics and pure-circle tree reference; no induced spectrum."""
import numpy as np
from scipy.integrate import simpson
from numpy.polynomial.legendre import leggauss
import check_engineered_gravity_w51_tower as base

eta=np.diag([1.,-1.,-1.,-1.,-1.]); signs=np.diag(eta)
I=np.eye(2); O=np.zeros((2,2)); pauli=[np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.diag([1,-1])]
g0=np.diag([1,1,-1,-1]).astype(complex)
g=[g0]+[np.block([[O,s],[-s,O]]) for s in pauli]
g.append(1j*(1j*g[0]@g[1]@g[2]@g[3])); g=np.array(g)
for a in range(5):
    for b in range(5):
        assert np.max(abs(g[a]@g[b]+g[b]@g[a]-2*eta[a,b]*np.eye(4)))<1e-12

def slash(p): return np.einsum('a,aij->ij',eta@p,g)
def dot(p,q): return p@eta@q

def vertex(p,k):
    v=p+k
    return (g[:,None,:,:]*v[None,:,None,None]+g[None,:,:,:]*v[:,None,None,None])/4

def adj(A): return g0@A.conj().swapaxes(-1,-2)@g0

def spin_tensor(p,k,beta):
    # sum over two incoming and two outgoing positive-energy spin states
    V=vertex(p,k).reshape(25,4,4)
    A=slash(k)+beta*np.eye(4); B=slash(p)+beta*np.eye(4)
    return np.einsum('ij,ajk,kl,bli->ab',A,V,B,adj(V))

# de Donder projector on conserved 5D stress, indices lowered in flattened basis
metric=np.einsum('ac,bd->abcd',eta,eta)
proj=((metric+metric.transpose(0,1,3,2))/2-np.einsum('ab,cd->abcd',eta,eta)/3).reshape(25,25)

def amp(n,k,beta,pi=0.,ct=.2):
    # distinguishable fermion species, direct t channel only, units R0=1
    E=np.sqrt(n*n+beta*beta+pi*pi); pf=np.sqrt(E*E-k*k-beta*beta)
    p=np.array([E,0,0,pi,n]); q=np.array([E,0,0,-pi,-n]); P=np.array([E,pf*np.sqrt(1-ct*ct),0,pf*ct,k]); Q=p+q-P
    for a in (p,q,P,Q): assert abs(dot(a,a)-beta*beta)<1e-10
    T=p-P; t=dot(T,T); assert t<0
    # on-shell Ward identities: contracted vertex between spin projectors
    for a,b in ((p,P),(q,Q)):
        v=vertex(a,b); V=np.einsum('a,abij->bij',eta@(a-b),v)
        assert np.max(abs((slash(b)+beta*np.eye(4))@V@(slash(a)+beta*np.eye(4))))<1e-9
    L=spin_tensor(p,P,beta); R=spin_tensor(q,Q,beta)
    # |M|^2 spin averaged after factoring (Mbulk R0)^-4
    z=np.einsum('ab,cd,ac,bd->',proj,proj,L,R)/(4*t*t)
    assert abs(z.imag)<1e-8*max(1,z.real) and z.real>0
    return float(z.real),float(pf),float(E),float(t)

def background(n):
    old=base.solve_bvp; saved=[]
    def capture(*a,**kw):
        s=old(*a,**kw); saved.append(s); return s
    base.solve_bvp=capture
    try: info=base.solve(n,L=50.,tol=1e-8,order=64,eps=5e-6)
    finally: base.solve_bvp=old
    sol,=saved; r=np.linspace(5e-6,1,3001); y=sol.sol((r-5e-6)/(1-5e-6))[:4]
    f=.1; qe=.001; q=y[0]*qe; b=1+np.expm1(base.alpha*q)/f; A=np.exp(-q/np.sqrt(6))
    N=np.exp(y[3]-sol.sol(1.)[7]); F=1-2*y[2]/r
    ref=np.hypot(n,base.beta); mass=A*np.hypot(n/b,base.beta)/ref
    ec=np.exp(-qe/np.sqrt(6))*np.hypot(n/(1+np.expm1(base.alpha*qe)/f),base.beta)/ref
    Ne=np.exp(y[3]); local=ec/Ne; pmax=np.sqrt(np.maximum((local-mass)*(local+mass),0))
    x,w=leggauss(64); x=(x+1)/2; w=w/2; p=pmax[:,None]*x; en=np.sqrt(mass[:,None]**2+p*p)
    dist=info['C']*Ne[:,None]*np.maximum((pmax[:,None]**2-p*p)/(local[:,None]+en),0)
    num=np.sum(4*np.pi*pmax[:,None]*w*p*p*dist,axis=1)
    print('background',n,'occupation',info['occupation6'],'peak num',max(num),'central q',q[0],flush=True)
    for k in range(n):
        escape=N*mass*ref/np.hypot(k,base.beta)
        assert np.min(escape)>1
        print('mode',n,'to',k,'minimum finite-outer escape-energy ratio',np.min(escape),flush=True)
    # Same-sign redistribution: threshold per-particle ordinary momentum in local COM.
    gap=(np.hypot((n-1)/b,base.beta)+np.hypot((n+1)/b,base.beta))/2
    threshold=A/ref*np.sqrt(np.maximum(gap**2-(np.hypot(n/b,base.beta))**2,0))
    support=(pmax>threshold)&(r<1)
    assert np.any(support)
    print('same-sign threshold central',threshold[0],'pmax central',pmax[0],flush=True)
    # Actual population average requires collision kernel, not just peak density.
    # Pure-circle zero-ordinary-momentum kernel normalization used only as comparator.
    return info,max(num)

if __name__=='__main__':
    for n in (3,4):
        info,density=background(n)
        for k in range(n):
            a,p,E,t=amp(n,k,base.beta); b,*_=amp(n,k,base.beta,ct=-.7)
            assert abs(a-b)<1e-10*a
            coeff=a*p/(32*np.pi*E**3)
            print('pure-circle distinct-flavor tree threshold',n,k,'spin avg coeff',a,'t5',t,'sigma_v coeff',coeff,flush=True)
    print('PASS: Clifford/Ward identities, nonzero tree exchange, open channels, background escape/threshold diagnostics')
