"""Original SU2 one-link continuous Haar integrals and exact lattice incidence.
Frozen exterior only; no full lattice equilibrium or eigenfunction claim.
"""
from itertools import product, combinations
import numpy as np
from scipy.integrate import quad
from scipy.special import ive
from math import sqrt, sin, cos

counts = [0, 0]
def check(ok, kind=0):
    assert ok
    counts[kind] += 1

def moments(t):
    # Integrate the S3 radial density in a coordinate stable at large t.
    scale = max(1., t)
    upper = min(2*scale, 80.)
    def weight(u):
        d = u/scale
        return sqrt(max(0., d*(2-d)))*np.exp(-t*d)
    def raw(fun):
        return quad(lambda u: weight(u)*fun(u), 0, upper,
                    epsabs=2e-13, epsrel=2e-11, limit=200)[0]
    Z = raw(lambda u: 1.)
    mean = raw(lambda u: u)/Z
    def E(fun): return raw(fun)/Z
    def x0(u): return -(u-mean)/scale
    def transverse(u):
        d=u/scale
        return d*(2-d)/3
    m=1-mean/scale
    vp=E(lambda u:x0(u)**2)
    vt=E(transverse)
    a=-E(lambda u:x0(u)**3)
    b=-E(lambda u:x0(u)*transverse(u))
    return m,vp,vt,a,b,E,x0,transverse

def fibres():
    for t in (.05,.2,1,3,10,30,100,300,1000,3000,10000):
        m,p,r,a,b,E,x0,trans=moments(t)
        check(a>0 and b>0,1)
        check(abs(m-ive(2,t)/ive(1,t))<1e-9,1)
        check(abs(r-m/t)<1e-9,1)
        for mu,v0,v1,w0,w1 in product((0.,.7),(-1.,.4),(-.8,1.2),(-.5,1.1),(-1.,.6)):
            expected=2*mu*(w0*p*v0+w1*r*v1)-w0*(a*v0*v0+b*v1*v1)-2*b*v0*w1*v1
            direct=E(lambda u:w0*x0(u)*((mu+v0*x0(u))**2+v1*v1*trans(u))+2*w1*v1*(mu+v0*x0(u))*trans(u))
            check(abs(expected-direct)<2e-10,1)
    for beta in (100.,300.,1000.,3000.,10000.):
        delta=1/sqrt(beta); theta=3/sqrt(beta)
        w=np.array([4*cos(delta),0.]); z=w+2*np.array([cos(theta),sin(theta)])
        n=z/np.linalg.norm(z); nperp=np.array([-n[1],n[0]])
        t=beta*np.linalg.norm(z); _,_,_,a,b,E,x0,trans=moments(t)
        w0=w@n; w1=w@nperp
        Q=-np.array([[w0*a,w1*b],[w1*b,w0*b]])
        eig,vec=np.linalg.eigh(Q)
        check(eig[0]<0<eig[1],1)
        check(w1*w1/(w0*w0)>a/b,1)
        for k in (0,1):
            v0,v1=vec[:,k]
            direct=E(lambda u:w0*x0(u)*((v0*x0(u))**2+v1*v1*trans(u))+2*w1*v1*v0*x0(u)*trans(u))
            check(abs(direct-eig[k])<2e-10,1)
        check(max(1-cos(delta),1-cos(theta))<=5/beta,1)

def incidence():
    L=4
    def step(x,i):return tuple((v+(j==i))%L for j,v in enumerate(x))
    def colour(x,i):return (i,sum(x[j] for j in range(1,4) if j!=i)%2)
    for x in product(range(L),repeat=4):
        for i,j in combinations(range(1,4),2):
            links=((x,i),(step(x,i),j),(step(x,j),i),(x,j))
            check(len({colour(u,k) for u,k in links})==4)
            check(sum(sum(colour(u,k)==c for u,k in links) for c in product(range(1,4),range(2)))==4)
        for i in range(1,4):
            # Each of the six incident plaquettes has its own opposite link.
            opposite=[]
            for j in range(4):
                if j==i:continue
                for sign in (-1,1):
                    y=tuple((v+sign*(k==j))%L for k,v in enumerate(x))
                    opposite.append((y,i))
            check(len(set(opposite))==6)
if __name__=='__main__':
    incidence(); fibres()
    print('PASS',counts[0],'exact incidence checks;',counts[1],'continuous numerical fibre checks')
