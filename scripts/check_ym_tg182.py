"""Fixed open-patch Wilson Gaussian limit controls; not a continuum gap."""
import sympy as s
import numpy as np
from scipy.special import ive, roots_jacobi
from math import acos, acosh, exp, pi

exact = numeric = 0

def incidence(L, W):
    edges = [(x,y,0) for y in range(W+1) for x in range(L)] + [(x,y,1) for y in range(W) for x in range(L+1)]
    # All horizontal edges and left vertical column form the rooted tree.
    chords = [e for e in edges if e[2] == 1 and e[0] > 0]
    faces = s.zeros(L*W,len(edges))
    for y in range(W):
        for x in range(L):
            for e,sign in [((x,y,0),1),((x+1,y,1),1),((x,y+1,0),-1),((x,y,1),-1)]:
                faces[y*L+x,edges.index(e)] = sign
    B = s.zeros(len(chords),len(edges))
    for i,(x,y,_) in enumerate(chords):
        for k in range(x):
            B[i,edges.index((k,y,0))] = 1
            B[i,edges.index((k,y+1,0))] = -1
        B[i,edges.index((0,y,1))] = -1
        B[i,edges.index((x,y,1))] = 1
    A = faces[:,[edges.index(e) for e in chords]]
    return B,A,faces

for L in range(1,9):
    for W in range(1,7):
        B,A,F = incidence(L,W)
        assert A*B == F; exact+=1
        assert abs(A.det()) == 1; exact+=1
        C=B*B.T; H=A.T*A; D=F*F.T
        assert A*C*A.T == D; exact+=1
        for i in range(L*W):
            for j in range(L*W):
                expected = 4 if i==j else (-1 if abs(i%L-j%L)+abs(i//L-j//L)==1 else 0)
                assert D[i,j]==expected; exact+=1
        d=np.linalg.eigvalsh(np.array(D,dtype=float))
        target=sorted(4-2*np.cos(pi*k/(L+1))-2*np.cos(pi*l/(W+1)) for k in range(1,L+1) for l in range(1,W+1))
        assert np.max(np.abs(d-target))<1e-12; numeric+=1
        assert d[0]>0; numeric+=1
        assert abs(d[0]-target[0])<1e-12; numeric+=1

# Gaussian scalar-kernel Mehler matching; r is the one-quantum ratio.
d,r=s.symbols('d r', positive=True)
assert s.expand(2*r*(1+d/2)-(1+r*r))==d*r-r*r+2*r-1; exact+=1
r0=3-2*s.sqrt(2)
assert s.simplify(r0*r0-6*r0+1)==0; exact+=1
assert s.simplify(r0**2-(17-12*s.sqrt(2)))==0; exact+=1
# SU2 single square: actual class-function transfer, including magnetic half.
# Nested basis/quadrature sizes are diagnostics, not a rigorous enclosure.
rows=[]
for beta in (2,4,8,16,32,64,128,256,512):
    ratios=[]
    for n,nq in ((144,576),(192,768)):
        x,w=roots_jacobi(nq,.5,.5)
        H=np.empty((n,nq)); H[0]=1; H[1]=2*x
        for j in range(2,n): H[j]=2*x*H[j-1]-H[j-2]
        M=(H*(w*2/pi*np.exp(beta*(x-1)/2)))@H.T
        c=ive(np.arange(1,n+1),beta)/ive(1,beta)
        S=c[:,None]**2*M; K=S.T@S
        eig=np.linalg.eigvalsh(K)
        assert eig[-1]>eig[-2]>0; numeric+=1
        ratios.append(eig[-2]/eig[-1])
    assert abs(ratios[0]-ratios[1])<2e-10; numeric+=1
    rows.append((beta,ratios[-1]))
    print(f'beta={beta:3d} neutral ratio={ratios[-1]:.12g}')
assert abs(rows[-1][1]-float(r0**2))<0.0002; numeric+=1
# Whole open patch fixed-graph limits: physical ratio and large-patch scaling.
for L in (1,2,4,8,16,32,64,128):
    dmin=8*np.sin(pi/(2*(L+1)))**2
    gap=2*acosh(1+dmin/2)
    assert abs(exp(-gap)-(1+dmin/2-np.sqrt(dmin+dmin*dmin/4))**2)<1e-12; numeric+=1
    print(f'open {L}x{L}: limiting row gap={gap:.12g}')
# Wick's neutral quadratic covariance for three independent colour components.
v,w,c=s.symbols('v w c')
# E[X^2 Y^2]=vw+2c^2; unequal colours contribute vw.
assert s.expand((3*(v*w+2*c*c)+6*v*w)/4-9*v*w/4)==3*c*c/2; exact+=1
# Lowest sine mode has strictly positive coefficient on each face.
for L,W in ((1,1),(2,1),(4,4),(8,6)):
    _,_,F=incidence(L,W)
    D=np.array(F*F.T,dtype=float)
    d,U=np.linalg.eigh(D)
    z=np.array([np.sin(pi*(x+1)/(L+1))*np.sin(pi*(y+1)/(W+1)) for y in range(W) for x in range(L)])
    z/=np.linalg.norm(z)
    assert np.linalg.norm(D@z-d[0]*z)<1e-12; numeric+=1
    assert np.min(z)>0; numeric+=1
    kappa=np.sqrt(d+d*d/4); r=1/(1+d/2+kappa)
    C=(U*(d/(2*kappa)*r**3))@U.T
    cov=1.5*C*C
    assert np.linalg.eigvalsh(cov).min()>-1e-12; numeric+=1
print(f'PASS {exact} exact rational/integer assertions; {numeric} floating checks')
