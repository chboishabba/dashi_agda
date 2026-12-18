"""Pinned original SU2 cycle: finite quadrature and Gaussian reference checks.
Not a full Wilson ensemble simulation or proof of the analytic bounds.
"""
import math
import numpy as np
from scipy.special import roots_jacobi, ive


def radial_cycle(beta, n, order=96, lmax=24):
    t, w = roots_jacobi(order, .5, .5)
    w = w / w.sum()
    z = beta * (1-t)
    r = np.sqrt(1-t*t)
    x = beta * np.outer(r,r)
    # Each edge carries half of the two four-staple pins.
    base = np.sqrt(np.outer(w,w)) * np.exp(beta*(2*(t[:,None]+t[None,:])+np.outer(t,t)-5)+x)
    mats = [base * np.sqrt(np.pi/(2*x)) * ive(l+.5,x) for l in range(lmax+1)]
    scale = np.linalg.eigvalsh(mats[0])[-1]
    out = np.zeros(4); zero = np.zeros(4)
    d = n//2
    for l, mat in enumerate(mats):
        eig, v = np.linalg.eigh(mat/scale)
        full = eig**n
        zdiag = np.sum(v*v*z[:,None], axis=0)
        z2diag = np.sum(v*v*z[:,None]**2, axis=0)
        Z = v.T @ (z[:,None]*v)
        cross = np.sum((eig**d)[:,None]*(eig**(n-d))[None,:]*Z**2)
        vals = np.array([np.sum(full),full@zdiag,full@z2diag,cross])
        if l==0: zero=vals.copy()
        out += (2*l+1)*vals
    return out[0]/zero[0], out[1]/out[0], out[2]/out[0], out[3]/out[0]-(out[1]/out[0])**2


def gaussian(n):
    H=6*np.eye(n)
    for i in range(n): H[i,(i+1)%n]=H[(i+1)%n,i]=-1
    G=np.linalg.inv(H)
    r=3-2*math.sqrt(2)
    for i in range(n):
        for j in range(n):
            d=(j-i)%n
            expected=(r**d+r**(n-d))/(math.sqrt(32)*(1-r**n))
            assert abs(G[i,j]-expected)<1e-13
    # z=|x|^2/2 for the three Gaussian components.
    ratio=(1+r**n)/(1-r**n)**2
    return ratio, 1.5*G[0,0], 15/4*G[0,0]**2, 1.5*G[0,n//2]**2


def main():
    for n in [4,8,12,24]: gaussian(n)
    for beta in [1,4,16,64,256]:
        for n in [4,8]:
            orders=(256,320) if beta==256 else (128,160)
            a=np.array(radial_cycle(beta,n,orders[0],24)); b=np.array(radial_cycle(beta,n,orders[1],32))
            assert np.max(np.abs(a-b))<2e-7,(beta,n,a,b)
            assert a[0]>=1-1e-12 and a[1]>0 and a[2]>=a[1]**2-1e-12
            print(f'beta={beta:3} N={n:2} loop={a[0]-1:.8g} mean_z={a[1]:.8g} cov_z={a[3]:.8g}')
            if beta==256:
                g=np.array(gaussian(n))
                assert np.max(np.abs(a-g))<.002,(a,g)
    # Exact kernel minorization / uniform tilted moment constants, checked on grid.
    for p in np.linspace(3,4,11):
        for s in np.linspace(0,.5,11):
            for a in np.linspace(-1,1,21):
                for b in np.linspace(-1,1,21):
                    S0=p-s+a+b
                    transverse=math.sqrt(1-a*a)+math.sqrt(1-b*b)
                    norm=math.hypot(S0,transverse)
                    assert S0>=.5-1e-12 and norm<=p-s+2+1e-12
                    assert 1-S0/norm <= (2-a-b)/(p-s+2)+1e-12
    print('PASS: 10 quadrature comparisons, Gaussian Green and limit checks, 53361 moment geometry checks')

if __name__=='__main__': main()
