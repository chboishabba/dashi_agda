"""TG109 finite tests: spatial transfer monotonicity and soft Fejer localization."""
from fractions import Fraction as Q
from itertools import product
from random import Random
import numpy as np


def run():
    rng = Random(109)
    exact = 0
    # Periodic kernel at rational cosine arguments; a positive mixture is
    # monotone. The prefactor/contact correction is independent of cosine.
    for n, num, den, a, b in product(range(4, 15), range(0, 8), range(8, 12), range(-6, 7), range(-6, 7)):
        if a > b:
            continue
        r, x, y = Q(num, den), Q(a, 6), Q(b, 6)
        A = (1-r**n)*(1-r*r)
        dx, dy = 1-2*r*x+r*r, 1-2*r*y+r*r
        assert dx > 0 and dy > 0
        assert A/dx <= A/dy
        assert A/dy-A/dx == A*2*r*(y-x)/(dx*dy)
        exact += 3
    # Time average of a positive transfer eigenvalue dominates its last lag.
    for m, q in product(range(1, 25), range(21)):
        r = Q(q,20)
        w = sum(r**abs(i-j) for i,j in product(range(m),repeat=2))/m**2
        assert w >= r**(m-1) and w <= 1
        exact += 2
    print('PASS exact rational assertions', exact)
    numerical = 0
    # Direct finite spectral trace with real/complex symmetric insertions.
    # A width-one slab can have a different contact than its separated kernel.
    for n, stride, width, trial in product((4,6,8,12), (1,2), (0,1), range(12)):
        lam = np.array([rng.random() for _ in range(4)])
        if trial % 3 == 0: lam[0] = 0
        if trial % 4 == 0: lam[1] = lam[2]
        B = np.array([[complex(rng.random(),rng.random()) for j in range(4)] for i in range(4)])
        B = (B+B.T)/2
        W = abs(B)**2
        seq = [0.0]+[float(np.sum(W * lam[:,None]**(stride*m-width) * lam[None,:]**(stride*(n-m)-width))) for m in range(1,n)]
        seq[0] = max(seq[1:])+rng.random()
        C = np.fft.fft(seq).real
        assert np.max(abs(np.fft.fft(seq).imag)) < 1e-10
        assert np.max(np.diff(C[:n//2+1])) < 1e-10
        numerical += 2
    # Fejer averaging on a separately monotone, nonnegative spectrum.
    # Synthetic controls, not sampled Wilson configurations.
    for ns, ls in product(((8,10,12),(12,12,12),(16,18,20)),((1,1,1),(2,3,4),(4,4,4))):
        axes = [2*np.pi*np.fft.fftfreq(n) for n in ns]
        grids = np.meshgrid(*axes,indexing='ij')
        C = 0.25 + sum(np.prod([1/(1+v*np.sin(g/2)**2) for g in grids],axis=0) for v in (1,10,50))
        factors = [abs(sum(np.exp(1j*j*k) for j in range(l))/l)**2 for k,l in zip(axes,ls)]
        D = np.prod(np.meshgrid(*factors,indexing='ij'),axis=0)
        var = np.mean(C*D)
        low = np.logical_and.reduce([abs(g)<=1/l+1e-12 for g,l in zip(grids,ls)])
        assert np.mean(C*low) <= var/(np.cos(1)**6)+1e-12
        for ix in product(*(range(n) for n in ns)):
            mask = np.logical_and.reduce([abs(g)<=min(abs(k[i]),1/l)+1e-12 for g,k,i,l in zip(grids,axes,ix,ls)])
            assert np.all(C[mask]+1e-12 >= C[ix])
            assert C[ix]*np.mean(mask) <= var/(np.cos(1)**6)+1e-12
            numerical += 2
    print('PASS finite transfer and Fejer numerical controls', numerical)

if __name__ == '__main__':
    run()
