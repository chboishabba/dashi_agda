#!/usr/bin/env python3
"""Source-typed seam/marker Fourier receiver; exact modular reference only.

Reuses PR1576 FFT and master selected-marker action from
check_monster196884_native_c3_d4_intertwiner.py.
Constructed coupling below is the literal quotient incidence, not a
claim about the original physical fine/coarse Hamiltonian.
"""
from random import Random
from dashi_extension_fourier_reference import fft, ifft, tensor_fft, hierarchy, hierarchy_inverse, hierarchy_spectrum, check_root
from check_monster196884_native_c3_d4_intertwiner import to_regular, from_regular, c3, FINE, TOTAL, ORBITS

def seam_forward(x,q):
    if len(x)!=10 or q%2==0:
        raise ValueError("ten labels and odd scalar characteristic required")
    # HalfChart source order d0..d4,r0..r4. Retain the antisymmetric seam.
    return [(x[0]+x[5])%q]+list(x[1:5])+list(x[6:10]), (x[0]-x[5])%q

def seam_inverse(y,r,q):
    if len(y)!=9 or q%2==0:
        raise ValueError("nine quotient labels and retained seam required")
    h=pow(2,-1,q)
    return [(y[0]+r)*h%q]+list(y[1:5])+[(y[0]-r)*h%q]+list(y[5:9])

def marker_fft(x,w,q):
    if len(x)!=TOTAL:
        raise ValueError("original pointed carrier required")
    check_root(w,3,q)
    out=[0]*TOTAL
    for block in range(ORBITS):
        row=fft([x[from_regular(block,p)] for p in range(3)],w,q)
        out[3*block:3*block+3]=row
    out[FINE:]=x[FINE:]
    return out

def marker_inverse(y,w,q):
    if len(y)!=TOTAL:
        raise ValueError("original pointed carrier required")
    out=[0]*TOTAL
    for block in range(ORBITS):
        for p,v in enumerate(ifft(y[3*block:3*block+3],w,q)):
            out[from_regular(block,p)]=v
    out[FINE:]=y[FINE:]
    return out

def rectangular(x,m,n,zm,zn,q):
    """Mixed abelian product transform in explicit row-major coordinates."""
    if len(x)!=m*n:
        raise ValueError("shape mismatch")
    rows=[fft(x[a*n:(a+1)*n],zn,q) for a in range(m)]
    out=[0]*(m*n)
    for b in range(n):
        for a,v in enumerate(fft([row[b] for row in rows],zm,q)):
            out[a*n+b]=v
    return out

def run():
    q=109; w=pow(6,36,q)
    rng=Random(369)
    for i in range(10):
        x=[int(j==i) for j in range(10)]
        y,r=seam_forward(x,q)
        assert seam_inverse(y,r,q)==x
    assert seam_forward([1,0,0,0,0,-1,0,0,0,0],q)==([0]*9,2)
    # Exhaustive source index/phase law, including coarse fixed points.
    for i in range(FINE):
        b,p=to_regular(i)
        assert from_regular(b,p)==i
        assert to_regular(c3(i))==(b,(p+1)%3)
    for i in range(FINE,TOTAL):
        assert c3(i)==i
    x=[rng.randrange(q) for _ in range(TOTAL)]
    y=marker_fft(x,w,q)
    assert marker_inverse(y,w,q)==x
    moved=[0]*TOTAL
    for i,v in enumerate(x):
        moved[c3(i)]=v
    expected=[v*pow(w,i%3,q)%q if i<FINE else v for i,v in enumerate(y)]
    assert marker_fft(moved,w,q)==expected
    # Additive Eisenstein depth 3 = C3 x C9, not the cyclic C27 or split C3^3.
    z=pow(6,4,q)
    x=[rng.randrange(q) for _ in range(27)]
    got=rectangular(x,3,9,pow(z,9,q),pow(z,3,q),q)
    assert got==[sum(x[a*9+b]*pow(z,9*a*c+3*b*d,q)
                     for a in range(3) for b in range(9))%q
                 for c in range(3) for d in range(9)]
    h=hierarchy(x,z,3,q)
    assert hierarchy_inverse(h,z,27,3,q)==x
    assert hierarchy_spectrum(h,z,27,3,q)==fft(x,z,q)
    assert hierarchy_spectrum(h,z,27,3,q,False)==tensor_fft(x,z,3,q)
    print("PASS seam, original marker action, mixed product and hierarchy")
if __name__=="__main__":
    run()
