"""TG172. Signed acceleration Gram transport, with the actual LA1 and BC5 pads.

DASHI deduction from TG145 LA1, TG169 CS1 and TG143 TB2. Transfer context:
Wilson DOI 10.1103/PhysRevD.10.2445, Lüscher DOI 10.1007/BF01614090.
The finite examples are controls, not four-dimensional Wilson measurements.
"""
from math import asinh, sinh, sin, pi, isclose

from sympy import Matrix, Rational as Q, diag, eye, zeros, kronecker_product


def tangent(z, b):
    """The tangent at the energy ratio z = smaller / larger eigenvalue."""
    if z == 1:
        return 0, 0, 1, b*b
    d = 4*b*b*((1-z)/(1+z))**2
    f = (1-z**b)**2/z**b
    slope = (1-z**(2*b))*(1+z)**3/(16*b*z**(b+1)*(1-z))
    g = 4*z**(2-b)*((1-z**b)/(1-z**2))**2
    return d, f, slope, g


def gram(lam, marks, b, u, v, z):
    """Use the actual matrix products, independently of the tangent formula."""
    k = diag(*lam)
    assert b >= 2 and b % 2 == 0 and min(lam) > 0
    n = u + v + 2*b
    partition = (k**(2*n)).trace()
    left, right = u+b-1, v+b-1
    columns = []
    for h in marks:
        comm = h*k**b - k**b*h
        x = k**(u+b//2)*comm*k**(v+b//2)
        y = k**u*comm*k**(v+b) - k**(u+b)*comm*k**v
        vel = k**left*(h*k**2-k**2*h)*k**right/2
        acc = k**left*(h*k**2+k**2*h-2*k*h*k)*k**right
        columns.append([m.reshape(len(lam)**2, 1) for m in (x, y, vel, acc)])
    X, Y, U, A = [Matrix.hstack(*cols) for cols in zip(*columns)]
    D, E, V, B = [m.H*m/partition for m in (X, Y, U, A)]
    d, fd, slope, gd = tangent(z, b)
    kappa = Q(b*b+2, 12*b*b)
    W = zeros(*U.shape)
    residual = zeros(len(marks))
    for row, (p, q) in enumerate((p,q) for p in lam for q in lam):
        r, f, _, g = tangent(min(p,q)/max(p,q), b)
        velocity = U[row,:]
        if p == q:
            assert velocity == X[row,:] == A[row,:] == Y[row,:] == zeros(1, U.cols)
        assert b*b*A[row,:] == 2*b*b*(q-p)/(q+p)*velocity
        assert X[row,:].H*X[row,:] == g*velocity.H*velocity
        assert Y[row,:].H*Y[row,:] == f*g*velocity.H*velocity
        W[row,:] = (r-d)*velocity
        tilt = (g-gd)*(f-fd)
        curvature = gd*(f-fd-slope*(r-d)-kappa*(r-d)**2)
        assert tilt >= 0 and curvature >= 0
        residual += (tilt+curvature)*velocity.H*velocity/partition
    defect = b*b*B-d*V
    assert U.H*W/partition == defect
    # Keep dependent marks. A pivot basis computes the same orthogonal
    # projection as U(U*U)^dagger U* without inverting a singular Gram.
    basis = U[:,list(U.rref()[1])]
    projected = basis*((basis.H*basis).inv()*(basis.H*W))
    missing = W-projected
    assert basis.H*missing == zeros(basis.cols, W.cols)
    gain = projected.H*projected/partition
    assert E-fd*D == gd*(slope*defect+kappa*gain) + residual + (
        gd*kappa*missing.H*missing/partition)
    return D, E, V, B, gain


def block_assembly(k, marks, b, u, v):
    """TG145 raw pads (l,r). All insertions have length n, same partition.

    For the commuting maps L(H)=KH, R(H)=HK the velocity sum uses
    (R²-L²) sum_j L^(2j)R^(b-2-2j) = R^b-L^b. The acceleration sum
    squares the one-step geometric sum, giving triangular multiplicities.
    Moving self-adjoint L,R in the pairing gives J*Y = X*X on marks.
    Neither step commutes H through K or interchanges distinct marks.
    """
    assert b >= 2 and b % 2 == 0 and min(u,v) >= 0 and k.H == k
    n = u+v+2*b
    powers = [eye(k.rows)]
    for _ in range(2*n):
        powers.append(powers[-1]*k)
    partition = powers[2*n].trace()
    assert partition > 0
    columns = []
    for h in marks:
        c = h*powers[b]-powers[b]*h
        x = powers[u+b//2]*c*powers[v+b//2]
        y = powers[u]*c*powers[v+b]-powers[u+b]*c*powers[v]
        midpoint = powers[u+b]*h*powers[v+b]
        vel = (h*powers[2]-powers[2]*h)/2
        acc = h*powers[2]+powers[2]*h-2*k*h*k
        rebuilt_x = zeros(k.rows)
        rebuilt_y = zeros(k.rows)
        for j in range(b//2):
            rebuilt_x += 2*powers[u+b//2+2*j]*vel*powers[v+3*b//2-2-2*j]
        for j in range(2*b-1):
            count = b-abs(j+1-b)
            rebuilt_y += count*powers[u+j]*acc*powers[v+2*b-2-j]
        assert (rebuilt_x, rebuilt_y) == (x, y)
        columns.append([m.reshape(k.rows**2,1) for m in (x,y,midpoint)])
    X, Y, J = [Matrix.hstack(*cols) for cols in zip(*columns)]
    D = X.H*X/partition
    assert J.H*Y/partition == Y.H*J/partition == D
    assert D[0,1] != 0


def block_controls():
    k = Matrix([[7,2,1],[2,6,2],[1,2,7]])/10
    p = diag(1,0,-1)
    q = Matrix([[0,1,2],[1,1,0],[2,0,-1]])
    assert k.is_positive_definite and p*q != q*p and k*q != q*k
    for b in (2,4,6,10,16,30):
        for u,v in ((0,0),(0,3),(4,1),(1,4)):
            block_assembly(k, [p,q,p-2*q,eye(3)], b,u,v)


def signed_controls():
    # Positive stochastic transfer on two bits with neutral mixed character.
    # Original slice marks commute in configuration space. The matrix
    # inequalities do not require commuting Grams in coefficient space.
    h = Matrix([[1,1],[1,-1]])
    transform = kronecker_product(h,h)/2
    lam = [Q(1), Q(99,100), Q(1,2), Q(99,200)]
    assert min(transform*diag(*lam)*transform.T) > 0
    p, q, pq = [transform*diag(*row)*transform.T for row in
                ((1,1,-1,-1),(1,-1,1,-1),(1,-1,-1,1))]
    marks = [p+q, p-q, pq, 2*q]
    for b in (2,4,10):
        for z in (Q(1),Q(99,100),Q(3,5)):
            full = gram(lam, marks, b, 1, 4, z)
            small = gram(lam, marks[:1], b, 1, 4, z)
            assert full[-1][0,0] > small[-1][0,0]
            assert full == gram(lam, marks, b, 4, 1, z)
            null = Matrix([1,-1,0,-1])
            assert all(m*null == zeros(4,1) for m in full)
            D,E,_,_,_ = full
            slow = Matrix([1,-1,0,0])
            assert (slow.T*E*slow)[0] == tangent(lam[1],b)[1]*(slow.T*D*slow)[0]
            assert E[0,1] != 0
    # An independent spectator disappears even with unequal pads.
    base = gram(lam, marks, 4, 1, 3, Q(7,8))
    assert base == gram([x*y for x in lam for y in (1,Q(7,8))],
                        [kronecker_product(m,eye(2)) for m in marks],
                        4, 1, 3, Q(7,8))
    # A neutral slow pair can have arbitrarily low or high absolute energies.
    # Tilt the same pair towards degeneracy at fixed physical duration b*a=1.
    prev = 1
    for b in (4,8,16,32,64):
        z = 1-Q(1,b*b)
        for level in (1,Q(1,2),Q(1,100)):
            D,E,V,B,_ = gram([Q(1), Q(level), level*z],
                              [Matrix([[0,0,0],[0,0,1],[0,1,0]])], b,2,3,z)
            d,f,_,_ = tangent(z,b)
            assert E == f*D and b*b*B == d*V and D[0,0] > 0
        assert f < prev and f <= Q(2,b*b)
        prev = f


def neutral_chain():
    # Two independent Ising chains with an additional fast private bit.
    # The product of the retained spins is invariant under simultaneous
    # reversal. Its correlations across b time steps are z^(2b), even
    # though conditional redraw of the private trajectory mixes in one step.
    flip = Matrix([[0,1],[1,0]])
    mark = kronecker_product(flip,flip,eye(2))
    symmetry = kronecker_product(diag(1,-1),diag(1,-1),eye(2))
    assert symmetry*mark == mark*symmetry
    for b in (4,8,16,32):
        z = 1-Q(1,2*b*b)
        step = Matrix([[1+z,1-z],[1-z,1+z]])/2
        spin = Matrix([1,-1])
        assert min(step) > 0 and step**b*spin == z**b*spin
        lam = [x*y for x in (1,z,z,z*z) for y in (Q(1),Q(1,4))]
        D,E,_,_,_ = gram(lam, [mark], b, b, b+1, z*z)
        assert D[0,0] > 0 and E == tangent(z*z,b)[1]*D
        assert E[0,0] < 2*D[0,0]/(b*b)


def gaussian_controls():
    # Mehler spectrum (TG170 GD1). A linear readout connects adjacent levels.
    # The neutral Wick square connects levels two apart after contrast.
    # First nonzero momentum on an expanding circle of physical length L.
    for mass in (0, 0.75):
        for step in (1,2):
            errors = []
            for L in (16,64,256,1024):
                for b in (4,16,64,256):
                    a = 1/b
                    omega = ((a*mass)**2 + 4*sin(pi*a/L)**2)**0.5
                    t = step*2*asinh(omega/2)
                    ratio = 4*sinh(b*t/2)**2
                    recovered = 2*asinh(ratio**0.5/2)/(b*a)
                    continuum = step*(mass**2+(2*pi/L)**2)**0.5
                    assert isclose(recovered, t/a, rel_tol=1e-12)
                    assert abs(recovered-continuum) < continuum*a*a
                errors.append(abs(recovered-step*mass))
            assert all(x>y for x,y in zip(errors, errors[1:]))
            assert errors[-1] < 0.013


if __name__ == "__main__":
    block_controls()
    signed_controls()
    neutral_chain()
    gaussian_controls()
    print("PASS triangular assembly, midpoint dual, signed Gram transport, dependent marks, pads, spectator,"
          " slow-pair collapse and numerical Gaussian dispersion controls")
