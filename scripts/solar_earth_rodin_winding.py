"""Conditional toroidal winding screen; not a calibrated source or Rodin replica."""
import numpy as np


def torus(p, q, R, r, n):
    if not isinstance(p, int) or not isinstance(q, int) or p == 0 or q == 0 or not 0 < r < R or n < 8*max(abs(p), abs(q)):
        raise ValueError('nondegenerate resolved winding required')
    t = 2*np.pi*np.arange(n)/n
    s = R+r*np.cos(q*t)
    return np.column_stack((s*np.cos(p*t), s*np.sin(p*t), r*np.sin(q*t)))


def polygon(x):
    x = np.asarray(x, float)
    if x.ndim != 2 or x.shape[1] != 3 or len(x) < 3 or not np.isfinite(x).all():
        raise ValueError('closed polygon vertices')
    y = np.roll(x, -1, axis=0)
    return np.cross(x, y).sum(axis=0)/2, np.linalg.norm(y-x, axis=1).sum()


def score(x, b):
    # P / (omega**2 * B_rms**2 * conductor_volume / (4*rho)).
    b = np.asarray(b, float)
    if b.shape != (3,) or not np.isfinite(b).all() or not np.isclose(np.linalg.norm(b), 1):
        raise ValueError('unit field direction')
    A, L = polygon(x)
    if L == 0:
        raise ValueError('zero length')
    return (A@b/L)**2


def inductive_spec(G, C, surface, oriented_edges, key):
    # Same source complex: do not substitute projected crossings for junctions.
    # Existing receiver_geometry.ports verifies C@G and returns the actual port.
    from solar_earth_p0_receiver_geometry import ports
    B, endpoints = ports(G, C, ['unused']*np.shape(G)[1],
                         [{'id': key, 'family': 'inductive', 'surface': surface}])
    expected = np.asarray(oriented_edges)
    if expected.shape != B[:,0].shape or not np.array_equal(B[:,0], expected) or np.any(endpoints):
        raise ValueError('winding/surface correspondence failed')
    return B


def self_test():
    n = 32768
    count = 0
    for p, q in [(1,3),(2,3),(5,12),(1,1),(2,1),(-5,12)]:
        x = torus(p,q,2.,.5,n)
        A,L = polygon(x)
        assert np.isclose(A[2], np.pi*p*(4+.125), rtol=1e-5)
        assert np.allclose(polygon(x[::-1])[0],-A,atol=1e-10)
        assert np.allclose(polygon(x+[3,4,5])[0],A,atol=1e-9)
        if abs(p) not in (abs(q),2*abs(q)):
            assert np.linalg.norm(A[:2]) < 1e-9
        for b in np.eye(3):
            assert score(x,b) <= 2.5**2/4+1e-12
            count += 1
        count += 3
    t = 2*np.pi*np.arange(n)/n
    circle = np.column_stack((2.5*np.cos(t),2.5*np.sin(t),0*t))
    assert np.isclose(score(circle,[0,0,1]), 2.5**2/4,rtol=1e-7)
    print('PASS',count+1,'assertion groups; synthetic uniform-field geometry only')
    for p,q in [(1,3),(2,3),(5,12),(1,1),(2,1)]:
        print(p,q,score(torus(p,q,2.,.5,n),[0,0,1])/score(circle,[0,0,1]))


if __name__ == '__main__':
    self_test()
