"""Fixed-rank outer curvature receiver, Float64 (not interval arithmetic)."""
from itertools import product, combinations
import numpy as np

PLANES = list(combinations(range(4), 2))


def reduced(p):
    p = np.asarray(p, float)
    # Preserve tiny already-reduced momenta instead of adding pi and losing them.
    return np.where((p >= -np.pi) & (p < np.pi), p,
                    (p + np.pi) % (2*np.pi) - np.pi)


def fine(k, zero):
    a = np.expm1(1j * reduced(k))
    a[zero] = 0
    active = ~zero
    x = a[active]
    scale = np.max(abs(x), axis=1)
    if np.any(scale == 0):
        raise ArithmeticError('nonzero fine momentum rounded to zero')
    x /= scale[:, None]
    return x, active


def projectors(k, zero, w):
    x, active = fine(k, zero)
    pivot = np.argmax(abs(x), axis=1)
    keep = np.array([[i for i in range(4) if i != p] for p in pivot], int).reshape(-1, 3)
    D = np.zeros((len(x), 6, 4), complex)
    for j, (i, l) in enumerate(PLANES):
        D[:, j, l], D[:, j, i] = x[:, i], -x[:, l]
    B = np.take_along_axis(D, keep[:, None, :], axis=2) * np.sqrt(w)[None, :, None]
    Q, _ = np.linalg.qr(B)
    P = np.zeros((len(k), 6, 6), complex)
    P[active] = Q @ Q.conj().transpose(0, 2, 1)
    return P


def start_sums(L, p, n):
    # expm1(i p)/expm1(i (p+2pi n)/L), with exact zero numerator
    # at p=0, and exact L at p=n=0. No near-zero rank threshold.
    k = (p + 2*np.pi*n)/L
    z = (p == 0) & (n == 0)
    den = np.expm1(1j*reduced(k))
    den[z] = 1
    if np.any(den == 0):
        raise ArithmeticError('nonzero alias denominator rounded to zero')
    s = np.expm1(1j*reduced(p))[None, :] / den
    s[z] = L
    return s


def constraint(L, p, n, P, w):
    if np.all(p == 0):
        return np.zeros((len(n), 6, 0), complex)
    pivot = int(np.argmax(abs(np.expm1(1j*reduced(p)))))
    ix = [a for a, I in enumerate(PLANES) if pivot in I]
    s = start_sums(L, p, n)/L
    q = s.prod(axis=1)[:, None]*np.stack([s[:,i]*s[:,j] for i,j in PLANES],axis=1)
    return P[:,:,ix]*(q[:,ix]/np.sqrt(w[ix])).conj()[:,None,:]


def orth(B):
    if B.shape[-1] == 0:
        return B
    X = B.reshape(-1, 3)
    scale = np.linalg.norm(X, axis=0)
    if np.any(scale == 0):
        raise ArithmeticError('coarse constraint lost rank')
    Q, R = np.linalg.qr(X/scale)
    if np.min(np.abs(np.diag(R))) < 1e-10:
        raise ArithmeticError('ill-conditioned coarse constraint; refuse diagnostic')
    return Q.reshape(B.shape)


def outer_rank45(L, k, w):
    if not isinstance(L, int) or L < 2 or L & (L-1):
        raise ValueError('dyadic ratio >=2 required')
    k, w = np.asarray(k,float), np.asarray(w,float)
    if k.shape != (4,) or not np.all(np.isfinite(k)) or w.shape != (6,) or not np.all(np.isfinite(w)) or np.any(w <= 0):
        raise ValueError('finite momentum and positive six-plane metric required')
    k = reduced(k)
    m = np.array(list(product(range(L//2),repeat=4)))
    H, K, C = [], [], []
    for b in product(range(2), repeat=4):
        b = np.array(b); n = b+2*m; p = (k+2*np.pi*b)/2
        P = projectors((k+2*np.pi*n)/L, np.all((k==0)&(n==0),axis=1), w)
        Q = orth(constraint(L//2,p,m,P,w))
        if Q.shape[-1] == 0:
            continue
        B = constraint(L,k,n,P,w)
        C.append(np.einsum('nai,naj->ij',Q.conj(),B))
        H.append(np.einsum('nai,naj->aij',Q.conj(),Q))
        K.append(np.einsum('nai,nab,nbj->abij',Q.conj(),P,Q))
    C = np.concatenate(C,axis=0)
    if C.shape[1]:
        V, R = np.linalg.qr(C,mode='complete')
        if np.min(abs(np.diag(R[:3]))) < 1e-10 or C.shape != (48,3):
            raise ArithmeticError('parent constraint rank failed')
        V = V[:,3:]
    else:
        V = np.eye(C.shape[0])
    if V.shape[1] != 45:
        raise ArithmeticError('incremental rank failed')
    # Work only with <=48-dimensional compressed matrices, never subtract
    # cumulative O(L^4) traces. H_i=Q* E_i Q, K_ij=Q* E_i P_f E_j Q.
    V = V.reshape(len(H),3,45)
    HV = np.einsum('baij,bjk->baik',np.array(H),V)
    T = np.einsum('bik,bail->akl',V.conj(),HV)  # V* H_i V
    d = np.trace(T,axis1=1,axis2=2).real
    Ktrace = np.einsum('bik,bacij,bjk->ac',V.conj(),np.array(K),V).real
    HHtrace = np.einsum('baik,bcik->ac',HV.conj(),HV).real
    DDtrace = np.einsum('aij,bji->ab',T,T).real
    J = np.diag(d)-2*Ktrace+2*HHtrace-DDtrace
    if abs(d.sum()-45)>1e-8 or d.min() < -1e-10 or np.max(abs(J-J.T))>1e-8 or np.max(abs(J.sum(axis=1)))>1e-8 or np.linalg.norm(J,2)>22.5+1e-8:
        raise ArithmeticError('rank/derivative controls failed')
    return d/L**4, J/L**4
