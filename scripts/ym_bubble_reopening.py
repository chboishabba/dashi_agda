"""Residual-gated matrix bubble proposals (floating node diagnostic).
No Kronecker materialization; no directed-rounding or Taylor certificate.
"""
import numpy as np


def solve_matrix(L, R, B):
    return np.linalg.solve(R.T, np.linalg.solve(L, B).T).T


class BubbleSpace:
    def __init__(self, rtol=1e-10, atol=1e-12, max_rank=12):
        if rtol < 0 or atol < 0 or max_rank < 0:
            raise ValueError('invalid reopening policy')
        self.rtol, self.atol, self.max_rank = rtol, atol, max_rank
        self.basis = []
        self.shape = None

    def _append(self, v):
        v = v.copy()
        for _ in range(2):
            for u in self.basis:
                v -= np.vdot(u, v)*u
        n = np.linalg.norm(v)
        if n <= 1e-13:
            return False
        self.basis.append(v/n)
        return True

    def _project(self, L, R, B):
        if not self.basis:
            return np.zeros_like(B)
        applied = [L@v@R for v in self.basis]
        gram = np.array([[np.vdot(u, a) for a in applied] for u in self.basis])
        rhs = np.array([np.vdot(u, B) for u in self.basis])
        coeff = np.linalg.solve((gram+gram.conj().T)/2, rhs)
        return sum((c*v for c, v in zip(coeff, self.basis)), np.zeros_like(B))

    def evaluate(self, L, R, B):
        L, R, B = [np.asarray(a, dtype=np.complex128) for a in (L, R, B)]
        if L.shape != (B.shape[0],)*2 or R.shape != (B.shape[1],)*2:
            raise ValueError('incompatible bubble block')
        if self.shape is None:
            self.shape = B.shape
        if self.shape != B.shape:
            raise ValueError('source coordinate shape changed; reopen a new space')
        for H in (L, R):
            if not np.all(np.isfinite(H)) or not np.allclose(H, H.conj().T, rtol=1e-10, atol=1e-12):
                raise ValueError('non-Hermitian/nonfinite stiffness')
        if not np.all(np.isfinite(B)):
            raise ValueError('nonfinite source')
        # Numerical node lower floor, NOT a directed analytic floor.
        m = float(np.linalg.eigvalsh(L)[0]*np.linalg.eigvalsh(R)[0])
        if np.linalg.eigvalsh(L)[0] <= 0 or np.linalg.eigvalsh(R)[0] <= 0:
            raise ValueError('nonpositive stiffness')
        rank0 = len(self.basis)
        threshold = self.atol+self.rtol*np.linalg.norm(B)
        X = self._project(L, R, B)
        res = B-L@X@R
        before = float(np.linalg.norm(res))
        opened = False
        fallback = False
        if before > threshold:
            if rank0 < self.max_rank:
                opened = self._append(solve_matrix(L, R, res))
                if opened:
                    X = self._project(L, R, B)
            if np.linalg.norm(B-L@X@R) > threshold:
                X = solve_matrix(L, R, B)
                fallback = True
        AX = L@X@R
        res = float(np.linalg.norm(B-AX))
        if res > threshold:
            raise ArithmeticError('full solve did not meet node residual tolerance')
        objective = float((2*np.vdot(B, X)-np.vdot(X, AX)).real)
        return objective, dict(rank_before=rank0, rank_after=len(self.basis),
            opened=opened, fallback=fallback, residual_before=before,
            residual_after=res, numerical_radius=res**2/m, threshold=float(threshold))
