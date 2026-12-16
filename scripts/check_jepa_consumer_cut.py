"""Exact finite regression for a JEPA spectral cut with a delayed consumer.
Classical Walsh characters, Ky Fan and linear observability; DASHI integration.
Not a neural training result or production learner.
"""
from itertools import product
from sympy import Matrix, Rational as Q, eye, ones, zeros


def check():
    states = list(product((-1, 1), repeat=3))
    a, b, c = (Matrix([s[i] for s in states]) for i in range(3))
    n = len(states)
    K = (ones(n) + Q(1,5)*a*a.T + Q(2,5)*b*b.T + Q(1,20)*c*c.T)/n
    assert all(x > 0 for x in K) and K == K.T and K*ones(n,1)==ones(n,1)
    assert K.eigenvals() == {1:1, Q(2,5):1, Q(1,5):1, Q(1,20):1, 0:4}
    # The original action swaps a and c; b is an irrelevant spectator.
    T = Matrix(n,n,lambda i,j: int(states[j] == (states[i][2],states[i][1],states[i][0])))
    assert T*T == eye(n) and T*c == a and T*a == c
    # Backward row closure: start at demanded consumer, pull back action.
    rows = c.T
    ranks = [rows.rank()]
    while True:
        nxt = rows.col_join(rows*T)
        basis = Matrix.vstack(*[v.T for v in nxt.T.columnspace()])
        if basis.rank() == rows.rank():
            assert rows.col_join(rows*T).rank() == rows.rank()
            break
        rows = basis
        ranks.append(rows.rank())
    assert ranks == [1,2]
    P = rows.T*(rows*rows.T).inv()*rows
    assert P == (a*a.T+c*c.T)/n and P*P == P and P*T==T*P
    U = (a*a.T+b*b.T)/n
    assert U*c==zeros(n,1) and U*a==a
    # Uniform p; these are traces of normalized positive operator on charts.
    unconstrained = (U*K).trace(); constrained = (P*K).trace()
    assert (unconstrained, constrained)==(Q(3,5),Q(1,4))
    assert 2*(unconstrained-constrained)==Q(7,10)
    # Independent all-pairs future check, including immediate vs delayed collisions.
    counts = [0,0,0]
    for x,y in product(states, repeat=2):
        same = (x[0],x[2])==(y[0],y[2])
        word = lambda s,d: tuple(s[2] if k%2==0 else s[0] for k in range(d+1))
        assert same == (word(x,1)==word(y,1)) == (word(x,8)==word(y,8))
        counts[0]+=same
        counts[1]+= (x[:2]==y[:2] and x[2]!=y[2])
        counts[2]+= (x[2]==y[2] and x[0]!=y[0])
    assert counts == [16,8,16]
    print(f'PASS: 64 pairs, future-equivalent={counts[0]}, spectral collisions={counts[1]}, delayed collisions={counts[2]}')
    print(f'PASS: rank closure {ranks}; exact gap={Q(3,20)}; loss surcharge={Q(7,10)}')


if __name__ == '__main__':
    check()
