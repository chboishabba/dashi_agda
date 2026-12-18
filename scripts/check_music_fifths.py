"""JMD/DASHI: exact fifths coordinate controls; classical circle/CRT prior art."""
from itertools import product

N = 12

def fifth(p): return 7*p % N

def perm(x): return tuple(x[fifth(q)] for q in range(N))

def shift(x, d): return tuple(x[(p-d)%N] for p in range(N))

def corr(x, offsets):
    return sum(x[p] and all(x[(p+d)%N] for d in offsets) for p in range(N))

def dist(a, b): return min((a-b)%N, (b-a)%N)

def scale(root, intervals): return {(root+d)%N for d in intervals}

def signed(a, b):
    d = (fifth(b)-fifth(a))%N
    return None if d == 6 else (d if d < 6 else d-N)

def main():
    assert len({fifth(p) for p in range(N)}) == N
    for p in range(N):
        assert fifth(fifth(p)) == p
        assert (p+7)%3 == (p%3+1)%3 and (p+7)%4 == (p%4-1)%4
        for k in range(N):
            assert (k*fifth(p)-fifth(k)*p)%N == 0
    offsets = ((2,6),(1,3),(1,4),(1,5),(2,5),(1,6),(3,7),(1,2,4))
    for x in product((0,1), repeat=N):
        y = perm(x)
        assert perm(y) == x and perm(shift(x,7)) == shift(y,1)
        for ds in tuple((d,) for d in range(N))+offsets:
            assert corr(x,ds) == corr(y,tuple(map(fifth,ds)))
    maj = (0,2,4,5,7,9,11); minor = (0,2,3,5,7,8,10)
    for a in range(N):
        s = scale(a,maj)
        assert s == scale(a+9,minor)
        assert {fifth(p) for p in s} == {(fifth(a)+d)%N for d in range(-1,6)}
        for b in range(N):
            assert len(s ^ scale(b,maj)) == 2*min(dist(fifth(a),fifth(b)),5)
    print('PASS 4096 mask involutions and shift conjugacies; 81920 correlation controls; 144 character and 144 scale-pair controls; 12 relative-mode collisions')
    for name, roots in [('Autumn Leaves reduction',(0,5,10,3,9,2,7)),('Bach BWV 846 opening',(0,2,7,0)),('Giant Steps tonal-centre cycle',(11,7,3,11))]:
        print(name, 'fifths steps', [signed(a,b) for a,b in zip(roots,roots[1:])])

if __name__ == '__main__': main()
