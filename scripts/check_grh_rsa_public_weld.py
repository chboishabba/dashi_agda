"""Public arithmetic and scalar bounds; not key generation or a kernel proof."""
from fractions import Fraction as F
from math import gcd, isqrt


def main():
    residues = 0
    for e in range(2, 65):
        for a in range(1, e+1):
            if gcd(a-1, e) != 1:
                continue
            b = pow(a-1, -1, e)
            for p in range(2, 4*e+1):
                if p % e == a % e:
                    assert (p-1)*b % e == 1
                    assert gcd(p-1,e) == 1
                    residues += 1
    scales = 0
    for x in range(2, 100002):
        h = isqrt(x-1)+1
        # ceil sqrt x, and h <= x; squared positive comparisons
        assert (h-1)**2 < x <= h*h and h <= x
        M2 = x+h
        assert 4*M2 <= 9*x and 9*M2 <= 25*x
        C = F(9,2)+F(15,4)*(2+F(x,h))
        assert M2*C*C <= 900*x*x
        scales += 1
    print(f'PASS residues={residues} scales={scales}')

if __name__ == '__main__':
    main()
