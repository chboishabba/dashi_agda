"""Exact interval certificate and symbolic checks for EP Lemma 17.
Uses the already committed outward-rounded rational interval owner.
"""
from fractions import Fraction as F
from check_grh_bmor_height import I
import sympy as sp

def main():
    a=F(5,7); c=F('0.247'); d=F('6.894')
    pi=I('3.14159265358979323846','3.14159265358979323847')
    A=4/(pi*a)+2*c/a**2
    B=4/(pi*a)*(I(a)/(2*pi)).log()+(2*c*I(a).log()+c+2*d)/a**2
    assert A.b<F('2.751')
    assert B.b<F('23.308')
    assert B.b+F('.570')<F('23.878')
    assert F(8,3)-2/a**2<0
    t,K,Q,P,C,D=sp.symbols('t K Q P C D',positive=True)
    E=t/P*(sp.log(t)+K-1)+C*(Q+sp.log(t))+D
    G=-4*(sp.log(t)+K)/(P*t)-(2*C*(Q+sp.log(t))+C+2*D)/t**2
    assert sp.simplify(sp.diff(G,t)-4*E/t**3)==0
    assert sp.simplify(2*E/t**2+G+2*(sp.log(t)+K+1)/(P*t)+C/t**2)==0
    print('PASS four exact scalar inequalities and two symbolic identities')
if __name__=='__main__': main()
