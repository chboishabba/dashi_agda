from fractions import Fraction as F
from itertools import product

near=far=0
for M in (F(1,2),F(1),F(3),F(10),F(50)):
    J=F(13,12)*M
    d=1/(J+1)
    C=F(13,6)*(J+1)
    assert C>=F(13,4)
    for sigma,y in product((F(i,4) for i in range(-4,13)),(F(i,16) for i in range(-80,81))):
        if abs(y)<d: continue
        # Exact squared paired norm on critical line; w=2+ih.
        norm_sq=(2-sigma)**2/(((sigma-F(1,2))**2+y*y)*(F(9,4)+y*y))
        mass=3/(F(9,4)+y*y)
        assert norm_sq<=(C*mass)**2
        if abs(y)<=1: near+=1
        else: far+=1
print({'near':near,'far':far,'total':near+far})
