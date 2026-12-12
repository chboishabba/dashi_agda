from fractions import Fraction as F
from itertools import combinations_with_replacement

# Repeated ordinates model distinct fibres with equal height; exterior
# points probe both closed-band boundaries without being counted.
P = [F(i,4) for i in range(-4,5)]
count = 0
outside = 0
for k in range(7):
    for z in combinations_with_replacement(P,k):
        d=F(1,k+1)
        grid=[-1+(2*i+1)*d for i in range(k+1)]
        assert all(sum(abs(t-h)<d for h in grid)<=1 for t in z)
        good=[h for h in grid if all(abs(t-h)>=d for t in z)]
        assert good
        for h in good:
            assert -1+d<=h<=1-d
            for t in (F(-100),-1-F(1,100),1+F(1,100),F(100)):
                assert abs(t-h)>=d
                outside+=1
        count+=1
print({'grids':count,'exterior_checks':outside,'total':count+outside})
