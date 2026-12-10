from fractions import Fraction as F
from itertools import product
import math
import numpy as np
from atmospheric_adaptive_core import affordable_extent, AdaptiveReactive
from check_atmospheric_local_operator_controls import mesh

def main():
    n=0
    for m,k,d,e,t in product(range(1,4),range(1,4),range(-2,3),range(-2,3),[F(0),F(1,3),F(1,2),F(1)]):
        p=(1-t)*m+t*k
        assert (1-t)*d*d*k*p+t*e*e*m*p-((1-t)*d+t*e)**2*m*k==t*(1-t)*(d*k-e*m)**2>=0;n+=1
    for budget in [.249999999,.25,.250000001,0.,1.]:
        x=affordable_extent(1.,budget,lambda x:x*x);assert x*x<=budget and abs(x-math.sqrt(budget))<1e-14
    rng=np.random.default_rng(369);steps=0
    for nx,nz in [(1,2),(2,3),(4,3)]:
        G,C,_=mesh(nx,nz);a=AdaptiveReactive(nx,nz,G,C,[0],.15);b=AdaptiveReactive(nx,nz,G,C,[0],.15,adaptive=False)
        for i in range(8):
            I=rng.normal(0,.05,len(G));r=a.step(I,i);b.step(I,i)
            for k in ['D','B','pop','heat','m','external']:assert np.array_equal(getattr(a,k),getattr(b,k))
            assert abs(r['combined_work'])<1e-11 and r['gauss']<1e-11;steps+=1
    print(n,'exact convexity assertions, 5 limiter checks,',steps,'independent synthetic adaptive/full parity steps')
if __name__=='__main__':main()
