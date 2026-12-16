"""Actual sampled B3/S23 cells, not an animation of a host FRACTRAN trace."""
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from check_ssp15_life_compiler_20261212 import lane,evolve

def main():
    fig,ax=plt.subplots(2,4,figsize=(10,5))
    for r,b in enumerate([(1,1),(1,0)]):
        s=lane(((0,1),(1,1)),b)
        for j,t in enumerate([0,12,24,48]):
            z=evolve(s,t);a=ax[r,j]
            a.set_xlim(-2,27);a.set_ylim(27,-2);a.set_aspect('equal')
            a.set_xticks([]);a.set_yticks([]);a.set_title(f'generation {t}')
            if z:a.scatter([x for x,y in z],[y for x,y in z],marker='s',s=12)
            if j==0:a.set_ylabel('both guards true' if r==0 else 'second guard false')
    fig.tight_layout();fig.savefig('ssp15_life_guard.png')
if __name__=='__main__':main()
