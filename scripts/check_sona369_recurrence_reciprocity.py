"""N03/N04 finite consumer controls, not historical geometry or physical astronomy."""
from itertools import product

def main():
    # Arbitrary synthetic phase origins; no epoch inferred from the narrative.
    for moon_phase in range(28):
        s={d for d in range(1,113) if d%1==0}
        m={d for d in range(1,113) if d%28==moon_phase}
        assert len(s)==112 and len(m)==4 and m<=s
    kinds=('daily','28-day','at-death')
    assert len(list(product(kinds,repeat=3)))==27
    requests=[('leopard','stork','feathers'),('stork','leopard','skin')]
    assert requests[0][:2]==requests[1][:2][::-1]
    completions=list(product((False,True),repeat=2))
    assert all({x[i] for x in completions}=={False,True} for i in range(2))
    print('28/28 calendar phase controls; 27 return-mode assignments; 4/4 epistemic completions; request reversal control PASS')

if __name__=='__main__': main()
