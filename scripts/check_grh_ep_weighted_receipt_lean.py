"""EP3 concrete theorem-source parity and refusal tests; not kernel acceptance."""
from dataclasses import asdict
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent/'reference'))
from grh_ep_weighted_interval import certify
from grh_ep_receipt_lean import emit,read_receipt

CASES = (
    ((3,1,3,786435),'a771cb75a6eeef6f651f656a6bdbe05dd23f88970483596ac3ec3561afc96a4d'),
    ((49,2,2,411041794),'ffe549ac4609bdc6b11c1fcfcf63cafdf898b8c6b4c00e746778af5ab0902c02'),
    ((3,1,2,3),'a73e29b248f0cbe1ff1ae15475d76bdb534c26a791019b134875b36ce5a8f341'),
    ((4097,1,4097,10**16),'62d2987f8d0b653c77f9803b9f9fae91321fa328727557d8de1c532287388510'),
    ((3,1,2,2**4095+123),'86b3349c6240c535d3608f3a908306ec3d2e1e64fcce779459b25f57a6117b07'),
)

def refused(f):
    try: f()
    except (ValueError,ArithmeticError): return
    raise AssertionError('accepted mutated receipt')

def main():
    controls=0
    for scope,digest in CASES:
        r=certify(*scope)
        obj={k:list(v.as_integer_ratio()) if isinstance(v,Fraction) else v for k,v in asdict(r).items()}
        assert read_receipt(obj)==r
        src=emit(r,*scope)
        assert sha256(src.encode()).hexdigest()==digest
        assert '#print axioms receipt_count' in src
        assert not any(x in src for x in ('sorry','admit','native_decide','axiom '))
        assert ('unconditional_weighted_enclosed_interval_count' if r.count else 'exact Nat.zero_le _') in src
        # Always retain the independent expected scope, even if another residue
        # has a valid arithmetic bound of its own.
        for k in ('count','a','lo','hi'):
            bad={**obj,k:obj[k]+1}
            refused(lambda:emit(read_receipt(bad),*scope));controls+=1
        for k in ('weighted_lower','power_budget','lower'):
            n,d=obj[k]
            for pair in ([n+d,d],[2*n,2*d],[n,0]):
                refused(lambda:emit(read_receipt({**obj,k:pair}),*scope));controls+=1
        for bad in ({**obj,'q':True},{**obj,'source':'EP1'},{**obj,'trusted':True}):
            refused(lambda:read_receipt(bad));controls+=1
        print('PASS EP3 source',r.q,'positive' if r.count else 'zero',len(src.encode()),'bytes',flush=True)
    assert controls==80
    print('PASS 5 EP3 source candidates, 80 refusals; no Lean acceptance')

if __name__=='__main__':main()
