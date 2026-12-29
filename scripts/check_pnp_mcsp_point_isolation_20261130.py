"""Point-only isolation countercontrol for the actual B2 MCSP merge family."""
from itertools import product
from collections import Counter
from bisect import bisect_left
import json
from check_pnp_mcsp_prefix_cegis_20261130 import evaluate, prefix_counterexample, family, merge as cegis_merge


def needle(n, x):
    assert n >= 2 and 0 <= x < 1 << n
    gates = []
    # Gate accepts exactly the selected two input bits; then conjoin each remaining signed bit.
    gates.append((2, 3, 1 << (2*(x&1)+((x>>1)&1))))
    for j in range(2,n):
        gates.append((n+1+len(gates), j+2, 8 if x>>j&1 else 4))
    return tuple(gates), n+1+len(gates)


def pair_needles(n, x, y):
    assert x != y
    a,u=needle(n,x); b,v=needle(n,y); base=n+2
    b=tuple((i+len(a) if i>=base else i,j+len(a) if j>=base else j,op) for i,j,op in b)
    return a+b+((u,v+len(a),14),),base+len(a)+len(b)


def dyadic_cover(n, points):
    """Maximal aligned cubes of a finite discrepancy set, disjoint and exact."""
    points=sorted(set(points)); N=1<<n
    assert all(0<=x<N for x in points)
    out=[]
    def visit(lo,span,a,b):
        count=b-a
        if count==0:return
        if count==span:out.append((lo,span));return
        mid=bisect_left(points,lo+span//2,a,b)
        visit(lo,span//2,a,mid);visit(lo+span//2,span//2,mid,b)
    visit(0,N,0,len(points))
    return out


def patch(n,old,k,bits,s):
    """Sparse/cube update, returning None on budget refusal, never NO to MCSP."""
    assert n>=1 and 0<=k<=k+len(bits)<=1<<n and len(old[0])<=s
    assert all(bit in (0,1) for bit in bits)
    gates=list(old[0]); out=old[1]; base=n+2
    D={k+j for j,bit in enumerate(bits) if evaluate(n,old,k+j)!=bit}
    cubes=dyadic_cover(n,D)
    def emit(a,b,op):
        gates.append((a,b,op));return base+len(gates)-1
    for lo,span in cubes:
        r=n-(span.bit_length()-1); js=list(range(n-r,n))
        if r==0:
            out=1-out if out in (0,1) else emit(out,out,3)
            continue
        if r==1:
            j=js[0]; positive=bool(lo>>j&1)
            if out in (0,1):
                out=j+2 if positive != bool(out) else emit(j+2,j+2,3)
            else:out=emit(out,j+2,6 if positive else 9)
            continue
        a,b=js[:2]; v=emit(a+2,b+2,1<<(2*(lo>>a&1)+(lo>>b&1)))
        for j in js[2:]:v=emit(v,j+2,8 if lo>>j&1 else 4)
        out=v if out==0 else emit(out,v,6)
    assert len(gates)<=len(old[0])+sum(max(1,n-(span.bit_length()-1)) for lo,span in cubes)
    if len(gates)>s:return None,cubes
    return (tuple(gates),out),cubes


def merge_with_patch(n,s,old,k,bits,stats):
    code,_=patch(n,old,k,bits,s)
    if code is not None:
        stats['fast_path']+=1
        return code,[]
    stats['fallback']+=1
    return cegis_merge(n,s,old,k,bits,stats)


def campaign():
    C=Counter(); rows=[]
    for n in range(2,11):
        N=1<<n; k=N-1; target=needle(n,k); old=((),0)
        assert len(target[0])==n-1
        # An adversarial but legal point-only candidate sequence: every rival
        # fits all earlier samples, agrees on the incoming final bit, and has
        # exactly one fresh mismatch in the old prefix.
        for j in range(k):
            rival=pair_needles(n,j,k)
            assert len(rival[0])==2*n-1
            for x in range(N):
                assert evaluate(n,target,x)==int(x==k)
                assert evaluate(n,rival,x)==int(x==j or x==k)
                C['point_checks']+=1
            C['rivals']+=1
            if n<=4:
                assert prefix_counterexample(n,old,rival,k,C)==j
                C['sat_unique_mismatch']+=1
        rows.append(dict(n=n,N=N,s=2*n-1,forced_worst_case_refinements=k,target_gates=n-1))
    for n in (1,2,3):
        N=1<<n; F=family(n,1)
        for old in F.values():
            for k in range(N+1):
                for length in range(N-k+1):
                    for bits in product(range(2),repeat=length):
                        code,cubes=patch(n,old,k,bits,100)
                        D={k+j for j,b in enumerate(bits) if evaluate(n,old,k+j)!=b}
                        assert {x for lo,span in cubes for x in range(lo,lo+span)}==D
                        assert sum(span for lo,span in cubes)==len(D)
                        for x in range(N):
                            assert evaluate(n,code,x)==(evaluate(n,old,x)^int(x in D));C['patch_checks']+=1
                        small,_=patch(n,old,k,bits,1)
                        if small is None:C['patch_budget_refusals']+=1
                        else:
                            assert len(small[0])<=1;C['patch_budget_admissions']+=1
    for n in range(2,11):
        code,cubes=patch(n,((),0),(1<<n)-1,(1,),n-1)
        assert code is not None and len(code[0])==n-1
        C['needle_bypasses']+=1
    baseline=Counter(); hybrid=Counter()
    for n,s in ((1,0),(1,1),(2,0),(2,1),(3,1),(3,2)):
        F=family(n,s); N=1<<n
        for j,(y,old) in enumerate(F.items()):
            if j>=min(6,len(F)):break
            for k in (0,N//2,N-1,N):
                bits=() if k==N else ((y>>k&1)^1,)
                a,_=cegis_merge(n,s,old,k,bits,baseline)
                b,_=merge_with_patch(n,s,old,k,bits,hybrid)
                assert (a is None)==(b is None)
                if b is not None:
                    assert len(b[0])<=s
                    assert all(evaluate(n,b,x)==evaluate(n,old,x) for x in range(k))
                    assert all(evaluate(n,b,k+j)==bit for j,bit in enumerate(bits))
                C['hybrid_checks']+=1
    assert hybrid['sat_calls']<=baseline['sat_calls'] and hybrid['fast_path']>0
    C['baseline_sat_calls']=baseline['sat_calls'];C['hybrid_sat_calls']=hybrid['sat_calls']
    C['fast_path']=hybrid['fast_path'];C['fallback']=hybrid['fallback']
    return dict(status='PASS',stats=dict(C),rows=rows,
                scope='Explicit B2 rivals, adversarial legal point-only refinement, exact dyadic patch with budget refusal; no universal solver or lower bound')

if __name__=='__main__': print(json.dumps(campaign(),indent=2))
