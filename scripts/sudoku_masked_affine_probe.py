from itertools import product, permutations
from collections import Counter
import numpy as np

A=np.zeros((64,64),dtype=np.int64)
for i,(r,c,d) in enumerate(product(range(4),repeat=3)):
    for q in (r*4+c,16+r*4+d,32+c*4+d,48+((r//2)*2+c//2)*4+d):
        A[q,i]=1
ps=list(permutations(range(4)))
solutions=[]
for b in product(ps,repeat=4):
    if all(len({b[r][c] for r in range(4)})==4 for c in range(4)) and all(len({b[r][c] for r in range(br,br+2) for c in range(bc,bc+2)})==4 for br in (0,2) for bc in (0,2)):
        solutions.append([(r*4+c)*4+b[r][c] for r,c in product(range(4),repeat=2)])
assert len(solutions)==288
solutions=np.array(solutions)
rng=np.random.default_rng(369)
counts=Counter()
seeds={2:[],3:[]}

def residue_support(co,p):
    bits={0}
    for a in co:
        bits |= {(v+int(a))%p for v in bits}
    return bits

def check(co,rhs,p,ids,expected):
    if rhs not in residue_support(co,p):
        assert not len(expected)
        return 1,0
    forced=0
    for j in np.flatnonzero(co):
        rest=residue_support(np.delete(co,j),p)
        zero=rhs in rest
        one=(rhs-int(co[j]))%p in rest
        if zero!=one:
            assert all((ids[j] in s)==one for s in expected)
            forced+=1
    return 0,forced

for seed in range(512):
    mask=rng.random(64)<(.48+.005*(seed%80))
    if seed%2==0:mask[solutions[seed%288]]=True
    ids=np.flatnonzero(mask)
    B=A[:,ids]; b=np.ones(64,dtype=np.int64)
    expected=solutions[np.all(mask[solutions],axis=1)]
    for p in (2,3):
        # Reopen the last four previous equation seeds on the new mask.
        for w in seeds[p][-4:]:
            co=w@B%p;rhs=int(w@b%p)
            contradiction,forced=check(co,rhs,p,ids,expected)
            counts[p,'transport_checks']+=1
            counts[p,'transport_productive']+=bool(contradiction or forced)
        M=np.column_stack([B,b,np.eye(64,dtype=np.int64)])%p
        row=0
        for j in range(len(ids)):
            inds=np.flatnonzero(M[row:,j])
            if not len(inds):continue
            k=row+inds[0];M[[row,k]]=M[[k,row]]
            M[row]=(M[row]*pow(int(M[row,j]),-1,p))%p
            for i in range(64):
                if i!=row and M[i,j]:M[i]=(M[i]-M[i,j]*M[row])%p
            row+=1
            if row==64:break
        for eq in M:
            w=eq[len(ids)+1:];co=eq[:len(ids)];rhs=int(eq[len(ids)])
            assert np.array_equal(w@B%p,co) and int(w@b%p)==rhs
            contradiction,forced=check(co,rhs,p,ids,expected)
            counts[p,'rows']+=1
            counts[p,'contradictions']+=contradiction
            counts[p,'forced_coordinates']+=forced
            if contradiction or forced:seeds[p].append(w.copy())
            if contradiction:
                signed=np.where(w>p//2,w-p,w)
                if not np.any(signed@B) and signed@b:
                    counts[p,'real_duals']+=1
print('masks=512',dict(counts))
