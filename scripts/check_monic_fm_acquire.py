"""Original FM marked acquisition with exact p-adic residual reopening.
Paper 11/#1548 original witness and negative certificate; #1597 pullback tower.
No whole-basis scan or dense Smith. Resource limits are never obstructions.
"""
from itertools import product
from random import Random
from time import monotonic
from check_monic_fm_pullback import MixedPullback, all_keys
from check_monic_fm_fibres import Mixed, clean, diff
from check_monic_fm_bar import add


class Resource(Exception):pass


def tidy(A,m):return {k:v%m for k,v in A.items() if v%m}
def pair(A,B,m):return sum(v*B.get(k,0) for k,v in A.items())%m


def solve_mod(equations,mod,p=5,cap=500000):
    """Exact sparse elimination over Z/p^N. Nonunit rows remain coupled.
    Unit pivots are reconstructed after all deeper residue constraints solve.
    A result of None means impossible, not exhausted resources.
    """
    def go(E,m):
        E=[(tidy(a,m),b%m) for a,b in E];stack=[];work=0
        while True:
            if any(not a and b for a,b in E):return None
            E=[(a,b) for a,b in E if a]
            if not E:out={};break
            if sum(len(a) for a,b in E)>cap:raise Resource('elimination fill cap')
            possible=[i for i,(a,b) in enumerate(E) if any(v%p for v in a.values())]
            if not possible:
                if any(b%p for a,b in E):return None
                out=go([({k:v//p for k,v in a.items()},b//p) for a,b in E],m//p)
                if out is None:return None
                break
            i=min(possible,key=lambda i:len(E[i][0]));A,b=E.pop(i)
            j=min((k for k,v in A.items() if v%p),key=lambda k:sum(k in a for a,b in E))
            inv=pow(A.pop(j),-1,m);A=tidy({k:v*inv for k,v in A.items()},m);b=b*inv%m
            stack.append((j,A,b));new=[]
            for a,t in E:
                if j in a:
                    v=a.pop(j);a=tidy(add(a,A,-v),m);t=(t-v*b)%m
                    work+=len(A)+len(a)
                    if work>cap*16:raise Resource('elimination arithmetic cap')
                new.append((a,t))
            E=new
        for j,A,b in reversed(stack):
            v=(b-pair(A,out,m))%m
            if v:out[j]=v
        return out
    E=[(dict(a),b) for a,b in equations]
    out=go(E,mod)
    if out is not None:assert all(pair(a,out,mod)==b%mod for a,b in E)
    return out


def acquire(column,row,rhs,mod,h,*,max_rows=64,max_rounds=12,max_nnz=100000,seed_rows=1,batch=4):
    """Solve retained rows; replay original witness; reopen violated rows only.
    row(r) must be the COMPLETE reverse incidence of original column().
    A separator supported on acquired rows is checked against that incidence.
    """
    rhs=tidy(rhs,mod);support={};cached={};history=[];pending=list(rhs)[:seed_rows]
    c=mod//h
    def report(status,**extra):
        return dict(status=status,rounds=history,rows=len(support),columns=len(cached),**extra)
    try:
        for turn in range(max_rounds):
            for r in pending:
                if r in support:continue
                if len(support)>=max_rows:raise Resource('row cap')
                support[r]=tidy(row(r),mod)
            nnz=sum(len(a) for a in support.values())
            if nnz>max_nnz:raise Resource('incidence cap')
            E=[(a,rhs.get(r,0)) for r,a in support.items()]
            w=solve_mod(E,mod,cap=max_nnz)
            hist={'rows':len(support),'incidences':nnz,'projected_variables':len(set(k for a in support.values() for k in a))}
            history.append(hist)
            if w is None:
                # Exact finite character separation. h may have several p-layers.
                dual={}
                for r,a in support.items():
                    for k,v in a.items():dual.setdefault(k,{})[r]=v
                mark={r:rhs[r] for r in support if r in rhs}
                b=None;level=c
                while level<mod and b is None:
                    b=solve_mod([(a,0) for a in dual.values()]+[(mark,level)],mod,cap=max_nnz)
                    level*=5
                assert b is not None
                # Re-pair with all pulled columns and replay those original columns.
                assert all(pair(a,b,mod)==0 for a in dual.values()) and pair(rhs,b,mod)!=0
                for k,a in dual.items():
                    if k not in cached:cached[k]=tidy(column(*k),mod)
                    assert pair(cached[k],b,mod)==0
                return report('NONMEMBER',certificate=b,mark_pair=pair(rhs,b,mod))
            residual=rhs.copy()
            for k,v in w.items():
                if k not in cached:cached[k]=tidy(column(*k),mod)
                residual=tidy(add(residual,cached[k],-v),mod)
            assert not any(r in support for r in residual)
            hist.update(witness_terms=len(w),residual_rows=len(residual))
            if not residual:return report('MEMBER',witness=w)
            # Deterministic order: prefer remaining marked rows, then other residuals.
            pending=sorted(residual,key=lambda r:(r not in rhs,repr(r)))[:batch]
        return report('UNKNOWN_RESOURCE',reason='round cap',pending=pending)
    except Resource as e:return report('UNKNOWN_RESOURCE',reason=str(e),pending=pending)


def check():
    rng=Random(369);nchecks=0
    for p in (2,3,5):
        for N in (1,2,3):
            m=p**N
            for _ in range(12):
                n,r=2,3
                E=[({j:rng.randrange(m) for j in range(n)},rng.randrange(m)) for _ in range(r)]
                got=solve_mod(E,m,p)
                expected=any(all(pair(a,dict(enumerate(x)),m)==b for a,b in E) for x in product(range(m),repeat=n))
                assert (got is not None)==expected;nchecks+=1
    # Coupled lift: a low-layer choice x=0 cannot satisfy the second row.
    assert solve_mod([({'x':1,'y':5},0),({'x':1},5)],25)=={'y':4,'x':5}
    for rhs,status in [({0:25,1:25},'MEMBER'),({0:25,1:50},'NONMEMBER')]:
        C={('x',0):{0:25,1:25}};R={i:{k:v[i] for k,v in C.items() if i in v} for i in (0,1)}
        out=acquire(lambda o,k:C[o,k],lambda r:R[r],rhs,125,5,max_rounds=4)
        assert out['status']==status;nchecks+=1
    # Run the actual mixed original FM receiver on a nonzero produced image.
    X=Mixed(25,5,5);P=MixedPullback(X)
    # A boundary column is guaranteed to admit a witness. Keep only a nonzero
    # coefficient-h multiple so it lies in the original marked RHS domain.
    for k in all_keys(X.T,X.h,0):
        rhs=tidy({r:X.c*v for r,v in X.column('u',k).items()},X.M)
        if rhs:break
    out=acquire(X.column,P.row,rhs,X.M,X.h,max_rows=20,max_rounds=6,max_nnz=20000)
    assert out['status']!='NONMEMBER'
    if out['status']=='MEMBER':nchecks+=1
    print('PASS',nchecks,'modular/brute, residual and source controls; actual-image acquisition',out['status'])


def diagnostic():
    X=Mixed(125,25,5);P=MixedPullback(X);t=monotonic()
    mark=X.H.primitive_candidate(5,32)
    assert mark and not diff(X.H,5,mark)
    rhs={(1,k):X.c*v for k,v in mark.items()}
    print('candidate mark terms',len(mark),'ranks',X.dimensions(),flush=True)
    out=acquire(X.column,P.row,rhs,125,5,max_rows=8,max_rounds=3,max_nnz=20000,seed_rows=1,batch=2)
    print('diagnostic',out['status'],out['rounds'],'rows',out['rows'],'forward columns',out['columns'],
          'pull candidates',P.S.candidates+P.H.candidates+P.T.candidates,
          'confirmed',P.S.confirmed+P.H.confirmed+P.T.confirmed,'seconds',round(monotonic()-t,3),flush=True)
    # Even a separator here would refer only to the candidate diagnostic mark.
    return out

if __name__=='__main__':
    import sys
    check() if '--diagnostic' not in sys.argv else diagnostic()
