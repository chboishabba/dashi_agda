"""Actual original E8 Smith normalizer reference-lift audit.

Parse only the literal linear integer expressions in the original Agda
owners; no eval, no arbitrary source execution. Original source terms
remain authoritative. The chosen reference lift is not a group action:
its composition residual and dependent zero branches must be retained.
"""
from pathlib import Path
from itertools import product
import re
from sympy import Matrix, eye, zeros
ROOT=Path(__file__).resolve().parents[1]
BASE=ROOT/'DASHI/Cognition/Teleodynamics'

def linear_matrix(path,name):
    raw=path.read_text().split(name+' (v8 ',1)[1].splitlines()[1:9]
    var='abcdefgh'
    def parse(s):
        tokens=iter(re.findall(r'-\[1\+|\]|\(|\)|\+|\*|\d+|[a-h]',s))
        def expr():
            a=next(tokens)
            if a in var:return eye(8)[var.index(a),:]
            assert a=='('
            a=next(tokens)
            if a=='+':r=int(next(tokens))
            elif a=='-[1+':
                r=-1-int(next(tokens));assert next(tokens)==']'
            else:
                # The first expression token is already consumed.
                r=inner(a)
                op=next(tokens);b=expr()
                r=r+b if op=='+' else r*b
            assert next(tokens)==')'
            return r
        def inner(a):
            if a in var:return eye(8)[var.index(a),:]
            assert a=='('
            a=next(tokens)
            if a=='+':r=int(next(tokens))
            elif a=='-[1+':
                r=-1-int(next(tokens));assert next(tokens)==']'
            else:
                r=inner(a);op=next(tokens);b=expr()
                r=r+b if op=='+' else r*b
            assert next(tokens)==')'
            return r
        return expr()
    return Matrix.vstack(*(parse(s) for s in raw))

def mod(x):return x.applyfunc(lambda a:int(a)%3)

def certify():
    s=linear_matrix(BASE/'T5E8RamifiedHistoryExact.agda','smith')
    t=linear_matrix(BASE/'T5E8RamifiedHistoryExact.agda','unSmith')
    assert s*t==eye(8)
    c=Matrix(8,8,lambda i,j: int(j==2*(i%4)+1) if i<4
                        else int(j==2*(i%4))-int(j==2*(i%4)+1))
    ci=c.inv();assert all(a.q==1 for a in ci)
    names=('centralAZ','centralBZ','normalizerZ','inverseAZ','inverseBZ','inverseNZ')
    phase=eye(12)
    for i in range(4,12):phase[i,i-4]=-1
    lifts=[];acts=[];matrices={}
    for k,name in enumerate(names):
        m=mod(c*s*linear_matrix(BASE/'T5E8NormalizerHistoryExact.agda',name)*t*ci)
        a,b=m[:4,:4],m[4:,:4];e=-1 if k in (2,5) else 1
        assert m[:4,4:]==zeros(4) and m[4:,4:]==mod(e*a)
        v=b if e==1 else mod(-a-b)
        l=m.row_join(zeros(8,4)).col_join(zeros(4).row_join(v).row_join(a))
        assert mod(l*phase)==mod((phase if e==1 else phase**2)*l)
        lifts.append(l);acts.append(m)
        matrices[name]=dict(A=a.tolist(),B=b.tolist(),C=v.tolist())
    residues=[]
    for k in range(3):
        r=mod(lifts[k+3]*lifts[k]-eye(12))
        assert r[:8,:]==zeros(8,12) and r[8:,4:]==zeros(4,8)
        assert r!=zeros(12)
        residues.append(r[8:,:4].tolist())
    # Full original finite relative carrier (no sampling).
    def count(x):return sum(x[i]==x[i+4]==0 for i in range(4))
    def trace(x):return sum(x[i]**2 for i in range(4))%3
    totals=[]
    for a in acts[:3]:
        rows=a.tolist();changes=traces=lost=0
        for x in product(range(3),repeat=8):
            y=tuple(sum(int(v)*w for v,w in zip(r,x))%3 for r in rows)
            changes+=count(x)!=count(y)
            traces+=trace(x)!=trace(y)
            lost+=trace(x)==0 and trace(y)!=0
        totals.append((changes,traces,lost))
    assert totals==[(2208,3888,1458),(2376,4374,1782),(1296,2916,1296)]
    return dict(matrices=matrices,inverse_reference_residuals=residues,
                full_relative_state_checks=3*3**8,zero_and_trace_changes=totals,
                canonical_group_action_claimed=False,kernel_checked=False)

if __name__=='__main__':
    print(certify())
