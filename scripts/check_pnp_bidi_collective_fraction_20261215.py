# Exact fractional witnesses for ablations of the strict collective certificate.
import json,sys,time
from pathlib import Path
import numpy as np
import sympy as sp
from scipy.optimize import linprog
from check_pnp_bidi_collective_capacity_20261215 import inventory,verify
P=Path(__file__).resolve().parent

def fractional(C,n,Y,A,requirements):
    U=sorted(set(range(n))-{r for j in Y for r in C[j]});A=sorted(A);R=[[int(r in C[j]) for j in A] for r in U];D=[[int(j in e) for j in A] for e in requirements];
    z=linprog(np.zeros(len(A)),A_eq=R,b_eq=np.ones(len(R)),A_ub=-np.array(D) if D else None,b_ub=-np.ones(len(D)) if D else None,bounds=(0,None),method='highs',options={'time_limit':5})
    if not z.success:return dict(status='NO_WITNESS',lpStatus=int(z.status))
    J=[i for i,x in enumerate(z.x) if x>1e-8];tight=[d for d in D if abs(np.dot(d,z.x)-1)<1e-7];M=sp.Matrix([[row[i] for i in J] for row in R+tight]);q,params=M.gauss_jordan_solve(sp.ones(M.rows,1));
    if params.rows:return dict(status='NO_WITNESS',reason='not basic')
    assert all(x>=0 for x in q);W=[[A[i],int(x.p),int(x.q)] for i,x in zip(J,q) if x]
    validate(C,n,Y,A,requirements,W);return dict(status='FRACTIONAL_WITNESS',weights=W,nonzeros=len(W))

def validate(C,n,Y,A,requirements,W):
    from fractions import Fraction
    X={j:Fraction(p,q) for j,p,q in W};assert len(X)==len(W) and X.keys()<=set(A) and all(x>0 for x in X.values());U=set(range(n))-{r for j in Y for r in C[j]};assert all(set(C[j])<=U for j in A)
    for r in U:assert sum(x for j,x in X.items() if r in C[j])==1
    for e in requirements:assert sum(x for j,x in X.items() if j in e)>=1

def actual():
    C=json.loads((P/'columns.json').read_text());old=json.loads((P/'selected_proofs.json').read_text())['clauses'];logs=[json.loads((P/(tag+'-transport-10k.json')).read_text()) for tag in ('full','conditioned')];E=inventory(C,192,old,logs);F=json.loads((P/'collective-frontier.json').read_text())['full'];x=next(x for x in F if x['rows']['status']!='CERT' and x['all']['status']=='CERT');v=verify(C,192,E,x['Y'],x['A'],x['all']);I=[i for i,w in x['all']['alpha'] if i>=192];assert len(I)==2
    req=[set(E[i][1]) for i in I];out={}
    for label,D in [('rows',[]),('first',[req[0]]),('second',[req[1]]),('joint',req)]:out[label]=fractional(C,192,x['Y'],x['A'],D)
    return dict(node=x['node'],choice=x['choice'],learnedIndices=I,guards=[E[i][0] for i in I],liveDomains=[sorted(set(x['A'])&e) for e in req],results=out)
if __name__=='__main__':print(json.dumps(actual()))
