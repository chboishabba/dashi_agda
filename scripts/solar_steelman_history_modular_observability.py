"""Exact finite-field Krylov observability *screen* for rationalized first-slab
leaf centres. Full modular rank certifies exact Q-rank for THAT rational matrix.
Rank shortfall modulo a prime is inconclusive. No retarded stability claim.
"""
import sympy as S

def mod(x,p):
    x=S.Rational(x); a,b=int(x.p),int(x.q)
    if b%p==0:raise ValueError('prime divides denominator')
    return a*pow(b,-1,p)%p

def rows(M,p,s=None,t=0):
    if not isinstance(M,S.MatrixBase):M=S.Matrix(M)
    out=[{} for _ in range(M.rows)]
    for (i,j),v in M.todok().items():
        if s is not None:v=S.Poly(v,s,domain=S.QQ).eval(t)
        z=mod(v,p)
        if z:out[i][j]=z
    return out,M.cols

def multiply(A,B,p):
    out=[]
    for row in A:
        z={}
        for mid,x in row.items():
            for j,y in B[mid].items():z[j]=(z.get(j,0)+x*y)%p
        out.append({j:v for j,v in z.items() if v})
    return out

def projected(A,Q,L,p,s=None,t=0):
    a,columns=rows(A,p,s,t);q,rank=rows(Q,p);l,ambient=rows(L,p)
    if columns!=len(q) or ambient!=len(a) or len(l)!=rank:
        raise ValueError('invalid leaf left inverse dimensions')
    return multiply(l,multiply(a,q,p),p)

def add_pivot(row,pivots,p):
    row=dict(row)
    while row:
        j=min(row);v=row[j]
        if j not in pivots:
            inv=pow(v,-1,p)
            pivots[j]={k:x*inv%p for k,x in row.items()}
            return True
        for k,x in pivots[j].items():row[k]=(row.get(k,0)-v*x)%p
        row={k:x for k,x in row.items() if x}
    return False

def observe(A,O,p=65537,max_steps=None):
    n=len(A);max_steps=n if max_steps is None else max_steps
    assert 0<max_steps<=n and all(0<=j<n for row in A+O for j in row)
    piv={};X=[dict(v) for v in O];ranks=[]
    for k in range(max_steps):
        fresh=sum(int(add_pivot(row,piv,p)) for row in X)
        ranks.append((k+1,len(piv),fresh))
        if len(piv)==n or fresh==0:break
        X=multiply(X,A,p)
    return dict(dimension=n,rank=len(piv),full_rank=len(piv)==n,prime=p,
                steps=len(ranks),ranks=ranks,
                status='FULL_RANK_RATIONAL_CENTRE_ONLY' if len(piv)==n
                       else 'MODULAR_RANK_SHORTFALL_INCONCLUSIVE')

def original_port_observers(a,leaf_Q,p,include_rotor=True,include_material=False):
    """Project observed original coordinates to the actual rational leaf.
    Explicit observer levels distinguish paid dissipative ports from
    material-state readback (not a physical sensor or dissipative channel).
    """
    Qrows,_=rows(leaf_Q,p);n=len(a['models'])
    assert n==48 and leaf_Q.rows==599
    i=323;j=i+4;nc=355;mom=596
    O=[dict(Qrows[k]) for k in [i]+list(range(j,j+7))]
    if include_rotor:
        base=nc+4*n
        for child in a['order'][1:]:
            parent=a['parent'][child];r={}
            for col,v in Qrows[base+child].items():r[col]=(r.get(col,0)+v)%p
            for col,v in Qrows[base+parent].items():r[col]=(r.get(col,0)-v)%p
            O.append({col:v for col,v in r.items() if v})
        r={}
        for col,v in Qrows[base].items():r[col]=(r.get(col,0)+4*v)%p
        for col,v in Qrows[mom].items():r[col]=(r.get(col,0)-v)%p
        O.append({col:v for col,v in r.items() if v})
    if include_material:
        O.extend(dict(Qrows[k]) for k in range(176,323))
    return O

def fixture():
    assert observe([{1:1},{0:1}],[{0:1}],65537,5)['full_rank']
    z=observe([{0:1},{1:1}],[{0:1}],65537,5)
    assert z['rank']==1 and z['status']=='MODULAR_RANK_SHORTFALL_INCONCLUSIVE'
    print('PASS exact modular Krylov rank and shortfall refusal')
if __name__=='__main__':fixture()
