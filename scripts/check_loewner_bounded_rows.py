"""JMD/DASHI: rank-one history decisions with incomplete visited-row sets.
Actual row labels and synchronized identities supplied by the existing oracle.
The lower/upper bounds must be certified, not guessed from samples.
"""


def opposed(row):return tuple(-v for v in row)


def rank_one(upper):
    if not upper:return False
    a=upper[0][0]
    return a!=(0,0) and all(row in (a,opposed(a)) for row,label in upper)


def signs(rows,base):
    return {(1 if row==base else -1):label for row,label in rows}


def bounded_rows(lx,ux,ly,uy,identity):
    """Return equal/distinct/unknown on certified inner and outer row sets."""
    if not set(lx)<=set(ux) or not set(ly)<=set(uy):raise ValueError('invalid row bounds')
    if not ux and not uy:return 'equal','invisible bounds'
    if (not ux and ly) or (not uy and lx):return 'distinct','invisible mismatch'
    if not lx or not ly or not rank_one(ux) or not rank_one(uy):return 'unknown','row bounds'
    a,b=ux[0][0],uy[0][0]
    unknown=False
    for q in (b,opposed(b)):
        v=identity(a,q)
        if v is False:continue
        if v is not True:unknown=True;continue
        X,Y=signs(ux,a),signs(uy,q)
        must=set(signs(lx,a))|set(signs(ly,q))
        may=set(X)&set(Y)
        if not may or not must<=may:return 'unknown','inconsistent row identity bounds'
        bad={s for s in may if X[s]!=Y[s]}
        if not bad:return 'equal','bounded rank-one labels'
        if bad&must:return 'distinct','certified active label mismatch'
        # One possible sign would disagree, but no evidence it occurs.
        # The opposite analytic orientation cannot also hold on a
        # nonzero visible history; do not make an exact sign decision.
        return 'unknown','possible active label mismatch'
    return ('unknown','row identity budget') if unknown else ('distinct','no rank-one identity')


def main():
    a=((1,0),0);na=((-1,0),2)
    b=((1,-1),0);nb=((-1,1),1)
    def same(x,y):return y==b[0]
    assert bounded_rows([a],[a,na],[b],[b],same)[0]=='equal'
    assert bounded_rows([a],[a,na],[b],[b,nb],same)[0]=='unknown'
    assert bounded_rows([a,na],[a,na],[b],[b,nb],same)[0]=='distinct'
    assert bounded_rows([a],[a,na],[b],[b,nb],lambda x,y:False)[0]=='distinct'
    assert bounded_rows([a],[a,na],[b],[b,nb],lambda x,y:None)[0]=='unknown'
    assert bounded_rows([],[],[],[],same)[0]=='equal'
    assert bounded_rows([],[],[b],[b],same)[0]=='distinct'
    assert bounded_rows([], [a], [b], [b],same)[0]=='unknown'
    print('PASS 8 incomplete-row-set equality, distinction and refusal controls')
if __name__=='__main__':main()
