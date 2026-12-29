"""Batch the original mixed cutoff transpose; do not change its chain lift.
Exact coefficient inclusion and reversal; reuse original pullback operators.
"""
from check_monic_fm_bar import add,scale
from check_monic_fm_fibres import clean,grade


def lifted_rstar(X,P,F,degree=1):
    # Reduce before pulling: coefficient inclusion c=M/h kills h multiples.
    F=clean(X.H,F)
    if not F:return {}
    y=P.H.rstar(X.G,X.h,degree,F)
    Hstar={(n,1,k):-v for (n,s,k),v in y.items() if s==0 and grade(k)>=X.S.J}
    z=P.H.dstar(X.G,degree,Hstar) if Hstar else {}
    return clean(X.S,add(y,z,-1),J=X.S.J)


def parity_pair(F,reverse,pull,mod,stats):
    """Both R*F and R*tau*F; use linearity on exact eigenvectors only."""
    if not F:
        stats['zero_restrictions']=stats.get('zero_restrictions',0)+1
        return {},{}
    r=pull(F);stats['restriction_calls']=stats.get('restriction_calls',0)+1
    b=reverse(F)
    if b==F:
        stats['even_reuse']=stats.get('even_reuse',0)+1
        return r,r
    if b=={k:-v%mod for k,v in F.items() if v%mod}:
        stats['odd_reuse']=stats.get('odd_reuse',0)+1
        return r,{k:-v%mod for k,v in r.items() if v%mod}
    stats['restriction_calls']+=1
    stats['mixed_parity']=stats.get('mixed_parity',0)+1
    return r,pull(b)


def transpose(E,P,F,stats):
    X=E.X
    a={k:v for (s,k),v in F.items() if s==0};b={k:v for (s,k),v in F.items() if s==1}
    bh=clean(E.H,b)
    r,r2=parity_pair(bh,lambda y:clean(E.H,E.TC.reverse_star(y)),lambda y:lifted_rstar(X,P,y),X.h,stats)
    z=clean(E.S,scale(add(r,E.SC.reverse_star(r2)),pow(2,-1,X.h))) if r or r2 else {}
    # No target boundary is ever evaluated on the mirrored functional.
    if a:z=clean(E.S,add(z,P.S.dstar(X.G,1,clean(E.S,a))))
    u=P.T.dstar(X.h,0,clean(E.T,b)) if b else {}
    return {('x',k):X.c*v for k,v in z.items()}|{('u',k):v for k,v in u.items()}
