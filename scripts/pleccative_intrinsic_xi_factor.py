"""Construct a literal source candidate for selected W from actual xi.

No guessed xi matrix: use original Alignment.real_lift(MM('l',1)).
Find a Golay sextet alignment by ordered umbral heptad incidence.
A signed monomial factor then reduces the remaining Hadamard blocks.
Retain actual source-word relations and sign section in final recognition.
"""
from sympy import Matrix, eye
from scripts.check_x369_concrete_leech_golay_glue import golay
from scripts.check_pleccative_intrinsic_leech_ramification import BLOCKS,numerator
from scripts.check_pleccative_intrinsic_leech_normalizer import signed_matrix,permute_mask
from time import monotonic

def support_blocks(r):
    assert r.shape==(24,24)
    remaining=set(range(24));out=[]
    while remaining:
        i=min(remaining)
        b=tuple(j for j in range(24) if r[i,j])
        if len(b)!=4 or not set(b)<=remaining or i not in b:
            raise ValueError('actual xi lacks four-coordinate blocks')
        for j in b:
            assert tuple(k for k in range(24) if r[j,k])==b
            assert all(abs(2*r[j,k])==1 for k in b)
        out.append(b);remaining-=set(b)
    assert len(out)==6
    return tuple(out)

def align_sextets(src,dst):
    # Reuse the original umbral heptad / unique octad incidence argument.
    # An ordered six-subset of an octad plus one point outside determines
    # a unique M24 map. Verify every extension and all Golay words.
    code=golay();octads=sorted(g for g in code if g.bit_count()==8)
    known=dict(zip((*src[0],*src[1][:2],src[2][0]),
                   (*dst[0],*dst[1][:2],dst[2][0])))
    while len(known)<24:
        mask=sum(1<<i for i in known)
        pairs=[]
        for x in octads:
            k=x&mask
            if k.bit_count()<5:continue
            yk=sum(1<<j for i,j in known.items() if k>>i&1)
            ys=[y for y in octads if y&yk==yk]
            assert len(ys)==1
            y=ys[0]
            assert all(bool(x>>i&1)==bool(y>>j&1) for i,j in known.items())
            pairs.append((x,y))
        unused=set(range(24))-set(known)
        targets=set(range(24))-set(known.values())
        new={}
        for i in unused:
            key=tuple(x>>i&1 for x,y in pairs)
            a=[k for k in unused if tuple(x>>k&1 for x,y in pairs)==key]
            b=[j for j in targets if tuple(y>>j&1 for x,y in pairs)==key]
            assert len(a)==len(b)
            if len(a)==1:new[i]=b[0]
        assert new
        known.update(new)
    p=tuple(known[i] for i in range(24))
    assert {permute_mask(x,p) for x in code}==code
    assert {frozenset(p[i] for i in b) for b in src}=={frozenset(b) for b in dst}
    return p

def monomial_data(r):
    p=[];mask=0
    for j in range(24):
        col=[i for i in range(24) if r[i,j]]
        if len(col)!=1 or abs(r[col[0],j])!=1:return None
        i=col[0];p.append(i)
        if r[i,j]<0:mask|=1<<i
    if len(set(p))!=24:return None
    p=tuple(p);code=golay()
    if mask not in code or {permute_mask(x,p) for x in code}!=code:return None
    return p,mask

def factor(r):
    """Exact W = L J r J^-1 S, with L,J,S signed Golay monomial."""
    target=numerator()/2
    src=support_blocks(r)
    # For a sextet, every pair of tetrads forms an octad.
    code=golay()
    masks=[sum(1<<i for i in b) for b in src]
    assert all(a|b in code for i,a in enumerate(masks) for b in masks[i+1:])
    p=align_sextets(src,BLOCKS)
    j=signed_matrix(p,0);rj=j*r*j.T
    # In each Hadamard block, its four row sign patterns and negatives
    # exhaust one parity class. A column sign flips that class exactly
    # when its intersection with the tetrad has odd cardinality.
    def parity_rows(m,b):
        vals={sum(m[i,k]<0 for k in b)%2 for i in b}
        assert len(vals)==1
        return next(iter(vals))
    parity=[parity_rows(target,b)^parity_rows(rj,b) for b in BLOCKS]
    for s in sorted(code):
        if [sum(s>>i&1 for i in b)%2 for b in BLOCKS]!=parity:continue
        sm=signed_matrix(tuple(range(24)),s)
        l=target*sm*rj.T
        data=monomial_data(l)
        if data is not None:
            assert l*j*r*j.T*sm==target
            return data,(p,0),(tuple(range(24)),s)
    raise ValueError('no Golay-admissible monomial factor of actual xi')

def source_candidate(f,deadline,checked):
    from mmgroup import MM,AutPL,GCode,GcVector
    def word(data):
        p,s=data
        mapped=[f.p[p[f.inv[j]]] for j in range(24)]
        mask=permute_mask(s,f.p)
        a=MM(AutPL(0,mapped));b=MM('y',GCode(GcVector(mask)))
        target=signed_matrix(p,s)
        for w in (a*b,b*a):
            try:return checked(w,target)[0]
            except ValueError:pass
        raise ValueError('actual monomial factor recognition failed')
    xi=MM('l',1)
    r,_=f.real_lift(xi,deadline)
    # Real lift is defined up to sign. A factor identity is checked up
    # to this same retained global sign in the final actual source word.
    if r.trace()==12:r=-r
    l,j,s=factor(r)
    lw,jw,sw=map(word,(l,j,s))
    # Source representation acts on the right. Verify the actual
    # composition, including inverse conventions, instead of assuming it.
    candidates=(sw*jw**-1*xi*jw*lw,lw*jw*xi*jw**-1*sw)
    for candidate in candidates:
        if monotonic()>=deadline:raise TimeoutError('intrinsic word budget')
        try:
            g,receipt=checked(candidate,numerator()/2)
            receipt.update(factors=dict(left=l,alignment=j,right_sign=s),
                           actual_xi_word=str(xi))
            return g,receipt
        except ValueError:pass
    raise ValueError('actual xi factor source word not recognized')
