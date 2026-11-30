"""Exact 384 label tower on existing B4 / B3 / D4h signed matrices.

Classical Weyl groups; reuse tetragonal_b4_a2_trialectic_bridge_audit.
This is a separate indexed B4 action, not a claim that LILA weights
carry that representation, or that B4 contains the punctured F3^2 group.
"""
from itertools import product
from tetragonal_b4_a2_trialectic_bridge_audit import B3,B4,D,embed,mul,eye

def image(g,axis):
    return tuple(row[axis] for row in g)

def coset_representatives(group,key):
    result={}
    for g in sorted(group):result.setdefault(key(g),g)
    return result

def cyclic_native_codec():
    """Re-index the *same* B4 regular action by 128 free R orbits.
    The old coset site projection is NOT retained by this new codec.
    Native rotate3 is pullback from phase c+1; choose R^{-c}g0 for
    a left-regular action by R (pullback through R^{-1}).
    """
    R=((0,1,0,0),(0,0,1,0),(1,0,0,0),(0,0,0,1))
    Ri=mul(R,R)
    unseen=set(B4);encode={}
    for orbit in range(128):
        g=min(unseen)
        for c in range(3):
            encode[(orbit//8,orbit%8,c)]=g
            unseen.remove(g);g=mul(Ri,g)
    assert not unseen
    decode={g:i for i,g in encode.items()}
    assert len(decode)==384
    for i,g in encode.items():
        assert decode[g]==i and encode[decode[g]]==g
        assert decode[mul(Ri,g)]==(i[0],i[1],(i[2]+1)%3)
    # The entire left-regular B4 action transports to the neural labels,
    # but only this selected C3 generator is identified with rotate3.
    return encode,decode,R

def audit():
    # W(B3) fixes e4; D4h inside W(B3) preserves the unoriented e3 axis.
    site=coset_representatives(B4,lambda g:image(g,3))
    lane=coset_representatives(B3,lambda g:tuple(abs(x) for x in image(g,2)))
    sites=sorted(site);lanes=sorted(lane);blocks=sorted(D)
    assert len(sites)==8 and len(lanes)==3 and len(blocks)==16
    decode={}
    for i,j,k in product(range(16),range(8),range(3)):
        g=mul(mul(site[sites[j]],embed(lane[lanes[k]])),embed(blocks[i]))
        assert g not in decode;decode[g]=(i,j,k)
    assert set(decode)==B4
    encode={v:k for k,v in decode.items()}
    for i,g in encode.items():assert decode[g]==i
    # Literal order-three cycle of e1,e2,e3, fixes e4.
    R=((0,1,0,0),(0,0,1,0),(1,0,0,0),(0,0,0,1))
    assert R in B4 and mul(mul(R,R),R)==eye(4)
    # Full transported action, not a guessed independent lane cycle.
    perm={i:decode[mul(R,g)] for i,g in encode.items()}
    assert all(perm[perm[perm[i]]]==i and perm[i]!=i for i in encode)
    fixed_sites=sum(i[1]==v[1] for i,v in perm.items())
    assert fixed_sites==96 # 2 signed e4 sites times 48 labels
    assert any(i[1]!=v[1] for i,v in perm.items())
    # A separately chosen native lane-cycle has 384 labels too, but
    # fixes the site projection for ALL labels, unlike this B4 action.
    # Also 9 does not divide 384: B4 cannot contain C3 x C3.
    assert len(B4)%9!=0
    # Check actual group-action composition for generators/representatives.
    gens=[R,((0,1,0,0),(1,0,0,0),(0,0,1,0),(0,0,0,1)),
        ((1,0,0,0),(0,1,0,0),(0,0,0,1),(0,0,1,0)),
        ((-1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1))]
    checks=0
    for g,h in product(gens,repeat=2):
        assert g in B4 and h in B4
        for i,x in encode.items():
            assert decode[mul(g,mul(h,x))]==decode[mul(mul(g,h),x)]
            checks+=1
    orbit_encode,orbit_decode,R=cyclic_native_codec()
    return dict(labels=len(encode),both_inverse_checks=2*len(encode),
        native_cyclic_codec_roundtrips=2*len(orbit_encode),native_cyclic_intertwiner_checks=len(orbit_decode),
        selected_order3_native_lane_action_identified=True,old_coset_site_projection_retained=False,
        composition_checks=checks,order3_fixed_site_labels=fixed_sites,
        order3_moved_site_labels=384-fixed_sites,C3_squared_subgroup=False,
        old_coset_native_lane_action_identified=False)




def binary_t27_native_codec():
    """Actual B4 = diagonal C2^4 semidirect permutation S4.
    State bit1 is + sign (binary balanced-trit embedding); actor bit1
    toggles sign. LEFT diagonal multiplication commutes with RIGHT
    multiplication by the selected order-three permutation.
    Inner labels 8x3 are right-C3 orbits in S4; not spatial T9 sites.
    """
    from itertools import permutations
    P={tuple(tuple(int(p[i]==j) for j in range(4)) for i in range(4))
       for p in permutations(range(4))}
    R=((0,1,0,0),(0,0,1,0),(1,0,0,0),(0,0,0,1))
    unseen=set(P);inner={}
    for i in range(8):
        g=min(unseen)
        for c in range(3):
            inner[i,c]=g;unseen.remove(g);g=mul(g,R)
    assert not unseen
    inverse_inner={g:i for i,g in inner.items()}
    def diag(mask,actor=False):
        signs=[(-1 if mask&(1<<k) else 1) if actor else
               (1 if mask&(1<<k) else -1) for k in range(4)]
        return tuple(tuple(signs[i]*int(i==j) for j in range(4)) for i in range(4))
    def encode(b,i,c):return mul(diag(b),inner[i,c])
    def decode(g):
        mask=sum((1<<i) for i,row in enumerate(g) if sum(row)==1)
        p=tuple(tuple(abs(x) for x in row) for row in g)
        return (mask,)+inverse_inner[p]
    labels=list(product(range(16),range(8),range(3)))
    assert {encode(*x) for x in labels}==B4
    for x in labels:
        g=encode(*x);assert decode(g)==x and encode(*decode(g))==g
        for mask in range(16):
            assert decode(mul(diag(mask,actor=True),g))==(x[0]^mask,x[1],x[2])
            assert mul(mul(diag(mask,actor=True),g),R)==mul(diag(mask,actor=True),mul(g,R))
        assert decode(mul(g,R))==(x[0],x[1],(x[2]+1)%3)
    return dict(labels=384,inverse_checks=768,outer_sign_squares=6144,
                right_cycle_squares=384,left_right_commutations=6144,
                actual_sign_subgroup=True,old_nonabelian_D4h_identified=False)

if __name__=="__main__":print(audit());print(binary_t27_native_codec())
