"""Adaptive signed Krylov moment witness: exact inertia, capped affine powers."""
from fractions import Fraction
from math import lcm
from random import Random
from check_pnp_affine_normal_components import (canon, chart, lift, restrict,
    simplify, satisfies, split, reopen, Budget, Exhausted, solve as normal_solve)
from check_pnp_adaptive_signed_escape import add, point
from check_pnp_partial_quotient import gated, mass, positive_point, solve as partial


def product(A,C,B,width):
    T={}
    for P,w in A.items():
        for Q,z in C.items():
            B.pay('moment_intersection');add(T,canon(P+Q),w*z)
            if len(T)>width:return None
    return T


def direction(H,B):
    """Exact rational congruence; returns positive direction or nonpositive inertia."""
    A=[[Fraction(x) for x in row] for row in H];history=[]
    while A:
        n=len(A);B.pay('inertia_scan',n*n)
        p=next((i for i in range(n) if A[i][i]>0),None)
        if p is not None:v=[Fraction(i==p) for i in range(n)];break
        pair=next(((i,j) for i in range(n) if A[i][i]==0 for j in range(n) if A[i][j]),None)
        if pair is not None:
            i,j=pair;b=A[i][j];v=[Fraction(0)]*n
            v[j]=1 if b>0 else -1;v[i]=1+abs(A[j][j])/abs(b);break
        p=next((i for i in range(n) if A[i][i]<0),None)
        if p is None:return None
        I=[i for i in range(n) if i!=p];a=A[p][p];r=[A[p][i]/a for i in I]
        history.append((p,r));B.pay('inertia_elimination',n*n)
        A=[[A[i][j]-A[i][p]*r[k] for k,j in enumerate(I)] for i in I]
    else:return None
    for p,r in reversed(history):v.insert(p,-sum(a*b for a,b in zip(r,v)))
    B.pay('inertia_receipt',len(v)**2)
    g=lcm(*(x.denominator for x in v));v=[int(x*g) for x in v]
    assert sum(H[i][j]*a*b for i,a in enumerate(v) for j,b in enumerate(v))>0
    return v


def moment_point(n,M,H,B,width=256,degree=4):
    Q=gated(M,H,B,width)
    if len(Q)>width:return None
    powers=[{():1},Q];mom=[1<<n,mass(n,Q,(),B)]
    for d in range(degree+1):
        B.pay('moment_stage')
        while len(powers)<=2*d+1:
            T=product(powers[-1],Q,B,width)
            if T is None:return None
            powers.append(T);mom.append(mass(n,T,(),B))
        v=direction([[mom[i+j+1] for j in range(d+1)] for i in range(d+1)],B)
        if v is None:continue
        # Keep the polynomial in the moment basis, not an expanded square chart.
        w=[0]*(2*d+2);B.pay('polynomial_product',len(v)**2)
        for i,a in enumerate(v):
            for j,b in enumerate(v):w[i+j+1]+=a*b
        def energy(P):
            return sum(c*mass(n,powers[i],P,B) for i,c in enumerate(w) if c)
        c=sum(a*b for a,b in zip(w,mom));assert c>0
        P=();y=0
        for i in range(n):
            A=canon(P+((1<<i,0),));q=energy(A)
            if q>0:P=A;c=q
            else:P=canon(P+((1<<i,1),));y|=1<<i;c-=q
            assert c>0
        z=point(M,y);assert z>0 and satisfies(y,(),H) and point(Q,y)>0
        B.pay('moment_admission');B.pay('moment_degree',d)
        return y,z,()
    return None



def coherent_point(n,M,H,B,width=256):
    """Independent source-domain amplitudes, not just powers of Q.
    Exact positive direction in the supplied domain span; otherwise UNKNOWN.
    Reuse the original affine mass, gate, inertia and witness consumers.
    """
    Q=gated(M,H,B,width)
    domains=sorted(set(Q)|set(H)|{()},key=lambda A:(len(A),A))
    R=len(domains)
    if R>width:return None
    B.pay('coherent_matrix',R*R)
    G=[[0]*R for _ in domains]
    pairs=[]
    for i,A in enumerate(domains):
        for j in range(i+1):
            B.pay('coherent_intersection')
            C=canon(A+domains[j])
            if C is None:continue
            G[i][j]=G[j][i]=mass(n,Q,C,B)
            pairs.append((i,j,C))
    v=direction(G,B)
    if v is None:return None
    # Reuse intersections for every prefix. No expansion of higher powers
    # or enumeration of original assignments. Off-diagonal terms are paid.
    square={}
    for i,j,C in pairs:
        B.pay('coherent_pair')
        add(square,C,v[i]*v[j]*(1 if i==j else 2))
    def energy(P):
        z=0
        for A,w in square.items():
            B.pay('coherent_prefix_intersection')
            C=canon(A+P)
            if C is not None:z+=w*mass(n,Q,C,B)
        return z
    c=energy(())
    assert c>0
    P=();y=0
    for i in range(n):
        A=P+((1<<i,0),)
        q=energy(A)
        if q>0:P=A;c=q
        else:P=P+((1<<i,1),);y|=1<<i;c-=q
        assert c>0
    assert point(Q,y)>0 and satisfies(y,(),H) and point(M,y)>0
    B.pay('coherent_admission')
    return y,point(M,y),()



def restricted_terms(n,C,psi,B):
    out={}
    for A,w in psi.items():
        B.pay('ternary_normal_restrict',max(1,n*n))
        add(out,canon(C+A),w)
    return out


def low_rank_normals(n,C,psi,B):
    """Paid independent source normals modulo the selected affine chart.
    Return only a complete basis with 2**rank <= 2*(n+1).
    None means this sufficient route is unavailable, not UNSAT.
    """
    span=canon(tuple((a,0) for a,_ in C))
    forms=[]
    for A in restricted_terms(n,C,psi,B):
        for a,_ in A:
            B.pay('ternary_normal_chart',max(1,n*n))
            ext=canon(span+((a,0),))
            assert ext is not None
            if len(ext)>len(span):
                forms.append(a);span=ext
                if 1<<len(forms)>2*(n+1):return None
    return forms


def normal_core(n,C,psi,score,energy,Q,B):
    """Find a certified low-normal-rank core, allowing a high-rank tail.
    Use exact tail energy, not the heuristic term ordering, for admission.
    """
    local=restricted_terms(n,C,psi,B)
    span=canon(tuple((a,0) for a,_ in C));forms=[]
    priorities=[]
    for A,c in local.items():
        norm=-mass(n,Q,A,B);assert norm>=0
        if norm==0:continue
        priorities.append((c*c*norm,A,c))
    tail={A:c for _,A,c in priorities}
    for _,A,c in sorted(priorities,reverse=True):
        ext=span;new=[]
        for a,_ in A:
            B.pay('ternary_normal_core',max(1,n*n))
            nxt=canon(ext+((a,0),));assert nxt is not None
            if len(nxt)>len(ext):new.append(a);ext=nxt
            if 1<<(len(forms)+len(new))>n+1:break
        else:
            span=ext;forms+=new;tail.pop(A)
    square=product(tail,tail,B,max(1,len(tail)**2));assert square is not None
    loss=-energy(square,C);assert loss>=0
    if (score-loss)*2*(n+1)>=score*(1<<len(forms)):
        return forms,loss
    return None


def demanded_cylinder_correction(n,C,score,energy,psi,square,Q,B,forms=None,complete=True,target=None):
    """Find an affine-chart prefix with gain >= score/(2*(n+1)).
    Only positive energy prunes; signed correlation is never a support test.
    Returns one actual correction, or None for this chart and threshold.
    """
    if score<=0:return None
    threshold=Fraction(score,2*(n+1)) if target is None else Fraction(target)
    assert threshold>0
    pivots={a.bit_length()-1 for a,b in C}
    if forms is None:forms=[1<<i for i in range(n) if i not in pivots]
    stack=[(C,score,0)]
    while stack:
        P,g,k=stack.pop()
        B.pay('ternary_cylinder_visit')
        if g<threshold:continue
        norm=-mass(n,Q,P,B)
        assert norm>0
        corr=-energy(psi,P)
        coefficient=Fraction(corr,norm)
        gain=corr*coefficient
        assert 0<=gain<=g
        if gain>=threshold:return P,coefficient,gain
        if k==len(forms):
            if complete:raise AssertionError('constant-fibre gain must equal energy')
            continue
        A=canon(P+((forms[k],0),))
        D=canon(P+((forms[k],1),))
        assert A is not None and D is not None
        left=-energy(square,A);right=g-left
        assert left>=0 and right>=0
        # Demand only children whose exact energy can pay for admission.
        children=sorted(((A,left,k+1),(D,right,k+1)),key=lambda p:p[1])
        for child in children:
            if child[1]>=threshold:stack.append(child)
    return None


def solve_psd(G,b,B,target=None):
    """Fraction-free augmented PSD elimination; reject low gain before backsolve.
    Positive pivots and exact signed divisions retain the original span.
    G may be rational; the production weighted Gram has integer entries.
    """
    n=len(b)
    B.pay('ternary_block_scale',n*n+n)
    L=lcm(*(Fraction(z).denominator for row in G for z in row))
    D=lcm(*(Fraction(z).denominator for z in b))
    A=[[int(L*Fraction(z)) for z in row] for row in G]
    c=[int(D*Fraction(z)) for z in b];I=list(range(n));history=[]
    prev=1;residual=0
    def exact_div(x,d):
        q,r=divmod(x,d)
        assert r==0 and q*d==x
        return q
    while I:
        B.pay('ternary_block_pivot',len(I)**2)
        j=next((j for j,a in enumerate(A) if a[j]>0),None)
        if j is None:
            assert not any(c) and not any(z for row in A for z in row)
            break
        p=A[j][j];J=[i for i in range(len(I)) if i!=j]
        history.append((I[j],p,c[j],[(I[i],A[j][i]) for i in J]))
        B.pay('ternary_block_eliminate',len(J)**2+len(J)+1)
        residual=exact_div(p*residual-c[j]*c[j],prev)
        nc=[exact_div(p*c[i]-A[i][j]*c[j],prev) for i in J]
        A=[[exact_div(p*A[i][k]-A[i][j]*A[j][k],prev) for k in J] for i in J]
        c=nc;I=[I[i] for i in J];prev=p
    num=-L*residual;den=D*D*prev
    assert num>=0 and den>0
    B.pay('ternary_block_gain')
    if target is not None:
        t=Fraction(target)
        if num*t.denominator<t.numerator*den:
            B.pay('ternary_block_gain_refusal')
            return None
    y=[Fraction(0)]*n
    for j,p,v,row in reversed(history):
        B.pay('ternary_block_backsolve',1+len(row))
        y[j]=Fraction(v-sum(z*y[i] for i,z in row),p)
    x=[Fraction(L,D)*z for z in y]
    B.pay('ternary_block_verify',n*n+n)
    assert all(sum(a*z for a,z in zip(row,x))==v for row,v in zip(G,b))
    assert sum(a*z for a,z in zip(b,x))==Fraction(num,den)
    return x


def width_admitted_block(n,C,psi,score,energy,Q,B,width,target=None):
    """Project on affordable restricted dictionary columns, not a fine grid.
    First use existing columns (zero new width); then paid spare columns.
    No gain guarantee if the admitted span misses important energy.
    """
    target=Fraction(score,2*(n+1)) if target is None else Fraction(target)
    candidates={}
    for A in psi:
        B.pay('ternary_block_restrict',max(1,n*n))
        D=canon(C+A)
        if D is None or D in candidates:continue
        norm=-mass(n,Q,D,B)
        assert norm>=0
        if norm:
            corr=-energy(psi,D)
            candidates[D]=(norm,corr,Fraction(corr*corr,norm))
    existing=sorted(A for A in candidates if A in psi)
    fresh=sorted((A for A in candidates if A not in psi),key=lambda A:(candidates[A][2],A),reverse=True)
    extra=fresh[:max(0,width-len(psi))]
    charts=[existing]
    if extra:charts.append(existing+extra)
    for domains in charts:
        if not domains:continue
        k=len(domains);B.pay('ternary_block_matrix',k*k)
        b=[candidates[A][1] for A in domains]
        G=[[Fraction(0)]*k for _ in domains]
        for i,A in enumerate(domains):
            G[i][i]=candidates[A][0]
            for j in range(i):
                B.pay('ternary_block_intersection',max(1,n*n))
                D=canon(A+domains[j])
                if D is not None:G[i][j]=G[j][i]=-mass(n,Q,D,B)
        x=solve_psd(G,b,B,target=target)
        if x is None:continue
        gain=sum(a*z for a,z in zip(b,x))
        assert 0<=gain<=score
        if gain>=target:
            correction={A:z for A,z in zip(domains,x) if z}
            assert len(set(psi)|set(correction))<=width
            return correction,gain
    return None


def coface_reduce(n,psi,B):
    """Exact signed coface and complementary half-flat reduction."""
    out=dict(psi)
    while True:
        groups={}
        for A,w in out.items():
            B.pay('ternary_coface_group',1+len(A))
            groups.setdefault((tuple(a for a,b in A),w),[]).append(A)
        pair=next((sorted(g)[:2] for g in groups.values() if len(g)>=2),None)
        if pair is not None:
            A,C=pair;w=out[A]
            B.pay('ternary_coface_union',max(1,n*n))
            H,=simplify((A,C),B)
            assert len(H)+1==len(A)
            del out[A];del out[C];add(out,H,w)
            continue
        reduced=False
        for A,v in sorted(out.items()):
            for H,w in sorted(out.items()):
                B.pay('ternary_coface_complement_probe')
                if len(A)!=len(H)+1 or v!=-w:continue
                B.pay('ternary_coface_complement',max(1,n*n))
                if canon(H+A)!=A:continue
                # In H, exactly one independent binary normal remains.
                for a,b in A:
                    B.pay('ternary_coface_normal',max(1,n*n))
                    C=canon(H+((a,b^1),))
                    if C is None:continue
                    assert len(C)==len(A) and canon(C+A) is None
                    break
                else:raise AssertionError('missing complementary fibre')
                del out[A];del out[H];add(out,C,w)
                reduced=True;break
            if reduced:break
        if not reduced:return out


def primal_support_point(n,F,psi,B):
    """A charged primal chart exit on an actual enclosing affine term."""
    for H in sorted(psi,key=lambda A:(len(A),A)):
        B.pay('ternary_primal_envelope',max(1,n*n))
        d=n-len(H)
        if 1<<d>(n+1)**2:continue
        contained=True
        for A in psi:
            B.pay('ternary_primal_containment',max(1,n*n))
            if canon(H+A)!=A:contained=False;break
        if not contained:continue
        B.pay('ternary_primal_chart',max(1,n*n))
        u,V=chart(n,H)
        cost=max(1,n*(d+1)+sum(len(A)+1 for A in F)*n)
        for x in range(1<<d):
            B.pay('ternary_primal_point',cost)
            y=lift(u,V,x)
            if satisfies(y,(),F):
                B.pay('ternary_primal_admission')
                return y,1,()
        return None
    return None


def alternate_chart_correction(n,charts,best,score,psi,square,energy,Q,B,width):
    """Keep the original max-chart gain target while changing chart.
    First try all affordable exact projectors, then collective or single
    cylinder corrections. No change of source, weight, or progress law.
    """
    target=Fraction(score,2*(n+1))
    eligible=sorted(((g,C) for C,g in charts.items() if C!=best and g>=target),reverse=True)
    for g,C in eligible:
        out=dict(psi)
        for A,w in psi.items():
            B.pay('ternary_alternate_project',max(1,n*n))
            add(out,canon(C+A),-w)
        out=coface_reduce(n,out,B)
        if len(out)<=width:
            B.pay('ternary_alternate_exact')
            return out,g
    for g,C in eligible:
        block=width_admitted_block(n,C,psi,g,energy,Q,B,width,target=target)
        if block is not None:
            correction,gain=block;out=dict(psi)
            for A,a in correction.items():add(out,A,-a)
            B.pay('ternary_alternate_block')
            return coface_reduce(n,out,B),gain
        if len(psi)<width:
            q=demanded_cylinder_correction(n,C,g,energy,psi,square,Q,B,target=target)
            if q is not None:
                A,a,gain=q;out=dict(psi);add(out,A,-a)
                B.pay('ternary_alternate_cylinder')
                return coface_reduce(n,out,B),gain
    return None


def ternary_pair_point(n,F,B,width=256,neutral_free=False,trace=None,cofaces=True):
    """Paid original violation-domain correction, witness or UNKNOWN.
    All masks preserve satisfying amplitudes. With neutral_free, zero-weight
    one-violation assignments need not retain their amplitudes.
    Width bounds retained amplitude; work cap bounds all probes.
    """
    if width<1:return None
    Q={():1}
    for A in F:B.pay('ternary_source');add(Q,A,-1)
    if neutral_free:
        # Preserve multiplicity: every negative assignment is covered E>=2
        # times. No pair inventory or coface planner is needed for this route.
        cover=[]
        for A in F:B.pay('ternary_clause_inventory');cover.append(A)
    else:
        pairs=set()
        for i,A in enumerate(F):
            for C in F[:i]:
                B.pay('ternary_pair_inventory')
                D=canon(A+C)
                if D is not None:pairs.add(D)
        cover=sorted(simplify(tuple(sorted(pairs)),B),key=lambda A:(len(A),A))
    psi={():Fraction(1)}
    def energy(field,P):
        z=0
        for A,w in field.items():
            B.pay('ternary_contraction')
            C=canon(A+P)
            if C is not None:z+=w*mass(n,Q,C,B)
        return z
    steps=(n+1 if neutral_free else 2)*len(cover)*(n+len(F).bit_length()+1)
    for stage in range(steps+1):
        B.pay('ternary_stage')
        if cofaces:psi=coface_reduce(n,psi,B)
        square=product(psi,psi,B,max(1,len(psi)**2))
        assert square is not None
        d=energy(square,())
        if trace is not None:trace('stage',stage,dict(psi),d)
        if d>0:
            P=();y=0
            for i in range(n):
                A=P+((1<<i,0),);v=energy(square,A)
                if v>0:P=A;d=v
                else:P=P+((1<<i,1),);y|=1<<i;d-=v
                assert d>0
            assert satisfies(y,(),F)
            B.pay('ternary_admission')
            return y,point(Q,y),()
        if stage==steps:return None
        # Pair cover: score >= L/P. Clause cover: score >= 2L/m.
        # On a clause domain Q<=0, so neutral amplitudes are immaterial.
        best=None;score=0;chart_scores={}
        for A in cover:
            g=-energy(square,A)
            assert g>=0
            chart_scores[A]=g
            if g>score:best=A;score=g
        if best is None:return None
        # Try a SINGLE source-derived correction in the chosen domain.
        # Its exact weighted projection gain is corr^2/norm.
        gain=0;chosen=None;coefficient=0;chosen_state=None
        for A in psi:
            B.pay('ternary_select')
            C=canon(best+A)
            if C is None:continue
            norm=-mass(n,Q,C,B)
            if norm<=0:continue
            corr=-energy(psi,C)
            a=Fraction(corr,norm)
            g=corr*a
            if g<=gain:continue
            trial=None
            if C not in psi and len(psi)>=width:
                if not cofaces:continue
                trial=dict(psi);add(trial,C,-a)
                trial=coface_reduce(n,trial,B)
                if len(trial)>width:continue
            chosen=C;coefficient=a;gain=g;chosen_state=trial
        if chosen is not None and (2*gain>=score or
                (neutral_free and 2*(n+1)*gain>=score)):
            if chosen_state is None:add(psi,chosen,-coefficient)
            else:psi=chosen_state;B.pay('ternary_coface_admission')
            B.pay('ternary_sparse_correction')
            continue
        if neutral_free and len(psi)<width:
            # Existing term probes may be blind to a small energetic fibre.
            # Search only cylinders with enough exact energy to pay the
            # weaker inverse-polynomial gain. No prebuilt cylinder inventory.
            forms=low_rank_normals(n,best,psi,B)
            q=None
            if forms is not None:
                q=demanded_cylinder_correction(n,best,score,energy,psi,square,Q,B,forms)
                assert q is not None # positive energy, complete low-rank normal chart
                B.pay('ternary_normal_admission')
            else:
                core=normal_core(n,best,psi,score,energy,Q,B)
                if core is not None:
                    forms,loss=core
                    q=demanded_cylinder_correction(n,best,score,energy,psi,square,Q,B,forms,complete=False)
                    assert q is not None # exact weighted core certificate
                    B.pay('ternary_core_admission')
                else:
                    q=demanded_cylinder_correction(n,best,score,energy,psi,square,Q,B)
            if q is not None:
                C,a,g=q
                add(psi,C,-a)
                B.pay('ternary_cylinder_correction')
                continue
        # Collective gain can fit even when no new dictionary slot remains.
        if neutral_free:
            block=width_admitted_block(n,best,psi,score,energy,Q,B,width)
            if block is not None:
                correction,gain=block
                for A,a in correction.items():add(psi,A,-a)
                assert len(psi)<=width
                B.pay('ternary_block_admission')
                continue
        # Exact projector only within the actual retained width.
        out=dict(psi)
        for A,w in psi.items():
            B.pay('ternary_pair_project')
            add(out,canon(best+A),-w)
        if cofaces:out=coface_reduce(n,out,B)
        if len(out)>width:
            if not neutral_free:return None
            alt=alternate_chart_correction(n,chart_scores,best,score,psi,square,energy,Q,B,width)
            if alt is None:
                q=primal_support_point(n,F,psi,B)
                if q is not None:
                    if trace is not None:trace('primal_admission',stage,dict(psi),d)
                    return q
                if trace is not None:trace('width_refusal',stage,dict(psi),d)
                return None
            psi,gain=alt
            assert len(psi)<=width and 2*(n+1)*gain>=score
            continue
        psi=out
        B.pay('ternary_exact_project')
    return None



def affine_unit_point(n,F,B):
    """Exact original affine-system exit; no signed dictionary acquisition."""
    if not F or any(len(A)!=1 for A in F):return None
    B.pay('ternary_affine_unit',max(1,len(F)*(n+1)**2))
    R=canon((a,b^1) for ((a,b),) in F)
    if R is None:return None
    y=chart(n,R)[0]
    B.pay('ternary_affine_unit_verify',max(1,len(F)*(n+1)))
    assert satisfies(y,(),F)
    return y,1,()


def ternary_component_point(n,F,B,width=256):
    """Use original normal components before acquiring any global amplitude."""
    B.pay('ternary_zero_probe',1+sum(len(A)+1 for A in F))
    if satisfies(0,(),F):return 0,1,()
    if () in F:return None
    if all(len(A)==1 for A in F):return affine_unit_point(n,F,B)
    basis,parts=split(n,F,B)
    if len(parts)==1 and len(basis)==n:
        return ternary_pair_point(n,F,B,width,neutral_free=True)
    y=0
    for I,H in parts:
        B.pay('ternary_component',1+len(I)+sum(len(A)+1 for A in H))
        if satisfies(0,(),H):v=0
        else:
            q=ternary_pair_point(len(I),H,B,width,neutral_free=True)
            if q is None:return None
            v=q[0]
        y|=sum(((v>>j)&1)<<i for j,i in enumerate(I))
    B.pay('ternary_reopen',1+n*(1+len(basis)))
    x=reopen(n,basis,y);assert satisfies(x,(),F)
    B.pay('ternary_component_admission')
    return x,1,()


def direct(n,required,F,cap,width=256,degree=4,coherent=False,ternary=False):
    B=Budget(cap)
    try:
        B.pay('input',n+len(required)+sum(len(G)+1 for G in F)+1)
        q=restrict(n,required,F,B)
        if q is None:return None,B.stats,True
        u,V,H=q;H=simplify(H,B)
        if () in H:return None,B.stats,True
        M={():1}
        for A in H:add(M,A,-1)
        q=ternary_component_point(len(V),H,B,width) if ternary else None
        if q is None and coherent:q=coherent_point(len(V),M,(),B,width)
        if q is None:q=moment_point(len(V),M,(),B,width,degree)
        if q is None:return None,B.stats,False
        y=lift(u,V,q[0]);assert satisfies(y,required,F)
        return y,B.stats,True
    except (Exhausted,RecursionError):return None,B.stats,False


def verify_source(n,required,F,y,B):
    """Original witness verification, charging only inspected equations."""
    B.pay('ternary_normal_original_verify',1+n+len(required)+len(F))
    if not 0<=y<1<<n:return False
    for a,b in required:
        B.pay('ternary_normal_original_verify',1+max(1,a.bit_length()))
        if (a&y).bit_count()%2!=b:return False
    for A in F:
        for a,b in A:
            B.pay('ternary_normal_original_verify',1+max(1,a.bit_length()))
            if (a&y).bit_count()%2!=b:break
        else:return False
    return True


def solve(n,required,F,cap,width=256,degree=4,coherent=False,ternary=False):
    # Existing source-normal recursive solver is a budgeted bypass, not
    # a universal polynomial-time claim. Preserve a remaining portfolio.
    pre=Budget(0)
    if ternary and len(F)>32 and cap>0:
        reservation=2*cap//3;pre=Budget(reservation)
        try:
            y=normal_solve(n,required,F,pre)
            if y is not None and verify_source(n,required,F,y,pre):
                pre.pay('ternary_normal_bypass')
                return y,pre.stats,True
        except (Exhausted,RecursionError):pass
        # A failed attempted charge can exceed the reservation, but the
        # operation itself did not execute. Reserve no more than the cap.
        cap-=min(reservation,reservation-pre.left)
    share=cap//2;x,s,done=direct(n,required,F,share,width,degree,coherent,ternary)
    s.update(pre.stats)
    if done:return x,s,done
    def consume(n,M,H,B,w):
        q=coherent_point(n,M,H,B,min(w,width)) if coherent else None
        return q if q is not None else moment_point(n,M,H,B,min(w,width),degree)
    x,t,done=partial(n,required,F,cap-share,point_solver=consume);s.update(t)
    return x,s,done


def main():
    rng=Random(369);checks=complete=positive=empty=barriers=matrix=0
    # Full degree for small finite level spectra; no support assumptions.
    for n in range(6):
        for _ in range(35):
            M={():rng.randrange(-3,4)}
            for j in range(rng.randrange(7)):
                A=canon((rng.randrange(1<<n),rng.randrange(2)) for _ in range(rng.randrange(1,n+2)))
                add(M,A,rng.randrange(-3,4))
            H=tuple(A for _ in range(rng.randrange(3)) if (A:=canon((rng.randrange(1<<n),rng.randrange(2)) for _ in range(rng.randrange(1,n+2)))) is not None)
            B=Budget(1000000);Q=gated(M,H,B,256);levels={point(Q,x) for x in range(1<<n)}-{0}
            q=moment_point(n,M,H,B,4096,max(0,len(levels)-1))
            truth=[x for x in range(1<<n) if point(M,x)>0 and satisfies(x,(),H)]
            assert (q is not None)==bool(truth)
            if q is not None:assert q[0] in truth;positive+=1
            else:empty+=1
            complete+=1
            # Check every lower-degree accepted witness and original signed value.
            for d in (0,1,2):
                r=moment_point(n,M,H,B,4096,d)
                if r is not None:assert r[0] in truth and r[1]==point(M,r[0])
                checks+=1
    # Congruence controls: zero pivot with off-diagonal, negative pivot Schur gain.
    for A,want in (([[0,1],[1,-9]],True),([[-1,2],[2,-1]],True),([[-1,1],[1,-1]],False),([[0,0],[0,0]],False)):
        assert (direction(A,Budget(1000)) is not None)==want;matrix+=1
    # Prior single-domain probe fails on this positive singleton chart.
    for n in (4,6,8):
        M={():1};M.update({((1<<i,0),):-1 for i in range(n)})
        assert positive_point(n,M,(),Budget(100000)) is None
        B=Budget(3000000);q=moment_point(n,M,(),B,4096,n)
        assert q is not None and q[0]==(1<<n)-1
        print('singleton',n,'degree',B.stats['moment_degree'],'charged',sum(B.stats.values()))
    # Low-degree obstruction survives ambient extension; no claim of SAT hardness.
    for n in (6,8,10):
        M={():1};M.update({((1<<i,0),):-2 for i in range(n)})
        assert moment_point(n,M,(),Budget(3000000),4096,1) is None;barriers+=1
    # Actual original block, previously no positive offered quotient restriction.
    from check_pnp_partial_quotient import block_witness
    F=(((9,0),(6,0)),((16,1),(11,0),(7,0)),((19,1),(9,0),(4,0)),
       ((20,0),),((20,1),(8,0),(2,0)),((22,0),),((25,1),(4,0)),
       ((26,0),),((27,0),),((27,0),(7,0)),((30,1),))
    assert block_witness(5,F,(16,),Budget(100000),promotions=0) is None
    B=Budget(1000000);q=block_witness(5,F,(16,),B,promotions=0,point_solver=moment_point)
    assert q is not None and q[1]==0 and satisfies(q[0],(),F) and B.stats['moment_degree']>0
    print('block_control','witness',q[0],'degree',B.stats['moment_degree'],'charged',sum(B.stats.values()))

    # Independent clause-domain amplitudes strictly enlarge degree-one
    # Krylov on this original 4-variable source. No supplied assignment.
    H=tuple(canon(tuple((1<<i,b) for i,b in A)) for A in (
        ((0,1),(1,0),(3,1)),((1,1),(2,0),(3,1)),((1,0),(2,0),(3,0)),
        ((0,1),(1,1)),((0,1),(1,0),(2,0)),((0,1),(2,1)),
        ((0,0),(1,1),(2,0)),((1,1),(2,1),(3,0)),
        ((0,1),(3,0)),((0,0),(1,0))))
    M={():1}
    for A in H:add(M,A,-1)
    B=Budget(1000000)
    assert moment_point(4,M,(),B,256,1) is None
    q=coherent_point(4,M,(),B,256)
    assert q is not None and q[0]==14 and satisfies(q[0],(),H)
    x,stats,done=direct(4,(),H,1000000,256,1,coherent=True)
    assert done and x==14 and stats['coherent_admission']==1
    print('independent_coherent_control',x,'charged',sum(stats.values()))

    # Negative-sector cancellation retains the exact neutral fibre.
    # Three forbidden halfspaces: negative overlap corrections suffice.
    F=tuple(((1<<i,0),) for i in range(3))
    B=Budget(1000000);q=ternary_pair_point(3,F,B,256)
    assert q is not None and q[0]==7 and satisfies(q[0],(),F)
    assert B.stats['ternary_admission']==1
    assert ternary_pair_point(3,F,Budget(1000000),0) is None
    # Every assignment violates at least one of these complementary clauses.
    F=(((1,0),),((1,1),))
    assert ternary_pair_point(1,F,Budget(1000000),256) is None

    # Neutral-free consumer: a linear cover, no paid pair acquisition.
    F=tuple(((1<<i,0),) for i in range(3))
    B=Budget(1000000);q=ternary_pair_point(3,F,B,256,neutral_free=True)
    assert q is not None and q[0]==7 and B.stats['ternary_clause_inventory']==3
    assert B.stats['ternary_pair_inventory']==0
    # Same original witness, independent normal components, width one.
    F=tuple(((1<<i,0),) for i in range(32))
    B=Budget(1000000);q=ternary_component_point(32,F,B,1)
    assert q is not None and q[0]==(1<<32)-1 and B.stats['ternary_affine_unit_verify']>0
    # Contradictory unit clauses: neutral != witness.
    assert ternary_pair_point(1,(((1,0),),((1,1),)),Budget(100000),256,neutral_free=True) is None
    # §20 spike: current term probes are exponentially weak; demanded
    # cylinders recover the omitted singleton without dense enumeration.
    for d in (8,16,32,64):
        C=();Q={():-1};psi={():Fraction(1)}
        for j in range(d):
            A=canon(tuple((1<<i,0) for i in range(j))+((1<<j,1),))
            add(psi,A,-1)
        B=Budget(10000000);square=product(psi,psi,B,len(psi)**2)
        def energy(field,P):
            return sum(w*mass(d,Q,canon(A+P),B) for A,w in field.items()
                       if canon(A+P) is not None)
        score=-energy(square,C);assert score==1
        q=demanded_cylinder_correction(d,C,score,energy,psi,square,Q,B)
        assert q is not None and q[2]>=Fraction(1,2*(d+1))
        A,a,g=q;add(psi,A,-a)
        assert -energy(product(psi,psi,B,len(psi)**2),C)==score-g
        assert B.stats['ternary_cylinder_visit']<=2*(d+1)**2
    # Opposite signed amplitudes have zero first moment, nonzero energy.
    Q={():-1};psi={():1,((1,1),):-2};B=Budget(10000)
    square=product(psi,psi,B,4)
    def energy(field,P):
        return sum(w*mass(1,Q,canon(A+P),B) for A,w in field.items()
                   if canon(A+P) is not None)
    assert energy(psi,())==0 and energy(square,())==-2
    q=demanded_cylinder_correction(1,(),2,energy,psi,square,Q,B)
    assert q is not None and q[2]==1
    # Low-rank source normals, dense parity orientation; no coordinate chart.
    d=32;Q={():-1};psi={():1,(((1<<d)-1,1),):-2};B=Budget(10000000)
    square=product(psi,psi,B,4)
    def energy(field,P):
        return sum(w*mass(d,Q,canon(A+P),B) for A,w in field.items()
                   if canon(A+P) is not None)
    forms=low_rank_normals(d,(),psi,B);assert forms==[(1<<d)-1]
    score=-energy(square,());q=demanded_cylinder_correction(d,(),score,energy,psi,square,Q,B,forms)
    assert q is not None and q[2]==score/2
    # Full normal rank exceeds the §22 cap; exact small tail still
    # guarantees gain without opening the high-rank residual dictionary.
    d=16;Q={():-1};psi={():Fraction(1),(((1<<d)-1,1),):Fraction(-2)}
    for i in range(d):add(psi,((1<<i,1),),Fraction(1,100*d))
    B=Budget(10000000);square=product(psi,psi,B,len(psi)**2)
    def energy(field,P):
        return sum(w*mass(d,Q,canon(A+P),B) for A,w in field.items()
                   if canon(A+P) is not None)
    score=-energy(square,())
    assert low_rank_normals(d,(),psi,B) is None
    core=normal_core(d,(),psi,score,energy,Q,B);assert core is not None
    forms,loss=core
    q=demanded_cylinder_correction(d,(),score,energy,psi,square,Q,B,forms,complete=False)
    assert q is not None and q[2]>=Fraction(score,2*(d+1))
    A,a,g=q;add(psi,A,-a)
    assert -energy(product(psi,psi,B,len(psi)**2),())==score-g
    # Collective projection with no spare width: each individual
    # singleton fails the fractional threshold but the admitted span pays.
    d=5;Q={():-1};psi={tuple((1<<i,(x>>i)&1) for i in reversed(range(d))):Fraction(1) for x in range(1<<d)}
    B=Budget(10000000);square=product(psi,psi,B,len(psi)**2)
    def energy(field,P):
        return sum(w*mass(d,Q,canon(A+P),B) for A,w in field.items()
                   if canon(A+P) is not None)
    score=-energy(square,())
    assert score==32 and all(2*(d+1)*(-energy(psi,A))**2 < score*(-mass(d,Q,A,B)) for A in psi)
    block=width_admitted_block(d,(),psi,score,energy,Q,B,len(psi))
    assert block is not None and block[1]==score
    for A,a in block[0].items():add(psi,A,-a)
    assert not psi
    # The maximum-energy chart overflows width, but a smaller chart
    # still pays the SAME global contraction threshold without new width.
    d=4;C=((1,0),);D=((1,1),);Q={():-1};psi={():Fraction(1),D:Fraction(-1,2)}
    B=Budget(100000);square=product(psi,psi,B,len(psi)**2)
    def energy(field,P):
        return sum(w*mass(d,Q,canon(A+P),B) for A,w in field.items()
                   if canon(A+P) is not None)
    scores={A:-energy(square,A) for A in (C,D)}
    trial=dict(psi)
    for A,w in psi.items():add(trial,canon(C+A),-w)
    assert len(trial)>len(psi) and scores[C]==8 and scores[D]==2
    out,gain=alternate_chart_correction(d,scores,C,scores[C],psi,square,energy,Q,B,len(psi))
    assert len(out)<=len(psi) and gain==2
    assert energy(product(out,out,B,len(out)**2),())-energy(square,())==gain
    # Exact signed siblings use the existing coface union, including
    # non-coordinate normals and cancellation with an existing parent.
    d=4;P=canon(((3,1),));A=canon(P+((12,0),));C=canon(P+((12,1),))
    psi={A:Fraction(-3,5),C:Fraction(-3,5),P:Fraction(3,5)}
    assert coface_reduce(d,psi,Budget(10000))=={}
    # Actual source-reachable trace from the unit amplitude. This
    # records the width/energy frontier without certifying UNKNOWN.
    rng2=Random(78);observed=0
    for n in range(3,7):
        for _ in range(12):
            F=tuple(A for _ in range(2*n) if
                (A:=canon((rng2.randrange(1,1<<n),rng2.randrange(2)) for j in range(2))) is not None)
            B=Budget(10000000);events=[]
            try:
                q=ternary_pair_point(n,F,B,width=4,neutral_free=True,trace=lambda *e:events.append(e))
            except Exhausted:q=None
            if q is not None:assert satisfies(q[0],(),F)
            stages=[e for e in events if e[0]=='stage']
            assert all(len(e[2])<=4 for e in stages)
            assert all(a[3]<=b[3] for a,b in zip(stages,stages[1:]))
            observed+=len(stages)
    print('reachable stages traced',observed,flush=True)
    # Actual source/quotient integration, with witness-only UNKNOWN firewall.
    fixtures=verified=completed_empty=unknown=0
    for n in range(1,7):
        for _ in range(30):
            F=tuple(A for _ in range(rng.randrange(10)) if (A:=canon((rng.randrange(1<<n),rng.randrange(2)) for _ in range(rng.randrange(1,n+2)))) is not None)
            P=tuple((rng.randrange(1<<n),rng.randrange(2)) for _ in range(rng.randrange(n+1)))
            S=[x for x in range(1<<n) if satisfies(x,P,F)]
            x,_,done=solve(n,P,F,2000000);fixtures+=1
            if x is not None:assert done and x in S;verified+=1
            elif done:assert not S;completed_empty+=1
            else:unknown+=1
    assert not solve(3,(),(),0)[2]
    M={():1,((1,0),):-3};H=(((1,0),),)
    assert moment_point(1,M,H,Budget(10000),width=2)[:2]==(1,1)
    M={():1};M.update({((1<<i,0),):-1 for i in range(4)})
    assert moment_point(4,M,(),Budget(10000),width=5,degree=4) is None
    print(dict(full_spectrum=complete,positive=positive,no_positive=empty,lower_degree=checks,matrix=matrix,barriers=barriers,fixtures=fixtures,verified=verified,empty=completed_empty,unknown=unknown,controls='PASS'))

if __name__=='__main__':main()
