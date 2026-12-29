"""Original E8 invariant area, Fourier form and geometric orbit classes.

Reuse original Cartan/Coxeter, root reflections and literal Smith and
normalizer matrix owners. No identification with the selected block
Weil trace; this is doubled central area of a same-operand word.
Classical lattice/Heisenberg/Fourier mathematics retains attribution.
"""
from itertools import product
from collections import Counter
from sympy import Matrix, eye, zeros
from scripts.exceptional_e8_centralizer_transport import e8_data, R, J
from scripts.check_pleccative_e8_reference_lift import linear_matrix, BASE, mod

def certify():
    g,reflections,w=e8_data()
    g,w=Matrix(g.tolist()),Matrix(w.tolist())
    # The literal native phaseZ coefficient matrix independently read
    # from T5E8DirectionalLatticeExact during the source audit.
    assert w==Matrix([
        [-1,-1,0,0,0,1,0,1],[-1,-2,-1,1,0,1,1,2],
        [-2,-2,-2,1,1,1,1,3],[-1,-2,-1,0,1,1,1,2],
        [-1,-1,-1,0,0,1,1,2],[-1,-1,0,0,0,0,1,1],
        [0,-1,0,0,0,0,0,1],[-1,-1,-1,1,0,1,0,1]])
    i=eye(8);d=i-w;k=w-w*w;o=k.T*g
    assert w.T*g*w==g and w*w+w+i==zeros(8)
    assert o.T==-o
    assert o*w+(o*w).T==3*g
    r=Matrix(R.tolist())
    assert mod(r.T*o*r)==mod(-Matrix(J.tolist()))
    s=linear_matrix(BASE/'T5E8RamifiedHistoryExact.agda','smith')
    t=linear_matrix(BASE/'T5E8RamifiedHistoryExact.agda','unSmith')
    assert s*t==i
    c=Matrix(8,8,lambda i,j: int(j==2*(i%4)+1) if i<4
                        else int(j==2*(i%4))-int(j==2*(i%4)+1))
    qchart=t*c.inv()
    assert all(x.q==1 for x in qchart)
    j=mod(qchart.T*o*qchart)
    assert j[:4,:4]==Matrix([[0,1,1,2],[2,0,1,1],[2,2,0,1],[1,2,2,0]])
    assert j[:4,4:]==zeros(4) and j[4:,:]==zeros(4,8)
    names=('centralAZ','centralBZ','normalizerZ','inverseAZ','inverseBZ','inverseNZ')
    actors=[linear_matrix(BASE/'T5E8NormalizerHistoryExact.agda',n) for n in names]
    for idx,a in enumerate(actors):
        e=-1 if idx in (2,5) else 1
        assert a.T*g*a==g and a.T*o*a==e*o
    # Pairwise same-operand polynomial identities. This proves the
    # signed pair-count formula for arbitrary finite words.
    phases=(i,w,w*w)
    for a,b in product(range(3),repeat=2):
        sign=(0,1,-1)[(b-a)%3]
        h=phases[a].T*o*phases[b]
        assert h+h.T==3*sign*g
    # Actual root residues, not an inferred orbit of size 240.
    root=tuple(i[:,0]);roots={root};queue=[root]
    refl=[Matrix(a.tolist()) for a in reflections]
    for v in queue:
        assert (Matrix(v).T*g*Matrix(v))[0]==2
        for a in refl:
            u=tuple(a*Matrix(v))
            if u not in roots:roots.add(u);queue.append(u)
    assert len(roots)==240
    residues={tuple(int(a)%3 for a in v) for v in roots}
    assert len(residues)==240
    def apply(a,x):
        return tuple(sum(int(v)*u for v,u in zip(r,x))%3 for r in a)
    qr=qchart.tolist();gr=g.tolist()
    actor_rows=[mod(c*s*a*qchart).tolist() for a in actors[:3]]
    def classify(x):
        v=apply(qr,x)
        norm=sum(a*b for a,b in zip(v,apply(gr,v)))*2%3
        if not any(x):return 'zero',4,norm
        if not any(x[:4]):return 'parent_zero',3,norm
        if norm==0:return 'isotropic',2,norm
        if norm==2:return 'norm_two',2,norm
        if v in residues:return 'root',3,norm
        return 'norm_one_other',1,norm
    relative_gram=mod(qchart.T*g*qchart)
    js=j[:4,:4]
    assert relative_gram[:4,4:]==mod(-js)
    assert relative_gram[4:,4:]==zeros(4)
    parents=list(product(range(3),repeat=4))
    for y in parents:
        values=Counter()
        yy=Matrix(y)
        base=int((yy.T*relative_gram[:4,:4]*yy)[0])*2
        for z in parents:
            x=Matrix(y+z)
            q=int((x.T*relative_gram*x)[0])*2%3
            assert q==(base-int((yy.T*js*Matrix(z))[0]))%3
            values[q]+=1
        assert values==(Counter({0:27,1:27,2:27}) if any(y) else Counter({0:81}))
    states=list(product(range(3),repeat=8));classes=Counter()
    norms=Counter();hidden=spurious=0;checks=0;max_zero=Counter()
    for x in states:
        name,cap,norm=classify(x);classes[name]+=1;norms[norm]+=1
        z=sum(x[i]==x[i+4]==0 for i in range(4))
        assert z<=cap
        max_zero[name]=max(max_zero[name],z)
        selected=sum(a*a for a in x[:4])%3
        hidden+=selected==0 and norm!=0
        spurious+=selected!=0 and norm==0
        for a in actor_rows:
            assert classify(apply(a,x))==(name,cap,norm)
            checks+=1
    assert classes=={'zero':1,'parent_zero':80,'isotropic':2160,
                     'norm_two':2160,'root':240,'norm_one_other':1920}
    assert norms=={0:2241,1:2160,2:2160}
    assert (hidden,spurious)==(1728,1296)
    assert max_zero=={'zero':4,'parent_zero':3,'isotropic':2,
                      'norm_two':2,'root':3,'norm_one_other':1}
    return dict(original_fourier_sign=-1,relative_norm_counts=dict(norms),
        geometric_classes=dict(classes),max_zero=dict(max_zero),
        same_operand_polynomial_pair_checks=9,
        geometric_class_action_checks=checks,root_residues=len(residues),
        selected_trace_zero_invariant_nonzero=hidden,
        selected_trace_nonzero_invariant_zero=spurious,
        minimal_centre_count=sum(classes[k]*2**v for k,v in max_zero.items()),
        kernel_checked=False)

if __name__=='__main__':
    print(certify())
