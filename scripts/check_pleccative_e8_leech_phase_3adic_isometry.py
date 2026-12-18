"""Actual E8^3 to intrinsic Leech phase-equivariant Z3 isometry.

Original Cartan/Coxeter and Golay/Leech generators reused. The selected
symplectic frames supply a seed, and Newton correction preserves the
Eisenstein action. Not the common-ambient identification, not a real
integral E8^3-Leech isometry. Classical local lifting credited.
"""
from sympy import Matrix, eye, zeros, diag
from scripts.exceptional_e8_centralizer_transport import e8_data
from scripts.check_x369_concrete_leech_golay_glue import basis
from scripts.check_pleccative_intrinsic_leech_ramification import numerator

def mod(a,n):
    return a.applyfunc(lambda x:int(x.p)*pow(int(x.q),-1,n)%n)

def inverse(a,n):
    # Gauss-Jordan over Z/3^k: choose only unit pivots.
    a=mod(a,n).row_join(eye(a.rows))
    for j in range(a.rows):
        k=next(i for i in range(j,a.rows) if int(a[i,j])%3)
        a.row_swap(j,k)
        a[j,:]=mod(a[j,:]*pow(int(a[j,j]),-1,n),n)
        for i in range(a.rows):
            if i!=j:a[i,:]=mod(a[i,:]-a[i,j]*a[j,:],n)
    assert a[:,:a.rows]==eye(a.rows)
    return a[:,a.rows:]

def frame(g,d):
    """Quotient symplectic Gram-Schmidt followed by lift adjustment."""
    dim=g.rows
    f=mod(g*d,3)
    assert f.T==mod(-f,3)
    def pair(x,y):return int((x.T*f*y)[0])%3
    rem=[eye(dim)[:,i] for i in range(dim)]
    cols=[]
    while True:
        i=next((i for i,x in enumerate(rem) if any(pair(x,y) for y in rem)),None)
        if i is None:break
        v=rem[i]
        j=next(j for j,y in enumerate(rem) if pair(v,y))
        w=mod(rem[j]*pow(pair(v,rem[j]),-1,3),3)
        assert pair(v,w)==1
        cols.extend((v,w))
        rem=[mod(x+pair(w,x)*v-pair(v,x)*w,3)
             for k,x in enumerate(rem) if k not in (i,j)]
    assert len(cols)==dim//2
    x=Matrix.hstack(*cols)
    j=mod(x.T*g*d*x,3)
    assert j==mod(diag(*([Matrix([[0,1],[-1,0]])]*(dim//4))),3)
    h=mod(x.T*g*x,3)
    # X -> X+D X M. Change of the upper Gram block is J M+(JM)^T
    # since D^T G D=3G. Select JM=-H/2.
    m=mod(inverse(j,3)*(-2*h),3)
    x=mod(x+d*x*m,3)
    assert mod(x.T*g*x,3)==zeros(dim//2)
    r=x.row_join(d*x)
    assert mod(r.T*g*r,3)==zeros(dim//2).row_join(j).col_join(
        mod(-j,3).row_join(zeros(dim//2)))
    assert int(r.det())%3
    return r

def certify(depth=8):
    assert 1<=depth<=16
    g,_,w=e8_data();ga=diag(*([Matrix(g.tolist())]*3))
    wa=diag(*([Matrix(w.tolist())]*3))
    b=Matrix(basis());gb=b.T*b/8
    wb=b.inv()*(numerator()/2)*b
    assert all(x.q==1 for x in wb)
    dim=ga.rows;i=eye(dim)
    da=i-wa;db=i-wb
    for g,w,d in ((ga,wa,da),(gb,wb,db)):
        assert w.T*g*w==g and w*w+w+i==zeros(dim)
        assert d*d==3*d-3*i and d.T*g*d==3*g
    fa=frame(ga,da);fb=frame(gb,db)
    t0=fb*fa.inv()
    assert t0*wa==wb*t0
    assert mod(t0.T*gb*t0-ga,3)==zeros(dim)
    gi=ga.inv()
    prev=None;rows=[]
    for k in range(1,depth+1):
        n=3**k;t=mod(t0,n);j=1
        while j<k:
            err=mod(gi*t.T*gb*t-i,n)
            t=mod(t*(i-err*pow(2,-1,n)),n)
            j*=2
        assert mod(t.T*gb*t-ga,n)==zeros(dim)
        assert mod(t*wa-wb*t,n)==zeros(dim)
        assert mod(t*da-db*t,n)==zeros(dim)
        if prev is not None:assert mod(t,n//3)==prev
        prev=t
        rows.append(dict(depth=k,modulus=n,isometry=True,phase=True,
                         refinement=True,compatible=True))
    return dict(status='selected_phase_equivariant_3adic_isometry',
        seed=[[str(x) for x in row] for row in t0.tolist()],
        depths=rows,all_depths_by_newton=True,integral_real_isometry=False,
        common_ambient_chart_identity=False,monster_intertwiner=False)

if __name__=='__main__':
    import argparse,json
    p=argparse.ArgumentParser();p.add_argument('--depth',type=int,default=8)
    print(json.dumps(certify(p.parse_args().depth)))
