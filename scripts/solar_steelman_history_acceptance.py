"""Exact section geometry, independent of floating orthogonal leaf bases.
The finite section norm is max(current ambient infinity, history knots,
compatible ratio endpoint). Certificate inputs must be independently paid.
"""
import sympy as S
from solar_steelman_history_smoothing import contraction

def inf(M):
    return max((sum(abs(v) for v in M.row(i)) for i in range(M.rows)),default=S.Integer(0))

def leaf(m,a):
    n=len(a['models']);b0=m['d']['M'].rows;b1=b0+m['d']['N'].rows
    nc=b1+m['H'].rows+32;d=nc+5*n+4
    C=m['d']['C'];U=S.Matrix.hstack(*C.columnspace())
    I=S.eye(d);cols=[I[:,j] for j in list(range(b0))+list(range(b1,nc))]
    for j in range(U.cols):
        v=S.zeros(d,1);v[b0:b1,0]=U[:,j];cols.append(v)
    for j in range(n):cols.append(I[:,nc+j]+I[:,nc+n+j])
    for k,tail in ((3,d-4),(4,d-3)):
        for j in range(n):cols.append(2*I[:,nc+k*n+j]-I[:,tail])
    cols.append(I[:,d-2])
    Q=S.Matrix.hstack(*cols)
    # Direct sum: only the magnetic image needs a nontrivial solve.
    prefix=nc-(b1-b0);L=S.zeros(Q.cols,d)
    for j,r in enumerate(list(range(b0))+list(range(b1,nc))):L[j,r]=1
    rows=list(U.T.rref()[1]);Ui=U[rows,:].inv(method='DM')
    for j,r in enumerate(rows):L[prefix:prefix+U.cols,b0+r]=Ui[:,j]
    off=prefix+U.cols
    for j in range(n):L[off+j,nc+j]=1
    for j in range(n):L[off+n+j,nc+3*n+j]=S.Rational(1,2)
    for j in range(n):L[off+2*n+j,nc+4*n+j]=S.Rational(1,2)
    L[off+3*n,d-2]=1
    Q,L=S.MutableSparseMatrix(Q),S.MutableSparseMatrix(L)
    assert L*Q==S.eye(Q.cols)
    return Q,L

def tangent_piece(Q,L,A,B,C):
    K=S.MutableSparseMatrix(S.eye(Q.rows))-Q*L
    for label,F in (('present',(K*A)*Q),('delay1',K*B),('delay2',K*C)):
        if any(S.expand(v)!=0 for v in F.values()):raise ValueError('invariant leaf not preserved: '+label)
    return True

def exact_tangency(m,a,Q,L):
    from solar_steelman_history_matrix_enclosure import construct
    (A,_),(B,_),(C,_),_=construct(m,a,0,1,structural=True)
    return tangent_piece(Q,L,A,B,C)

def endpoint_ratio(m,a):
    n=len(a['models']);nc=m['d']['M'].rows+m['d']['N'].rows+m['H'].rows+32
    R=S.zeros(n,nc+5*n+4)
    for k,(_,_,c) in enumerate(a['models']):
        z=S.simplify(sum(c.values()))
        dz=S.simplify(sum(S.I*j*v for j,v in c.items()))
        assert z.is_positive and dz.is_real
        R[k,nc+k]=R[k,nc+n+k]=1/z
        R[k,nc+2*n+k]=dz/z;R[k,nc+3*n+k]=-dz/z
    return R

def section(Q,L,n,knots,R0):
    d,k=Q.shape;h=n*knots
    U=S.diag(Q,S.eye(h));V=S.diag(L,S.eye(h))
    # J maps leaf coordinates to the full norm readback including endpoint.
    J=U.col_join((R0*Q).row_join(S.zeros(n,h)))
    assert V*U==S.eye(k+h)
    return U,V,J

def finite_bound(M,U,V,J,endpoint_error=0,p=1,endpoint_majorant=None):
    """Exact induced-norm upper bounds on projected finite approximation.
    ||z||_leaf=||Jz||inf, so ||z||inf<=||V||inf ||Jz||inf.
    R0 endpoint polynomial approximation uncertainty charged separately.
    """
    assert p>=1 and M.rows==M.cols==U.rows
    assert all(v.is_Rational for X in (M,U,V) for v in X)
    assert not any(v.has(S.Float) for v in J)
    if endpoint_majorant is not None:
        endpoint_majorant=S.Rational(endpoint_majorant)
        assert endpoint_majorant>=0
    A=V*M*U
    # Norm of a projected return power, conservative left-inverse factor.
    e=S.Rational(endpoint_error);assert e>=0
    def bound(P):
        core=inf(U*P)
        if endpoint_majorant is None:
            if not all(v.is_Rational for v in J):
                raise ValueError('algebraic endpoint needs an outward rational majorant')
            readback=inf(J*P)
        else:
            # Exact endpoint R is algebraic. In the compatible-section norm,
            # ||J P|| <= max(1,||R||) ||U P||; no endpoint rounding.
            readback=max(1,endpoint_majorant)*core
        return (readback+e*core)*inf(V)
    return dict(A=A,norm=bound(A),power=bound(A**p),projection=inf(U*V))

def projected_error(U,V,r,state_error,history_error,clock_state=0,clock_history=0):
    # Exact leaf preservation is a prerequisite: P T=U V P T.
    # Project only the numerical error, not the actual exact return.
    r,state_error,history_error,clock_state,clock_history=map(S.Rational,(r,state_error,history_error,clock_state,clock_history))
    assert min(r,state_error,history_error,clock_state,clock_history)>=0
    state=inf(U*V)*(state_error+clock_state)
    return max(state,r*state,history_error+clock_history)

def accept(bounds,p):
    required={'section_power','section_norm','return_norm','output_error','step_error'}
    if set(bounds)!=required:raise ValueError('incomplete or unexpected bound fields')
    return contraction(p=p,**bounds)

def complete(aggregate,leaf_receipt,coefficient_bounds,knots,p,local=None,power_profile=False,power_builder=None):
    """Conditional sufficient bound; coefficient bounds must cover [0,2*pi]
    and the rational trace clock. No empirical or nonlinear promotion."""
    from solar_steelman_history_clock import period_bounds,clock_error
    from solar_steelman_history_residual import exp_upper
    from solar_steelman_history_dense_decode import q
    T,delay=map(S.Rational,aggregate['clock'])
    lo,hi=map(S.Rational,period_bounds())
    horizon=max(T,hi)
    assert min(T,lo)>2*delay
    if local is None:
        if coefficient_bounds is None:raise ValueError('missing authenticated global coefficient bounds')
        a,b,c,r,rp=(S.Rational(coefficient_bounds[k]) for k in ('a','b','c','r','rprime'))
        assert min(a,b,c,r,rp)>=0
        G=S.Rational(exp_upper((a+(b+c)*max(1,r))*horizon))
        H=max(1,r)*G
        D=a*G+(b+c)*H
        Dh=rp*G+r*D
    else:
        assert local['delay']==delay and local['trace_T']==T
        assert local['horizon']>=horizon and local['window_start']<=min(T,lo)-2*delay
        H,D,Dh,r=map(S.Rational,(local['g'],local['dx'],local['dh'],local['r']))
        assert min(H,D,Dh,r)>=0
    if 'R_bound' in leaf_receipt:
        assert r>=S.Rational(leaf_receipt['R_bound'])
    # The compatible endpoint uses R(0), not the global Fourier ratio
    # maximum. Independently bound its exact algebraic row entries.
    from solar_steelman_history_exact_bounds import abs_upper,outward
    R0=leaf_receipt['R'];rs=[S.S.Zero]*R0.rows
    for (i,j),v in R0.todok().items():rs[i]+=outward(abs_upper(v),'upper')
    r0=min(r,max(rs,default=S.S.Zero))
    clock=clock_error(T,D,Dh)
    U,V,J=section(leaf_receipt['Q'],leaf_receipt['L'],leaf_receipt['R'].rows,knots,leaf_receipt['R'])
    M=S.Matrix([[q(v) for v in row] for row in aggregate['matrix']])
    if power_profile:
        from solar_steelman_history_power_profile import finite_power_profile,contraction_profile,reverse_return
        builder=finite_power_profile if power_builder is None else power_builder
        f=builder(M,U,V,J,p,endpoint_majorant=r0)
    else:
        f=finite_bound(M,U,V,J,p=p,endpoint_majorant=r0)
    errors=aggregate['errors']
    u=projected_error(U,V,r0,errors['state'],errors['history'],clock['state'],clock['history'])
    e=Dh*S.Rational(aggregate['spacing'])/2
    bounds=dict(section_power=f['power'],section_norm=f['norm'],return_norm=H,output_error=e,step_error=u)
    if power_profile:
        result=contraction_profile(f['profile'],H,e,u)
        result.update(bounds=bounds,clock=clock,derivatives=(D,Dh),endpoint_ratio_bound=r0,
                      reverse_return=reverse_return(f['profile'],e,u),
                      power_arithmetic={k:f[k] for k in ('arithmetic_error','base_error','precision_bits','row_partition') if k in f},
                      status='CONDITIONAL_CONTRACTION' if result['contracting'] else 'SUFFICIENT_BOUND_NOT_MET')
        return result
    result=accept(bounds,p)
    # Reverse solve strict margin for admissible combined local errors,
    # holding section norm, power and return norm fixed.
    k=H*sum(H**(p-1-j)*f['norm']**j for j in range(p))
    spare=1-f['power']*H
    result.update(bounds=bounds,clock=clock,derivatives=(D,Dh),
                  max_step_error=(spare-(H**p+k)*e)/k if k>0 else None,
                  max_output_error=(spare-k*u)/(H**p+k) if H**p+k>0 else None,
                  status='CONDITIONAL_CONTRACTION' if result['contracting'] else 'SUFFICIENT_BOUND_NOT_MET')
    return result

def fixture():
    Q=S.Matrix([[1],[1]]);L=S.Matrix([[1,0]])
    U,V,J=section(Q,L,1,1,S.Matrix([[1,0]]))
    z=finite_bound(S.eye(3)/2,U,V,J,p=2)
    assert z['norm']==S.Rational(1,2) and z['power']==S.Rational(1,4)
    assert accept(dict(section_power=S.Rational(1,4),section_norm=S.Rational(1,2),return_norm=1,output_error=0,step_error=0),2)['contracting']
    R0=S.Matrix([[S.sqrt(2),0]])
    Ua,Va,Ja=section(Q,L,1,1,R0)
    za=finite_bound(S.eye(3)/2,Ua,Va,Ja,p=2,endpoint_majorant=2)
    assert za['norm']>=S.Rational(1,2) and za['power']>=S.Rational(1,4)
    print('PASS exact rational and algebraic compatible-section norm fixtures')
if __name__=='__main__':fixture()
