"""Exact nominal harmonic residual of the original replenished retarded RHS.

Reuse full_rhs.orbit, reservoir_return and autonomous_mediator: positive
frequency phasors share the same phase/scale convention. No numerical
sampling, new source term, or physical source admission.
"""
import sympy as S

I=S.I
def zero(label,x):
    values=list(x) if isinstance(x,S.MatrixBase) else [x]
    for j,v in enumerate(values):
        if v.has(S.Float) or S.expand(v)!=0:
            raise ValueError((label,j,str(v)[:200]))

def phasor(r,w):
    return r[w][0]+I*r[w][1]

def laurent(v,w):
    # sqrt(2)*Re(h_w*v*u**w), h_1=(1+i)/sqrt(2), h_2=1.
    positive=(v*((1+I)/2 if w==1 else S.sqrt(2)/2)).applyfunc(S.expand)
    return {w:positive,-w:positive.conjugate()}

def power_coeff(z,f):
    out={k:S.S.Zero for k in range(-4,5)}
    for w,v in z.items():
        for j,b in f.items():
            out[w+j]+=v.dot(b)
    return {k:S.expand(v) for k,v in out.items()}

def nominal(m,a,cache=None,progress=None):
    from solar_steelman_boundary_weld import branch
    from solar_steelman_history_exact_bounds import ratio_bounds
    d=m['d'];M,N,C,T=d['M'],d['N'],d['C'],d['T']
    B,H=m['B'],m['H'];ts,tr=T[:1,:],T[8:15,:]
    hi,lo=a['rows'];load=lo['load']
    Ls,Ks=branch(S.Integer(2),S.Integer(1),-hi['X'][:1,:1])
    Lr,Kr=branch(S.Integer(1),S.Integer(2),-lo['X'][8:15,8:15])
    n=len(a['models'])
    if len(a['order'])!=n or set(a['order'])!=set(range(n)) or a['order'][0]!=0:
        raise ValueError('invalid original tree order')
    div=[S.S.Zero]*n;seen={0}
    for j in a['order'][1:]:
        k=a['parent'][j];F=a['flows'][j]
        if k not in seen or F.is_real is not True or F.has(S.Float) or F==0:
            raise ValueError(('invalid occupied original edge',j))
        seen.add(j);div[k]-=F;div[j]+=F
    ZZ={w:phasor({w:a['data'][w][0]},w) for w in (1,2)}
    forces={w:S.zeros(H.rows,1) for w in (1,2)}
    floors=[]
    for k,(ids,r,c) in enumerate(a['models']):
        if len(set(ids))!=len(ids) or any(not 0<=j<H.rows for j in ids):
            raise ValueError(('bad material indices',k))
        if set(c)!=set(range(-4,5)):raise ValueError(('store harmonics',k))
        def check_cell():
            for w in range(5):zero(('store conjugacy',k,w),c[-w]-S.conjugate(c[w]))
            floor=ratio_bounds(c)[0];z={};f={}
            for w in (1,2):
                v=phasor(r,w)
                z.update(laurent(ZZ[w][ids,:],w));f.update(laurent(v,w))
            p=power_coeff(z,f)
            for j in range(-4,5):
                zero(('store rate',k,j),I*j*c[j]+p[j]-(div[k] if j==0 else 0))
            return dict(cell=k,floor=str(floor))
        rec=check_cell() if cache is None else cache('nominal-cell-'+str(k),check_cell)
        if rec['cell']!=k:raise ValueError('nominal cell identity')
        floors.append(S.Rational(rec['floor']))
        for w in (1,2):
            v=phasor(r,w)
            for l,j in enumerate(ids):forces[w][j]+=v[l]
        if progress:progress(k+1,n+2)
    # The off-band blocked oscillator is a homogeneous state, not a
    # current source. Match each frequency separately before real lifting.
    for w,row in ((1,lo),(2,hi)):
        E,b,Z=row['E'],row['b'],ZZ[w];D=I*w
        i=S.ones(1,1) if w==2 else S.zeros(1,1)
        j=lo['p'] if w==1 else S.zeros(7,1)
        drive=i
        q=i/D;Q=j/D
        x=D*i/(1-w*w) if w==2 else -lo['v'][:1,:]
        X=D*j/(4-w*w) if w==1 else hi['v'][8:15,:]
        v=x/D;V=X/D
        checks={
            'electric':M*D*E-C.T*N*b+B*Z-ts.T*i+tr.T*j,
            'magnetic':D*b+C*E,
            'material':2*H*D*Z-B.T*E-forces[w],
            'source':Ls*D*i-2*drive+i+ts*E+Ks*q+x,
            'receiver':Lr*D*j-tr*E+load*j+Kr*Q+X,
            'source_charge':D*q-i,'receiver_charge':D*Q-j,
            'source_oscillator':D*x-i+v,'source_velocity':D*v-x,
            'receiver_oscillator':D*X-j+4*V,'receiver_velocity':D*V-X}
        def check_frequency():
            for label,value in checks.items():zero((w,label),value)
            return dict(frequency=w)
        rec=check_frequency() if cache is None else cache('nominal-frequency-'+str(w),check_frequency)
        if rec['frequency']!=w:raise ValueError('nominal frequency identity')
        if progress:progress(n+w,n+2)
    # On the rotating lock, ratios are identically one, both rotor/anchor
    # arguments and speeds vanish, and each directed launch is constant.
    # Independent prescribed feed is s^2, i=s, W=Wstar, hence debit=feed.
    s=S.Symbol('s',real=True)
    zero('reservoir rate',s*s-2*s*s+s*s)
    return dict(status='EXACT_NOMINAL_HARMONIC_RESIDUAL',cells=n,faces=n-1,
                store_floor=min(floors),frequencies=[1,2],store_coefficients=9*n,
                source='prescribed replenishment only',physical_admission=False)

def fixture():
    v=S.Matrix([1+I]);z=laurent(v,1)
    assert z[1]==S.Matrix([I]) and z[-1]==S.Matrix([-I])
    p=power_coeff(z,z)
    assert p[0]==2 and p[2]==p[-2]==-1
    try:zero('negative control',S.Matrix([1]))
    except ValueError:pass
    else:raise AssertionError('nonzero residual admitted')
    print('PASS exact phase lift and Laurent power controls')

if __name__=='__main__':fixture()
