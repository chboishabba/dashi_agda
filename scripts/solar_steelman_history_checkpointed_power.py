"""Resumable outward dyadic embedded powers for the original section.

All products are exact integer/rational arithmetic; dyadic rounding has
explicit induced-infinity error. Local checkpoint callback must be bound
to the same model, raw blocks, source, precision and row partition.
"""
import sympy as S
from solar_steelman_history_power_profile import inf,rational

def partition(n,rows):
    if n<1 or rows<1:raise ValueError('positive row partition')
    return [(i,min(n,i+rows)) for i in range(0,n,rows)]

def matrix_inf(A):
    rows=[S.S.Zero]*A.rows
    for (i,j),v in A.todok().items():rows[i]+=abs(v)
    return max(rows,default=S.S.Zero)

def dyadic(A,K):
    """Quantize a rational matrix, charging actual row-sum residual."""
    if any(v.is_Rational is not True for v in A.values()):raise TypeError('rational matrix required')
    I=A.applyfunc(lambda v:S.floor(v*K+S.Rational(1,2)))
    e=matrix_inf(A-I/K)
    return I,e

def rounded_product(P,A,K):
    """Integer matrix product divided by K, rounded to integer grid."""
    C=P*A
    I=C.applyfunc(lambda v:(2*v+K)//(2*K))
    err=matrix_inf(C-K*I)/K**2
    return I,err

def packet(I,e):
    return dict(rows=I.rows,cols=I.cols,values=[[int(v) for v in row] for row in I.tolist()],error=str(e))

def unpack(obj,rows,cols):
    if obj['rows']!=rows or obj['cols']!=cols:raise ValueError('cached row shape')
    I=S.Matrix(obj['values']);e=rational(obj['error'])
    if I.shape!=(rows,cols) or any(v.is_Integer is not True for v in I) or e<0:
        raise ValueError('invalid dyadic packet')
    return I,e

def checkpointed_profile(M,U,V,J,p,endpoint_majorant,cache=None,rows=8,bits=48,progress=None):
    """Bound powers of A=V M U in the original compatible section norm.
    Every row partition is checkpointed independently. No approximate
    product or cache supplied from an untrusted external proof source.
    """
    if not isinstance(p,int) or p<1 or not 8<=bits<=256 or rows<1:
        raise ValueError('invalid power parameters')
    if M.rows!=M.cols or U.rows!=M.rows or V.shape!=(U.cols,U.rows):
        raise ValueError('section shape')
    if J.cols!=U.cols or J[:U.rows,:]!=U or V*U!=S.eye(U.cols):
        raise ValueError('incompatible section')
    if any(v.is_Rational is not True for X in (M,U,V) for v in X.values()):
        raise TypeError('exact rational section')
    r=rational(endpoint_majorant)
    if r<0:raise ValueError('negative endpoint bound')
    K=S.Integer(2)**bits;n=U.cols;parts=partition(n,rows)
    outer=partition(U.rows,rows)
    tasks=len(parts)+p*(len(parts)+len(outer))
    done=0
    def get(name,fn):
        nonlocal done
        z=fn() if cache is None else cache(name,fn)
        done+=1
        if progress is not None:progress(done,tasks,name)
        return z
    def base(lo,hi):
        I,e=dyadic((V[lo:hi,:]*M)*U,K)
        return packet(I,e)
    def assemble(prefix,fn):
        chunks=[];err=S.S.Zero
        for lo,hi in parts:
            obj=get(f'{prefix}-{lo}-{hi}',lambda lo=lo,hi=hi:fn(lo,hi))
            I,e=unpack(obj,hi-lo,n);chunks.append(I);err=max(err,e)
        return S.Matrix.vstack(*chunks),err
    Ar,ae=assemble('base',base)
    an=matrix_inf(Ar)/K+ae
    left,right=matrix_inf(V),matrix_inf(U)
    scale=max(1,r)
    P=K*S.eye(n);ep=S.S.Zero;profile=[S.S.One];errors=[S.S.Zero]
    for j in range(1,p+1):
        previous=P;prevnorm=matrix_inf(previous)/K
        def multiply(lo,hi):
            I,e=rounded_product(previous[lo:hi,:],Ar,K)
            return packet(I,e)
        P,rounderr=assemble(f'power-{j}',multiply)
        # P_j approximates A^j; propagate both base and previous errors.
        ep=prevnorm*ae+ep*an+rounderr
        errors.append(ep)
        a=b=S.S.Zero
        for lo,hi in outer:
            def readback(lo=lo,hi=hi):
                X=U[lo:hi,:]*P/K
                return [str(matrix_inf(X)),str(matrix_inf(X*V))]
            z=get(f'readback-{j}-{lo}-{hi}',readback)
            if len(z)!=2 or min(map(rational,z))<0:raise ValueError('invalid readback bound')
            a=max(a,rational(z[0]));b=max(b,rational(z[1]))
        profile.append(scale*(min(a*left,b)+right*left*ep))
    return dict(norm=profile[1],power=profile[-1],profile=profile,
                arithmetic_error=errors,base_error=ae,precision_bits=bits,row_partition=rows)

def fixture():
    A=S.Matrix([[0,S.Rational(1,3)],[0,0]]);I=S.eye(2)
    z=checkpointed_profile(A,I,I,I,2,1,rows=1,bits=8)
    assert z['profile'][1]>=S.Rational(1,3) and z['profile'][2]>=0
    assert z['base_error']>0 and z['profile'][2]<S.Rational(1,100)
    U=S.Matrix([[1],[1]]);V=S.Matrix([[1,0]]);J=U.col_join(S.Matrix([[2]]))
    store={}
    def cache(k,fn):
        if k not in store:store[k]=fn()
        return store[k]
    a=checkpointed_profile(S.eye(2)/4,U,V,J,3,2,cache,1,8)
    assert a['profile']==[1,S.Rational(1,2),S.Rational(1,8),S.Rational(1,32)]
    assert a==checkpointed_profile(S.eye(2)/4,U,V,J,3,2,cache,1,8)
    # Non-dyadic, mixed signs: every approximate power covers the exact one.
    A=S.Matrix([[S.Rational(-2,3),S.Rational(5,7)],[S.Rational(1,9),S.Rational(1,5)]])
    z=checkpointed_profile(A,I,I,I,4,1,rows=1,bits=8)
    assert all(v>=inf(A**j) for j,v in enumerate(z['profile']))
    print('PASS outward integer powers, exact error recurrence and row resume controls')
if __name__=='__main__':fixture()
