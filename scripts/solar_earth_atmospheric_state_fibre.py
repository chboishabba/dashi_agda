"""Atmospheric receiving-state fibre, before excitation hardware.
Fixed collision/magnetic chart, exact rational column conductance and
charge-neutral population inverse. No calibrated atmosphere, no actuator.
"""
import sympy as S
from itertools import combinations,product

def q(x):
    if isinstance(x,float):raise ValueError('exact rational input')
    return S.Rational(x)

def mobility(charge,mass,collision,B):
    """Existing steady neutral-frame Hall/Pedersen law (ionisation_feedback).
    Sign convention J=Pedersen E+Hall cross(b)E."""
    z,m,v,b=map(q,(charge,mass,collision,B))
    if z==0 or m<=0 or v<=0:raise ValueError('species chart')
    d=(m*v)**2+(z*b)**2
    return S.Matrix([z*z*m*v/d,-z**3*b/d])

def profile_fibre(species,layers,target):
    """Each layer: finite thickness, per-species density upper bound,
    fixed collision, signed B. Unknown density n>=0, local net charge=0.
    target is absolute Pedersen/Hall sheet conductance (S).
    Does not identify altitude/area from an angular quadrature weight."""
    n=len(species);k=len(layers);M=S.zeros(2+k,n*k);cap=[];initial=[]
    if not n or not k:raise ValueError('empty atmosphere')
    for i,L in enumerate(layers):
        dz=q(L['thickness']);B=q(L['B']);nu=list(map(q,L['collision']))
        hi=list(map(q,L['upper']));old=list(map(q,L['initial']))
        if dz<=0 or any(len(x)!=n for x in (nu,hi,old)) or any(not 0<=a<=b for a,b in zip(old,hi)):
            raise ValueError('layer bounds')
        for j,(charge,mass) in enumerate(species):
            M[:2,i*n+j]=dz*mobility(charge,mass,nu[j],B);M[2+i,i*n+j]=q(charge)
        if sum(q(z[0])*v for z,v in zip(species,old))!=0:raise ValueError('initial charge')
        cap+=hi;initial+=old
    rhs=S.Matrix(list(map(q,target))+[0]*k)
    if rhs.rows!=M.rows:raise ValueError('conductance target')
    z=M.gauss_jordan_solve(rhs) if M.rank()==M.row_join(rhs).rank() else None
    if z is None:return dict(status='EMPTY_LINEAR_FIBRE',matrix=M,rhs=rhs)
    x,p=z;part=x.subs(dict.fromkeys(p,0));K=M.nullspace();K=S.Matrix.hstack(*K) if K else S.zeros(M.cols,0)
    assert M*part==rhs and M*K==S.zeros(M.rows,K.cols)
    return dict(status='AFFINE_POPULATION_FIBRE',matrix=M,rhs=rhs,particular=part,
                kernel=K,upper=S.Matrix(cap),initial=S.Matrix(initial),
                physical_admission=False)

def bounded_witness(f,vertex_budget=20000):
    """Exact feasibility of bounded density box in small chart. Enumerate
    active facets in affine dimension; budget refusal is not infeasibility."""
    if f['status']!='AFFINE_POPULATION_FIBRE':return f
    p,K,hi=f['particular'],f['kernel'],f['upper'];n,d=K.shape
    def valid(x):return all(0<=a<=b for a,b in zip(x,hi))
    if valid(p):return dict(f,status='CONDITIONAL_DENSITY_WITNESS',density=p)
    if d==0:return dict(f,status='EMPTY_BOUNDED_FIBRE')
    count=0
    for ids in combinations(range(n),d):
        A=K[list(ids),:]
        if A.det()==0:continue
        for sides in product((0,1),repeat=d):
            count+=1
            if count>vertex_budget:return dict(f,status='VERTEX_BUDGET_REFUSAL',vertices_checked=count-1)
            b=S.Matrix([hi[j]*s-p[j] for j,s in zip(ids,sides)])
            x=p+K*A.inv()*b
            if valid(x):
                assert f['matrix']*x==f['rhs']
                return dict(f,status='CONDITIONAL_DENSITY_WITNESS',density=x,vertices_checked=count)
    return dict(f,status='EMPTY_BOUNDED_FIBRE',vertices_checked=count)

def pair_budget(initial,final,thickness,areas,ion_energy,removed=None):
    """Closed local neutral-pair chemistry, no advection/import.
    Births must replace depletion plus net increase. Area supplied by
    actual spatial chart, not assumed from quadrature. Costs exclude
    heating, driver inefficiency and maintenance outside supplied removal."""
    n=len(initial)
    removed=[0]*n if removed is None else removed
    if any(len(x)!=n for x in (final,thickness,areas,removed)):raise ValueError('cell chart')
    energy=q(ion_energy);W=0;birth=[]
    if energy<=0:raise ValueError('ionization energy')
    for a,b,d,A,r in zip(initial,final,thickness,areas,removed):
        a,b,d,A,r=map(q,(a,b,d,A,r));c=b-a+r
        if min(a,b,r,c)<0 or min(d,A)<=0:raise ValueError('unpaid/inconsistent population event')
        W+=energy*c*d*A;birth.append(c)
    return dict(created_density=birth,minimum_chemical_creation_J=W,physical_admission=False)

def fixture():
    species=[(-1,1),(1,2)]
    L=dict(thickness=1,B=1,collision=[1,1],upper=[4,4],initial=[1,1])
    target=2*(mobility(-1,1,1,1)+mobility(1,2,1,1))
    f=bounded_witness(profile_fibre(species,[L],target))
    assert f['density']==S.Matrix([2,2])
    assert bounded_witness(profile_fibre(species,[L],3*target))['status']=='EMPTY_BOUNDED_FIBRE'
    f=bounded_witness(profile_fibre(species,[L,L],target))
    assert f['status']=='CONDITIONAL_DENSITY_WITNESS'
    assert pair_budget([1],[2],[3],[4],5)['minimum_chemical_creation_J']==60
    assert pair_budget([1],[1],[3],[4],5,[2])['minimum_chemical_creation_J']==120
    print('PASS neutral density inverse, bounded fibres and paid pair creation',flush=True)
if __name__=='__main__':fixture()
