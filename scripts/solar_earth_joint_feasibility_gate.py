"""Whole-system decision gate on declared finite comparison contracts.

Reuse source-specific exact owners. This checks supplied bounds and
coverage, not physical source data, actuator feasibility or hardware.
Unknown evidence remains unknown; no conversion of simulated deposition
to terminal work. No independent new physics or optimization framework.
"""
from fractions import Fraction as F
import sympy as S
from solar_coarse_joint_budget import source_cycle,dc_ceiling,static_receiver
from solar_earth_whole_system_atlas import ground_return,coupled_exciter

def q(x):
    if isinstance(x,float):raise ValueError('exact rational bound required')
    return F(x)

def interval(pair):
    if pair is None:return None
    a,b=pair
    a=q(a);b=None if b is None else q(b)
    if a<0 or (b is not None and b<a):raise ValueError('nonnegative work interval')
    return a,b

def net_row(row):
    """Candidate bounds for a fixed source scenario. A candidate with
    unknown return may contribute an outer but not a feasible lower.
    Explicitly excluded candidates require a separate justified proof."""
    if row['return'] not in ('verified','unknown','excluded'):
        raise ValueError('return status')
    u=interval(row['useful']);c=interval(row['cost'])
    if row['return']=='excluded':return None
    # Unknown upper is not zero. Cost lower defaults to zero only by
    # nonnegativity. Unknown cost upper makes a candidate lower unknown.
    lo=None if row['return']!='verified' or u is None or c is None or c[1] is None else u[0]-c[1]
    hi=None if u is None or u[1] is None else u[1]-(c[0] if c else 0)
    return lo,hi

def maximum_bound(rows,covered):
    """Finite declared class maximum. 'covered' is an explicit caller
    premise, not a solver-produced physical exhaustion certificate."""
    bounds=[net_row(r) for r in rows];bounds=[b for b in bounds if b is not None]
    lower=[b[0] for b in bounds if b[0] is not None]
    lo=max(lower) if lower else None
    hi=max(b[1] for b in bounds) if covered and bounds and all(b[1] is not None for b in bounds) else None
    return lo,hi

def compare(contract,active,passive,active_covered=False,passive_covered=False):
    """Same named exterior source, spatial/temporal boundary, resource
    chart and unit. Identical names alone do not prove physical identity;
    contract must have independent evidence before physical promotion.
    Per-candidate costs, restoration and scope retained. No aggregation
    across independent source boundaries. Not a global optimization."""
    needed={'source','boundary','clock','resources','unit'}
    if set(contract)!=needed or any(not isinstance(x,str) or not x for x in contract.values()):
        raise ValueError('common comparison contract')
    for group in (active,passive):
        ids=[r['id'] for r in group]
        if len(ids)!=len(set(ids)):raise ValueError('duplicate candidate')
        if any(r['contract']!=contract for r in group):raise ValueError('incompatible comparison')
    al,au=maximum_bound(active,active_covered)
    pl,pu=maximum_bound(passive,passive_covered)
    lo=al-pu if al is not None and pu is not None else None
    hi=au-pl if au is not None and pl is not None else None
    status='POSITIVE_CONDITIONAL' if lo is not None and lo>0 else 'NONPOSITIVE_CONDITIONAL' if hi is not None and hi<=0 else 'UNRESOLVED'
    return dict(active=(al,au),passive=(pl,pu),advantage=(lo,hi),
                status=status,physical_admission=False)

def disjoint_boundary(ports):
    """An internal transfer is not independent funding at the chosen
    boundary. Crossing IDs must be unique, and only independently
    established external crossings may enter the source sum.
    This is a provenance check, not a physical disjointness proof."""
    ids=[p['crossing'] for p in ports]
    if len(ids)!=len(set(ids)):raise ValueError('duplicate energy crossing')
    for p in ports:
        if p['scope'] not in ('external','internal'):raise ValueError('boundary scope')
    return sum((q(p['work']) for p in ports if p['scope']=='external'),F(0))

def boundary_outer(exterior_upper, other_input_upper, storage_release_upper,
                   mandatory_loss_lower, target=0):
    """Energy-only necessary bound for ONE declared physical boundary.
    Each input is nonnegative exact work or None for unavailable upper.
    No mandatory loss lower may be transferred from another candidate
    or spatial support. No raw measured deposition promoted to a bound.
    A zero storage-release upper is justified by full restoration, not
    assumed for an observed finite event. All unlisted losses must be
    nonnegative; signed influx at side/basal boundaries is other input.
    A passive terminal is a subset of all useful output, never heating.
    """
    xs=[None if x is None else q(x) for x in
        (exterior_upper,other_input_upper,storage_release_upper)]
    loss,need=q(mandatory_loss_lower),q(target)
    if any(x is not None and x<0 for x in xs) or min(loss,need)<0:
        raise ValueError('nonnegative energy envelope')
    required=loss+need
    # Reverse necessary bound on exterior work, only when every other
    # contribution has a finite upper. No efficiency or design inferred.
    reverse=None if any(x is None for x in xs[1:]) else max(F(0),required-xs[1]-xs[2])
    if any(x is None for x in xs):
        return dict(useful_lower=F(0),useful_upper=None,
                    exterior_required_lower=reverse,status='UNIDENTIFIED_UPPER',
                    physical_admission=False)
    cap=sum(xs)-loss
    if cap<0:
        return dict(useful_lower=None,useful_upper=None,
                    exterior_required_lower=reverse,status='INCONSISTENT_PREMISES',
                    physical_admission=False)
    return dict(useful_lower=F(0),useful_upper=cap,
                exterior_required_lower=reverse,
                status='TARGET_EXCLUDED' if need>cap else 'TARGET_NOT_EXCLUDED',
                physical_admission=False)

def dc_passive_attainment():
    """Recover original W5 donor. Constant external voltage, fixed
    feed/outer losses, common admissible channel resistance floor and
    ideal freely selectable static load; no physical parameter inference.
    General static matching identity attains the donor's schedule cap
    when floor is freely attainable. Paid nonnegative control cannot
    improve that cap under the same model and full periodic return."""
    v,R,T,L=S.symbols('v R T L',positive=True)
    cap=T*v*v/(4*R)
    work=T*L*v*v/(1+L*R)**2
    assert S.simplify(cap-work-T*v*v*(1-L*R)**2/(4*R*(1+L*R)**2))==0
    assert S.simplify(work.subs(L,1/R)-cap)==0
    # Reuse the existing dimensionless matched donor receipt fixture.
    h=S.Rational(1,2);g=S.Rational(1,3)
    p=source_cycle([1,1],1,1,1,g,1,1,h)
    cap0=dc_ceiling(1,1,1,1,g,1)
    assert p['restored'] and p['work']['receiver']==cap0==static_receiver(1,1,1,1,g,1)==S.Rational(1,12)
    assert all(x==0 for x in p['gaps'].values())
    return dict(cap=cap0,scope='conditional ideal constant-source DC chart',
                physical_admission=False)

def fixture():
    # Extend existing whole-system gate checks; no new fixture family.
    assert boundary_outer(None,0,0,0)['useful_upper'] is None
    assert boundary_outer(20,0,0,12,9)['status']=='TARGET_EXCLUDED'
    assert boundary_outer(20,0,0,12,9)['exterior_required_lower']==21
    assert boundary_outer(10,0,0,12)['status']=='INCONSISTENT_PREMISES'
    assert boundary_outer(20,None,0,12)['useful_upper'] is None
    R=F; cap=dc_passive_attainment()['cap']
    contract=dict(source='abstract-common-source',boundary='abstract-boundary',
                  clock='one normalized cycle',resources='same declared resources',unit='normalized work')
    def row(id,u,c,ret='verified',ct=contract):
        return dict(id=id,useful=u,cost=c,contract=ct,**{'return':ret})
    p=row('matched-passive',[str(cap),str(cap)],[0,0])
    a=row('all-schedule-outer',[0,str(cap)],[0,None],'unknown')
    assert compare(contract,[a],[p],True,True)['status']=='NONPOSITIVE_CONDITIONAL'
    assert compare(contract,[a,row('unidentified',None,None,'unknown')],[p],True,True)['status']=='UNRESOLVED'
    assert compare(contract,[a],[p],False,True)['advantage'][1] is None
    # Unknown passive alternatives cannot be silently dropped to prove gain.
    x=row('abstract-feasible',[2,2],[0,0])
    assert compare(contract,[x],[p],True,False)['advantage'][0] is None
    assert compare(contract,[x],[p],True,True)['status']=='POSITIVE_CONDITIONAL'
    # No positive lower from a non-returning or unknown-return history.
    x=row('unverified',[2,2],[0,0],'unknown')
    assert compare(contract,[x],[p],True,True)['advantage'][0] is None
    assert disjoint_boundary([dict(crossing='outer',scope='external',work=5),dict(crossing='internal',scope='internal',work=3)])==5
    D=S.Matrix([[-1,0,1],[1,-1,0],[0,1,-1]])
    assert ground_return(['a','b','c'],D,D.T*S.Matrix([1,2,3]),[1]*3,[0,0,3])['useful']==0
    assert coupled_exciter(2,1,3,1,3,1,1,1)['net_after_primary']<0
    print('PASS whole-system comparison, unknown coverage, passive attainment and source-separation controls',flush=True)
if __name__=='__main__':fixture()
