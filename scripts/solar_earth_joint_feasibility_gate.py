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

def compare(contract,active,passive,active_covered=False,passive_covered=False,*,
            active_class_upper=None,passive_class_upper=None):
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
    # A separately justified bound on the entire class does not need
    # enumeration. It can tighten an existing covered finite maximum.
    def tighten(lo,hi,cap):
        if cap is None:return hi
        cap=q(cap);hi=cap if hi is None else min(hi,cap)
        if lo is not None and lo>hi:raise ValueError('class cap contradicts candidate witness')
        return hi
    au=tighten(al,au,active_class_upper)
    pu=tighten(pl,pu,passive_class_upper)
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

# Joint uncertainty is indexed by complete correlated source worlds, not
# independently sampled marginal uncertainties or products of efficiencies.
UNCERTAINTY_AXES = ('natural_terminal_work','numerical_receiver_error',
                    'loaded_impedance_backreaction','availability',
                    'signed_spatial_coherence','material_interaction')

def joint_uncertainty(worlds, *, worlds_covered=False, fixed_policy_ids=(), passive_policy_ids=()):
    """Conditional finite-world endpoint consumer; bounds in work per
    identical clock (not power). Each world carries the six residual IDs,
    one common exterior contract, and original candidate rows. Coverage
    and same-policy identity are caller premises, not established here.
    A policy may use only its declared observations, not the hidden world.
    No probability or independence assumption. None is unidentified.
    """
    if not worlds or len({w['id'] for w in worlds}) != len(worlds):
        raise ValueError('nonempty uniquely indexed worlds')
    if len(set(fixed_policy_ids)) != len(fixed_policy_ids) or len(set(passive_policy_ids)) != len(passive_policy_ids):
        raise ValueError('duplicate policy')
    if type(worlds_covered) is not bool:
        raise ValueError('explicit world coverage required')
    common = {k:worlds[0]['contract'][k] for k in ('boundary','clock','resources','unit')}
    summaries, fixed = [], {p:[] for p in fixed_policy_ids}
    passive_fixed={p:[] for p in passive_policy_ids}
    for w in worlds:
        ct=w['contract']
        if any(ct[k]!=v for k,v in common.items()):
            raise ValueError('incompatible world comparison domain')
        residuals=w['residuals']
        if set(residuals)!=set(UNCERTAINTY_AXES) or any(
                not isinstance(v,str) or not v for v in residuals.values()):
            raise ValueError('six indexed evidence residuals required')
        if any(type(w[k]) is not bool for k in ('active_covered','passive_covered')):
            raise ValueError('explicit class coverage required')
        a,p=w['active'],w['passive']
        cmp=compare(ct,a,p,w['active_covered'],w['passive_covered'],
                    active_class_upper=w.get('active_class_net_upper'),
                    passive_class_upper=w.get('passive_class_net_upper'))
        summaries.append(dict(id=w['id'],residuals=residuals,**cmp))
        rows={x['id']:x for x in a}
        for pid in fixed:
            b=net_row(rows[pid]) if pid in rows else None
            fixed[pid].append((None if b is None else b[0],cmp['passive'][1]))
        rows={x['id']:x for x in p}
        for pid in passive_fixed:
            b=net_row(rows[pid]) if pid in rows else None
            passive_fixed[pid].append(None if b is None else b[0])
    def all_min(xs):
        return min(xs) if xs and all(x is not None for x in xs) else None
    def all_max(xs):
        return max(xs) if xs and all(x is not None for x in xs) else None
    # Sup over worlds: optimistic existence upper. Inf over worlds:
    # even an oracle choosing a different policy in each world cannot
    # beat the smallest certified world upper.
    def optimistic(key):
        return all_max([s[key][1] for s in summaries]) if worlds_covered else None
    def robust_outer(key):
        known=[s[key][1] for s in summaries if s[key][1] is not None]
        return min(known) if known else None
    policy_bounds={}
    for pid,entries in fixed.items():
        net=all_min([a for a,_ in entries]) if worlds_covered else None
        gain=all_min([a-b if a is not None and b is not None else None
                      for a,b in entries]) if worlds_covered else None
        policy_bounds[pid]=dict(net_lower=net,advantage_lower=gain)
    def best_lower(key):
        known=[b[key] for b in policy_bounds.values() if b[key] is not None]
        return max(known) if known else None
    passive_bounds={pid:all_min(entries) if worlds_covered else None
                    for pid,entries in passive_fixed.items()}
    passive_known=[v for v in passive_bounds.values() if v is not None]
    def endpoint(key,lower_key):
        lo=(max(passive_known) if passive_known else None) if key=='passive' else best_lower(lower_key)
        hi=robust_outer(key)
        if lo is not None and hi is not None and lo>hi:
            raise ValueError('inconsistent endpoint bounds')
        return dict(robust_lower=lo,robust_upper=hi,optimistic_upper=optimistic(key),
                    status='POSITIVE_CONDITIONAL' if lo is not None and lo>0 else
                    'NONPOSITIVE_ROBUST_CONDITIONAL' if hi is not None and hi<=0
                    else 'UNRESOLVED')
    return dict(worlds=summaries,fixed_policies=policy_bounds,
                active_net=endpoint('active','net_lower'),
                active_advantage=endpoint('advantage','advantage_lower'),
                passive_net=endpoint('passive',None),
                passive_fixed_policies=passive_bounds,
                passive_optimistic_upper=optimistic('passive'),
                world_coverage=worlds_covered,physical_admission=False)

def absolute_target(endpoint, watts, seconds):
    """Exact work threshold; caller must declare SI joules and seconds
    on the same complete clock. No conversion of normalized fixtures."""
    watts,seconds=q(watts),q(seconds)
    if watts<=0 or seconds<=0:raise ValueError('positive target and clock required')
    target=watts*seconds
    lo,hi,outer=(endpoint[k] for k in ('robust_lower','robust_upper','optimistic_upper'))
    if lo is not None and ((hi is not None and lo>hi) or (outer is not None and lo>outer)):
        raise ValueError('inconsistent target bounds')
    return dict(target_joules=target,
                robust_attainment=(lo is not None and lo>=target),
                robust_exclusion=(hi is not None and hi<target),
                existence_exclusion=(outer is not None and outer<target),
                physical_admission=False)

def joint_uncertainty_fixture():
    residuals={k:'synthetic:'+k for k in UNCERTAINTY_AXES}
    def world(id,values,passive=1,covered=True):
        ct=dict(source=id,boundary='same',clock='cycle',resources='same',unit='normalized work')
        def row(id,value):
            return dict(id=id,useful=[value,value],cost=[0,0],contract=ct,**{'return':'verified'})
        return dict(id=id,contract=ct,residuals=residuals,
                    active=[row(k,v) for k,v in values.items()],
                    passive=[row('p',passive)],active_covered=True,passive_covered=covered)
    a=world('a',{'x':3,'y':0});b=world('b',{'x':0,'y':3})
    x=joint_uncertainty([a,b],worlds_covered=True,fixed_policy_ids=('x','y'))
    assert x['active_advantage']['robust_lower']==-1
    assert x['active_advantage']['robust_upper']==2
    assert x['active_advantage']['status']=='UNRESOLVED'
    c=world('c',{'x':2,'y':0})
    x=joint_uncertainty([a,c],worlds_covered=True,fixed_policy_ids=('x',))
    assert x['active_advantage']['robust_lower']==1
    assert x['active_advantage']['status']=='POSITIVE_CONDITIONAL'
    x=joint_uncertainty([a,c],fixed_policy_ids=('x',))
    assert x['active_advantage']['robust_lower'] is None
    assert x['active_advantage']['optimistic_upper'] is None
    c['passive_covered']=False
    x=joint_uncertainty([a,c],worlds_covered=True,fixed_policy_ids=('x',))
    assert x['active_advantage']['robust_lower'] is None
    assert x['active_advantage']['optimistic_upper']==2
    d=world('d',{'x':0,'y':0},passive=1)
    x=joint_uncertainty([a,d],fixed_policy_ids=('x',))
    assert x['active_advantage']['robust_upper']==-1
    assert x['active_advantage']['status']=='NONPOSITIVE_ROBUST_CONDITIONAL'
    assert x['active_advantage']['optimistic_upper'] is None
    x=joint_uncertainty([a,b],worlds_covered=True,fixed_policy_ids=('missing',))
    assert x['active_net']['robust_lower'] is None
    # Passive-first direct endpoint, not merely active comparator.
    x=joint_uncertainty([a,b],worlds_covered=True,passive_policy_ids=('p',))
    assert x['passive_net']['robust_lower']==1
    assert x['passive_net']['robust_upper']==1
    assert x['passive_net']['optimistic_upper']==1
    x=joint_uncertainty([a,b],passive_policy_ids=('p',))
    assert x['passive_net']['robust_lower'] is None
    assert x['passive_net']['optimistic_upper'] is None
    # Independent synthetic SI threshold fixtures, not normalized worlds.
    ep=dict(robust_lower=F(10),robust_upper=F(12),optimistic_upper=F(20))
    assert absolute_target(ep,1,10)['robust_attainment']
    assert absolute_target(ep,2,10)['robust_exclusion']
    assert not absolute_target(ep,2,10)['existence_exclusion']
    assert absolute_target(ep,3,10)['existence_exclusion']
    ep=dict(robust_lower=None,robust_upper=None,optimistic_upper=None)
    assert not any(absolute_target(ep,1,10)[k] for k in
                   ('robust_attainment','robust_exclusion','existence_exclusion'))
    print('PASS joint correlated world, fixed policy, coverage, passive endpoint and target controls',flush=True)

if __name__=='__main__':joint_uncertainty_fixture()

# Retrospective signed partition: this is an arithmetic consumer of the
# original boundary ledger, never an inferred available-power model.
def reported_section_partition(upper,lower):
    """Two published section averages in the same declared mapping and
    signed convention (positive earthward). Arithmetic only: this does
    not prove simultaneity, common support, stationarity or closed sides.
    A net Poynting term already includes reflected-wave contributions.
    """
    names={'em','ion','electron'}
    if set(upper)!=names or set(lower)!=names:raise ValueError('signed section channels')
    a,b=({k:q(row[k]) for k in names} for row in (upper,lower))
    em_drop=a['em']-b['em']
    particle_gain={k:b[k]-a[k] for k in ('ion','electron')}
    residual=em_drop-sum(particle_gain.values())
    assert residual==sum(a.values())-sum(b.values())
    return dict(em_drop=em_drop,particle_gain=particle_gain,
                signed_unallocated=residual,upper_total=sum(a.values()),
                lower_total=sum(b.values()),physical_admission=False,
                useful_upper=None)

def partition_residual(inputs,outputs,storage_change):
    """Exact signed interval ledger for one already co-indexed boundary,
    clock and unit. A negative signed input is a net exit. Output terms
    are nonnegative, disjoint channels. Storage change signed, positive
    for accumulation. None endpoint means unbounded by evidence.
    This checks outer marginal intervals, NOT joint attainability or
    source attribution. Do not count reflection twice with net flux.
    """
    def signed(pair):
        if pair is None:return (None,None)
        a,b=(None if v is None else q(v) for v in pair)
        if a is not None and b is not None and a>b:raise ValueError('inverted signed interval')
        return a,b
    def minus(a,b):
        return (None if a[0] is None or b[1] is None else a[0]-b[1],
                None if a[1] is None or b[0] is None else a[1]-b[0])
    ids=[x['id'] for x in inputs+outputs]
    if len(ids)!=len(set(ids)):raise ValueError('duplicate partition crossing')
    z=(F(0),F(0))
    for x in inputs:
        a,b=signed(x['bound'])
        z=(None if z[0] is None or a is None else z[0]+a,
           None if z[1] is None or b is None else z[1]+b)
    for x in outputs:
        a,b=signed(x['bound'])
        if a is not None and a<0 or b is not None and b<0:raise ValueError('nonnegative output')
        z=minus(z,(F(0) if a is None else a,b))
    z=minus(z,signed(storage_change))
    return dict(signed_residual=z,physical_admission=False)

def partition_fixture():
    z=reported_section_partition(
        dict(em='22.72',ion='-2.35',electron='-0.03'),
        dict(em='5.80',ion='0.27',electron='6.55'))
    assert z['upper_total']==F('20.34') and z['lower_total']==F('12.62')
    assert z['em_drop']==F('16.92')
    assert z['particle_gain']==dict(ion=F('2.62'),electron=F('6.58'))
    assert z['signed_unallocated']==F('7.72') and z['useful_upper'] is None
    a=[dict(id='net_em',bound=[9,12])]
    b=[dict(id='heat',bound=[3,3])]
    assert partition_residual(a,b,[0,0])['signed_residual']==(6,9)
    assert partition_residual(a,b,None)['signed_residual']==(None,None)
    assert partition_residual(a,b+[dict(id='unknown_exit',bound=None)],[0,0])['signed_residual']==(None,9)
    assert partition_residual([dict(id='net_em',bound=[-3,-2])],[],[0,0])['signed_residual']==(-3,-2)
    try:partition_residual(a,[dict(id='net_em',bound=[1,1])],[0,0])
    except ValueError:pass
    else:raise AssertionError('double counted crossing')
    print('PASS reported signed partition and missing-boundary controls',flush=True)

if __name__=='__main__':partition_fixture()

# One correlated finite history consumer, using the existing exact dual
# and robust gate. All numerical certificates below are conditional on
# independently established chart/response/history/coverage premises.
from solar_earth_source_history_budget import (indexed_chart,indexed_form,
    objective_bracket,paired_history_bracket)

def exact_work(x):
    if x is None:return None
    if S.sympify(x).has(S.Float):raise ValueError('exact work required')
    return F(str(S.Rational(x)))

def certified_candidate(chart,c,observations):
    """Gross terminal form enclosure and complete cost interval for one
    declared policy evaluation. The same named material, response and
    restoration receipts are REQUIRED, not generated by this arithmetic.
    A certificate ID is provenance metadata, not proof authentication.
    A missing restoration proof withholds the lower witness.
    """
    if c['chart']!=chart:raise ValueError('candidate history identity')
    if c['return'] not in ('verified','unknown'):
        raise ValueError('candidate return status')
    receipts=c['receipts']
    required=('material','response','cost','policy')
    if any(not isinstance(receipts.get(k),str) or not receipts[k] for k in required):
        raise ValueError('missing candidate provenance')
    if c['return']=='verified' and any(not isinstance(receipts.get(k),str) or not receipts[k]
            for k in ('restoration','admissibility')):
        raise ValueError('missing conditional return/admissibility receipt')
    Dlo=indexed_form(chart,c['forms_lower'],nonnegative=True)
    Dhi=indexed_form(chart,c['forms_upper'],nonnegative=True)
    lo,hi=objective_bracket(Dlo,Dhi,observations,c['duals'],gross=True)
    u=(exact_work(lo),exact_work(hi))
    if c['cost'] is None:cost=(F(0),None)
    else:cost=interval(c['cost'])
    ct={k:chart['contract'][k] for k in ('source','boundary','clock','resources','unit')}
    row=dict(id=c['id'],contract=ct,useful=u,cost=cost,**{'return':c['return']})
    return dict(row=row,chart=chart,lower=Dlo,upper=Dhi,cost=cost,receipts=receipts)

def whole_class_funding_outer(chart,observations,receipt):
    """Net bound over a WHOLE declared class, not gross useful work.
    Full cost accounting must cancel or overpay controller energy and
    credit recovery only once. Other sources, storage release and
    unavoidable loss apply to the entire class. Coverage and physical
    identification remain independently required. No hidden zero inputs.
    """
    if receipt is None:return None
    if receipt['chart']!=chart or not isinstance(receipt.get('evidence_id'),str) or not receipt['evidence_id']:
        raise ValueError('funding chart/provenance')
    if receipt['class_scope']!='all_admissible_policies':raise ValueError('class scope')
    if receipt.get('complete_net_accounting') is not True:raise ValueError('net cost premise')
    D=indexed_form(chart,{k:S.eye(n) for k,n in zip(chart['windows'],chart['dimensions'])},True,True)
    _,hi=objective_bracket(D,D,observations,receipt['duals'],gross=True)
    other,store,loss=map(exact_work,(receipt['other_input_upper'],receipt['storage_release_upper'],receipt['mandatory_loss_lower']))
    if loss is None or loss<0 or any(x is not None and x<0 for x in (other,store)):
        raise ValueError('class funding interval')
    if hi is None or other is None or store is None:return None
    return exact_work(hi)+other+store-loss

def correlated_history_gate(worlds,*,worlds_covered=False,fixed_policy_ids=(),passive_policy_ids=()):
    """Compile one indexed covariance fibre per correlated world. Preserve
    same-world active/passive contrast and compare against ALL covered
    passive alternatives. A class-wide funding bound can exclude targets
    even without enumerating states. Scope, admissibility, causal policy
    identity and coverage are explicit external premises, never inferred
    from successful matrix arithmetic.
    """
    if not worlds:raise ValueError('empty world family')
    compiled=[];pairs=[];clock=None;policy={}
    for w in worlds:
        chart=indexed_chart(w['contract'],w['windows'])
        ck=(chart['windows'],chart['spans'])
        if clock is None:clock=ck
        elif clock!=ck:raise ValueError('different actual clock')
        obs=w['observations'];groups={}
        for name,ids in (('active',fixed_policy_ids),('passive',passive_policy_ids)):
            group={}
            for c in w[name]:
                if c['id'] in group:raise ValueError('duplicate history evaluation')
                v=certified_candidate(chart,c,obs);group[c['id']]=v
                if c['id'] in ids:
                    key=(name,c['id']);digest=v['receipts']['policy']
                    if key in policy and policy[key]!=digest:raise ValueError('fixed policy identity changed')
                    policy[key]=digest
            groups[name]=group
        a,b=groups['active'],groups['passive']
        caps={k:whole_class_funding_outer(chart,obs,w.get(k+'_funding')) for k in ('active','passive')}
        ct={k:chart['contract'][k] for k in ('source','boundary','clock','resources','unit')}
        compiled.append(dict(id=w['id'],contract=ct,residuals=w['residuals'],
            active=[v['row'] for v in a.values()],passive=[v['row'] for v in b.values()],
            active_covered=w['active_covered'],passive_covered=w['passive_covered'],
            active_class_net_upper=caps['active'],passive_class_net_upper=caps['passive']))
        table={}
        duals=w.get('paired_duals',{})
        for ai,av in a.items():
            for bi,bv in b.items():
                if (ai,bi) not in duals:continue
                l,u=paired_history_bracket(av,bv,obs,duals[(ai,bi)])
                table[(ai,bi)]=(exact_work(l),exact_work(u))
        # A pair cannot establish a feasible lower unless active returns;
        # an upper can use only a feasible passive comparator.
        def pair_bounds(ai,bi):
            l,u=table.get((ai,bi),(None,None))
            aa=net_row(a[ai]['row']);bb=net_row(b[bi]['row'])
            l0=None if aa[0] is None or bb[1] is None else aa[0]-bb[1]
            u0=None if aa[1] is None or bb[0] is None else aa[1]-bb[0]
            lows=[x for x in (l,l0) if x is not None]
            highs=[x for x in (u,u0) if x is not None]
            L=max(lows) if lows and a[ai]['row']['return']=='verified' else None
            U=min(highs) if highs and b[bi]['row']['return']=='verified' else None
            if L is not None and U is not None and L>U:raise ValueError('paired bounds inconsistent')
            return L,U
        pl={}
        for ai in a:
            ls=[pair_bounds(ai,bi)[0] for bi in b]
            pl[ai]=min(ls) if w['passive_covered'] and ls and all(x is not None for x in ls) else None
        # max over active candidates, min over available passive witnesses.
        pu=[]
        for ai in a:
            us=[pair_bounds(ai,bi)[1] for bi in b];us=[x for x in us if x is not None]
            pu.append(min(us) if us else None)
        hi=max(pu) if w['active_covered'] and pu and all(x is not None for x in pu) else None
        pairs.append(dict(id=w['id'],fixed_lowers=pl,world_upper=hi,contrasts=table))
    z=joint_uncertainty(compiled,worlds_covered=worlds_covered,
        fixed_policy_ids=fixed_policy_ids,passive_policy_ids=passive_policy_ids)
    # Tighten the existing robust endpoint without changing quantifiers.
    def max_known(*v):
        x=[a for a in v if a is not None];return max(x) if x else None
    def min_known(*v):
        x=[a for a in v if a is not None];return min(x) if x else None
    ep=z['active_advantage'];world_uppers=[]
    for w,p in zip(z['worlds'],pairs):
        world_uppers.append(min_known(w['advantage'][1],p['world_upper']))
    fixed={}
    for k in fixed_policy_ids:
        values=[]
        for w,p in zip(z['worlds'],pairs):
            # Reuse world-specific independent lower where available.
            # The prior robust policy lower remains a fallback below.
            values.append(p['fixed_lowers'].get(k))
        v=min(values) if worlds_covered and all(x is not None for x in values) else None
        fixed[k]=max_known(v,z['fixed_policies'][k]['advantage_lower'])
    ep['robust_lower']=max_known(ep['robust_lower'],*fixed.values())
    ep['robust_upper']=min_known(ep['robust_upper'],*world_uppers)
    if worlds_covered and all(x is not None for x in world_uppers):
        ep['optimistic_upper']=min_known(ep['optimistic_upper'],max(world_uppers))
    if ep['robust_lower'] is not None and any(x is not None and ep['robust_lower']>x for x in
          (ep['robust_upper'],ep['optimistic_upper'])):raise ValueError('contradictory robust contrast')
    ep['status']='POSITIVE_CONDITIONAL' if ep['robust_lower'] is not None and ep['robust_lower']>0 else (
        'NONPOSITIVE_ROBUST_CONDITIONAL' if ep['robust_upper'] is not None and ep['robust_upper']<=0 else 'UNRESOLVED')
    return dict(z,paired=pairs,paired_fixed_lowers=fixed,physical_admission=False)

def correlated_gate_fixture():
    ct=dict(source='fixture',boundary='fixture',clock='same',resources='same',
            unit='normalized work',frame='same',basis='same',calibration='fixture')
    windows=[dict(id='a',start_s=0,end_s=1,modes=2)]
    chart=indexed_chart(ct,windows);I=S.eye(2)
    receipts={k:'fixture:'+k for k in ('material','response','cost','policy','restoration','admissibility')}
    def candidate(id,form,ret='verified'):
        return dict(id=id,chart=chart,forms_lower={'a':form},forms_upper={'a':form},
                    cost=[0,0],duals={'upper':[1]},receipts=receipts,**{'return':ret})
    a=candidate('a',S.diag(1,0));p=candidate('p',S.diag(1,0))
    w=dict(id='w',contract=ct,windows=windows,observations=[(I,1,1)],
           residuals={k:'fixture:'+k for k in UNCERTAINTY_AXES},
           active=[a],passive=[p],active_covered=True,passive_covered=True,
           paired_duals={('a','p'):{'lower':[0],'upper':[0]}})
    z=correlated_history_gate([w],worlds_covered=True,fixed_policy_ids=('a',),passive_policy_ids=('p',))
    assert z['active_advantage']['robust_lower']==0 and z['active_advantage']['robust_upper']==0
    assert z['passive_net']['robust_lower']==0
    # No passive enumeration: a class-wide funding certificate still
    # supplies an absolute outer, but not a positive inner witness.
    fund=dict(chart=chart,evidence_id='fixture:funding',class_scope='all_admissible_policies',
              complete_net_accounting=True,duals={'upper':[1]},other_input_upper=0,
              storage_release_upper=0,mandatory_loss_lower=0)
    w2=dict(w,passive=[],active=[],active_covered=False,passive_covered=False,
            active_funding=fund,passive_funding=fund)
    z=correlated_history_gate([w2],worlds_covered=True)
    assert z['passive_net']['optimistic_upper']==1 and z['passive_net']['robust_lower'] is None
    w3=dict(w,passive_covered=False)
    z=correlated_history_gate([w3],worlds_covered=True,fixed_policy_ids=('a',))
    assert z['active_advantage']['robust_lower'] is None
    w4=dict(w,active=[candidate('a',S.diag(1,0),'unknown')])
    z=correlated_history_gate([w4],worlds_covered=True,fixed_policy_ids=('a',))
    assert z['active_advantage']['robust_lower'] is None
    print('PASS correlated history gate, paired cancellation, class funding and return controls',flush=True)

if __name__=='__main__':correlated_gate_fixture()

# Direct historical load observations are not RMS source covariance.
# Keep the actual metered boundary and the replenishment deduction.
def observed_load_work(contract, *, useful_work=None, external_paid=None,
                       storage_change=None, other_natural_upper=None,
                       clock_seconds=None, restored=False):
    """Retrospective arithmetic on INTEGRATED, independently certified
    same-boundary joules, not a procedure for generating or collecting
    atmospheric electricity. A nominal point power is NOT a work bound.
    Useful denotes the selected exported/load work; input costs and
    storage are separate. Nonnegative unlisted losses are assumed.
    Other natural input is separate from the selected source.
    """
    if set(contract)!={'source','boundary','clock','resources','unit'} or contract['unit']!='J' or any(
            not isinstance(x,str) or not x for x in contract.values()):
        raise ValueError('physical work chart')
    if type(restored) is not bool:raise ValueError('explicit restoration')
    u,c=interval(useful_work),interval(external_paid)
    T=None if clock_seconds is None else q(clock_seconds)
    if T is not None and T<=0:raise ValueError('positive clock')
    if restored and storage_change is not None and tuple(map(q,storage_change))!=(0,0):
        raise ValueError('restoration contradiction')
    change=(0,0) if restored else storage_change
    if change is not None:
        change=tuple(None if x is None else q(x) for x in change)
        if change[0] is not None and change[1] is not None and change[0]>change[1]:
            raise ValueError('storage interval')
    other=None if other_natural_upper is None else q(other_natural_upper)
    if other is not None and other<0:raise ValueError('nonnegative other funding upper')
    # N_selected = load + losses + delta_U - controller - other.
    # Only a lower is implied; unmeasured loss prevents an upper.
    source_lower=None
    if u is not None and c is not None and c[1] is not None and change is not None and change[0] is not None and other is not None:
        source_lower=u[0]+change[0]-c[1]-other
    row=dict(id='observed-load',contract=contract,useful=u,cost=c,
             **{'return':'verified' if restored else 'unknown'})
    lower,upper=net_row(row)
    # No period, no sustained power bound. A verified observed cycle
    # still needs policy repetition/availability and scope separately.
    return dict(selected_natural_signed_lower_J=source_lower,
                observed_cycle_net_J=(lower,upper),
                observed_cycle_mean_W=(None if lower is None or T is None else lower/T,
                                       None if upper is None or T is None else upper/T),
                sustained_net_W=None,physical_admission=False)

def observed_load_fixture():
    ct=dict(source='fixture',boundary='fixture',clock='fixture',resources='fixture',unit='J')
    a=observed_load_work(ct,useful_work=[8,9],external_paid=[1,2],
                         storage_change=[-5,-4],other_natural_upper=1,clock_seconds=2)
    assert a['selected_natural_signed_lower_J']==0
    assert a['observed_cycle_net_J']==(None,8)
    a=observed_load_work(ct,useful_work=[8,9],external_paid=[1,2],
                         restored=True,other_natural_upper=1,clock_seconds=2)
    assert a['selected_natural_signed_lower_J']==5
    assert a['observed_cycle_mean_W']==(3,4)
    assert a['sustained_net_W'] is None
    a=observed_load_work(ct)
    assert a['selected_natural_signed_lower_J'] is None
    assert a['observed_cycle_mean_W']==(None,None)
    print('PASS direct observed work, storage debit and incomplete clock controls',flush=True)

if __name__=='__main__':observed_load_fixture()

# Natural-state observational contrasts do not identify a controlled
# material effect. The residual includes source history, mapping,
# sampling, other physics and measurement differences.
def natural_state_contrast(a,b,*,mismatch=None):
    """Two comparable reported signed scalar observables, same units
    and definition. Intervals are supplied evidence, not uncertainty
    inferred from rounded publication numbers. If mismatch is provided,
    it must bound the entire signed difference NOT due to material
    state on the target common-source contrast. No causal assumption
    follows from a shared Kp bin or equal external scalar index.
    """
    def signed(v):
        if v is None:return (None,None)
        l,u=tuple(None if x is None else q(x) for x in v)
        if l is not None and u is not None and l>u:
            raise ValueError('inverted signed interval')
        return l,u
    def sub(x,y):
        return (None if x[0] is None or y[1] is None else x[0]-y[1],
                None if x[1] is None or y[0] is None else x[1]-y[0])
    observed=sub(signed(a),signed(b))
    effect=sub(observed,signed(mismatch))
    return dict(observed_contrast=observed,material_contrast=effect,
                material_positive=(effect[0] is not None and effect[0]>0),
                material_nonpositive=(effect[1] is not None and effect[1]<=0),
                useful_work_bound=None,physical_admission=False)

def natural_state_contrast_fixture():
    x=natural_state_contrast([31,31],[24,24])
    assert x['observed_contrast']==(7,7)
    assert x['material_contrast']==(None,None)
    assert not x['material_positive'] and x['useful_work_bound'] is None
    # Synthetic mismatch bounds, not measured errors of the DMSP study.
    assert natural_state_contrast([31,31],[24,24],mismatch=[-2,2])['material_contrast']==(5,9)
    assert not natural_state_contrast([31,31],[24,24],mismatch=[-8,8])['material_positive']
    assert natural_state_contrast([24,24],[31,31],mismatch=[-2,2])['material_nonpositive']
    assert natural_state_contrast([30,32],[23,25],mismatch=[None,2])['material_contrast']==(3,None)
    print('PASS natural contrast, missing confounder and reversed association controls',flush=True)

if __name__=='__main__':natural_state_contrast_fixture()

def observed_terminal_history(contract,windows,*,clock_start_s,clock_end_s,
                              external_paid=None,storage_change=None,
                              other_natural_upper=None,restored=False,useful_boundary_admitted=False):
    """Retrospective direct-work certificate, using the existing
    observation dual on each actual terminal/clock bin. Explicit
    missing bins retain unknown upper/lower; no deletion of quiet
    or unfavorable windows. Signed terminal work is not automatically
    useful gross export. A separately admitted nonnegative useful
    output boundary is needed before calling observed_load_work.
    """
    from solar_earth_observation_certificate import terminal_power_bounds
    if set(contract)!={'source','boundary','clock','resources','unit'} or contract['unit']!='J' or any(
            not isinstance(v,str) or not v for v in contract.values()):
        raise ValueError('integrated work identity')
    start,end=map(q,(clock_start_s,clock_end_s))
    if end<=start or not windows:raise ValueError('positive complete clock')
    last=start;lo=hi=F(0);seen=set()
    for row in windows:
        if row['contract']!=contract or row['id'] in seen:raise ValueError('terminal carrier')
        seen.add(row['id']);a,b=map(q,(row['start_s'],row['end_s']))
        if a!=last or b<=a or b>end:raise ValueError('gap or overlap in work clock')
        last=b
        if row.get('observations') is None:
            l,u=None,None
        else:
            l,u=terminal_power_bounds(row['observations'],row.get('duals',{}),
                       row.get('voltage_scale',1),row.get('current_scale',1))
        l,u=(None if x is None else F(str(x)) for x in (l,u))
        lo=None if lo is None or l is None else lo+(b-a)*l
        hi=None if hi is None or u is None else hi+(b-a)*u
    if last!=end:raise ValueError('uncovered clock tail')
    # Only a certified nonnegative lower on the useful terminal allows
    # the existing unsigned gross-load consumer. Signed return or
    # unknown sign is retained instead of truncating it.
    result=None
    if type(useful_boundary_admitted) is not bool:raise ValueError('explicit useful boundary premise')
    if useful_boundary_admitted and lo is not None and lo>=0:
        result=observed_load_work(contract,useful_work=(lo,hi),
                    external_paid=external_paid,storage_change=storage_change,
                    other_natural_upper=other_natural_upper,clock_seconds=end-start,
                    restored=restored)
    return dict(signed_terminal_work_J=(lo,hi),duration_s=end-start,
                conditional_load_gate=result,physical_admission=False)

def observed_terminal_history_fixture():
    from solar_earth_observation_certificate import terminal_power_form
    ct=dict(source='fixture',boundary='fixture',clock='fixture',resources='fixture',unit='J')
    D=terminal_power_form()
    def row(id,a,b,obs):
        return dict(id=id,contract=ct,start_s=a,end_s=b,observations=obs,
                    duals={'lower':[1],'upper':[1]})
    a=row('a',0,2,[(D,1,2)]);b=row('b',2,3,[(D,2,3)])
    z=observed_terminal_history(ct,[a,b],clock_start_s=0,clock_end_s=3,
                     external_paid=[0,0],other_natural_upper=0,restored=True,useful_boundary_admitted=True)
    assert z['signed_terminal_work_J']==(4,7)
    assert z['conditional_load_gate']['observed_cycle_mean_W']==(F(4,3),F(7,3))
    z=observed_terminal_history(ct,[a,dict(b,observations=None)],clock_start_s=0,clock_end_s=3)
    assert z['signed_terminal_work_J']==(None,None) and z['conditional_load_gate'] is None
    z=observed_terminal_history(ct,[row('a',0,3,[(D,-2,-1)])],clock_start_s=0,clock_end_s=3)
    assert z['signed_terminal_work_J']==(-6,-3) and z['conditional_load_gate'] is None
    try:observed_terminal_history(ct,[a],clock_start_s=0,clock_end_s=3)
    except ValueError:pass
    else:raise AssertionError('uncovered clock tail accepted')
    print('PASS direct signed terminal history, missing bin and actual clock controls',flush=True)

if __name__=='__main__':observed_terminal_history_fixture()
