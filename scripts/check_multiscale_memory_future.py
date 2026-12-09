#!/usr/bin/env python3
"""Finite intervention/entropy audit using existing biological refinement.
All examples explicitly finite mathematical specimens, not actual biology or
a physical entropy measure. A supplied JSON table must be TOTAL on its
declared state/action carrier; incomplete observational data is not a
deterministic transition table. No guessed hidden transitions.
"""
import argparse,json,math
from collections import Counter
from itertools import product,combinations
from pathlib import Path
from scripts import check_biological_minimal_cube as Bio

def audit(states,actions,step,observe,weights=None):
    states=tuple(states);actions=tuple(actions)
    if not 1<=len(states)<=512 or not 1<=len(actions)<=64 or len(set(actions))!=len(actions):
        raise ValueError("bounded finite carrier")
    if weights is None:weights={s:1 for s in states}
    if set(weights)!=set(states) or any(type(w)is not int or w<=0 for w in weights.values()):
        raise ValueError("explicit positive integer sampling masses")
    history=[];q,sizes=Bio.refine(states,actions,step,observe,history=history)
    coarse=history[0];reps={};quotient={};now={}
    for s in states:
        c=q[s];reps.setdefault(c,s)
        if now.setdefault(c,coarse[s])!=coarse[s]:raise AssertionError("lost old consumer")
        for a in actions:
            target=q[step(a,s)]
            if quotient.setdefault((c,a),target)!=target:raise AssertionError("unstable quotient")
    def witness(x,y):
        d=next(i for i,p in enumerate(history) if p[x]!=p[y])
        word=[]
        for j in range(d,0,-1):
            if history[j-1][x]!=history[j-1][y]:raise AssertionError("not shortest")
            a=next(a for a in actions if history[j-1][step(a,x)]!=history[j-1][step(a,y)])
            word.append(a);x,y=step(a,x),step(a,y)
        if observe(x)==observe(y):raise AssertionError("failed distinguishing word")
        return word
    count=0;longest=0;examples=[]
    for x,y in combinations(reps.values(),2):
        if coarse[x]!=coarse[y]:continue
        word=witness(x,y);count+=1;longest=max(longest,len(word))
        if len(examples)<64:examples.append(dict(left=repr(x),right=repr(y),word=list(word)))
    # Exact integer masses, approximate logs only. This is H(Q) for
    # the declared distribution, not an entropy rate or thermodynamic entropy.
    total=sum(weights.values())
    def mass(code):
        c=Counter()
        for x in states:c[code[x]]+=weights[x]
        return c
    def H(counts):return -sum(n/total*math.log2(n/total) for n in counts)
    c0=mass(coarse);cq=mass(q);hx=H(weights.values());ho=H(c0.values());hq=H(cq.values())
    reopened=hq-ho;irrelevant=hx-hq
    if min(reopened,irrelevant)<-1e-12:raise AssertionError("entropy order")
    return dict(states=len(states),actions=len(actions),classes=sizes,
        current_class_masses=dict(c0),future_class_masses=dict(cq),total_mass=total,
        state_entropy_bits=hx,current_entropy_bits=ho,future_entropy_bits=hq,
        future_reopening_bits=reopened,remaining_residual_bits=irrelevant,
        current_residual_bits=hx-ho,distinguishable_quotient_pairs=count,
        longest_shortest_word=longest,examples=examples,
        quotient_transition_checks=len(states)*len(actions),
        measure="declared finite sampling masses; not thermodynamic entropy",
        actual_physical_source_certified=False)

def fixtures():
    b=(False,True)
    yield "development_existing_cube",Bio.STATES,Bio.ACTIONS,Bio.step,lambda s:s[-1]
    # Existing OrientedZeroFutureQuotientExact: -1,-0,+0,+1.
    yield "abstract_oriented_zero",range(4),("tick",),lambda a,s:min(3,s+1),lambda s:(-1,0,0,1)[s]
    # Existing FullLearningStateFutureQuotientExact. Provenance/replay not
    # read by this update; additional audit consumers can distinguish them.
    yield "learning_existing",list(product(b,repeat=4)),("batch",),lambda a,s:(s[0] or s[1],*s[1:]),lambda s:s[0]
    # Existing DevelopmentalHiddenStateFutureDefectExact.
    yield "development_hidden",list(product(b,repeat=2)),("develop",),lambda a,s:(s[0]^s[1],s[1]),lambda s:s[0]
    # WaveInterferenceRecruitmentExact endpoint, extend with explicit
    # measurement phase flag (before vs after recruitment); not a field PDE.
    yield "field_phase",list(product(b,repeat=2)),("read",),lambda a,s:(s[0],True),lambda s:bool(s[0] and s[1])
    # Exact implicit unit-step shunt specimen from new Agda owner:
    # current at rest zero; threshold 2, v0=0,u=4, q=0 or 2.
    yield "cell_shunt",list(product(b,repeat=2)),("probe",),lambda a,s:(s[0],not s[0]),lambda s:s[1]
    # Explicit finite delayed-event queue: state=(pending, fired now).
    yield "spike_queue",list(product(b,repeat=2)),("tick",),lambda a,s:(False,s[0]),lambda s:s[1]
    # Independent finite quantum measurement toy: Z-basis probabilities
    # of |+>,|-> match; H changes basis. States |0>,|1>,|+>,|->.
    yield "qubit_phase",range(4),("H",),lambda a,s:(2,3,0,1)[s],lambda s:(0,2,1,1)[s]
    # Independent finite two-basin conformation toy, same sequence;
    # probe reveals basin, reset hides readout but preserves basin.
    yield "molecular_basin",list(product(b,repeat=2)),("probe","reset"),lambda a,s:(s[0],s[0] if a=="probe" else False),lambda s:s[1]
    # Finite regulatory accessibility toy at fixed DNA base A; query
    # channel expression (matches finite compiler's closed/open distinction).
    yield "regulatory_access",list(product(b,repeat=2)),("express",),lambda a,s:(s[0],s[0]),lambda s:s[1]

def main():
    p=argparse.ArgumentParser();p.add_argument("--table",type=Path);p.add_argument("--output",type=Path)
    a=p.parse_args()
    if a.table is None:
        result={name:audit(states,actions,step,observe) for name,states,actions,step,observe in fixtures()}
        assert result["development_existing_cube"]["classes"][-1]==18
        assert result["abstract_oriented_zero"]["classes"][-1]==4
        assert result["learning_existing"]["classes"][-1]==3
        assert result["qubit_phase"]["classes"][-1]==4
    else:
        import hashlib
        raw=a.table.read_bytes();t=json.loads(raw)
        if t["schema"]!="dashi.total-finite-memory.v1" or not t.get("source_ref"):
            raise ValueError("declared source table")
        o=t["observation"];trans=t["transition"];actions=t["actions"];n=len(o)
        if len(trans)!=n or any(len(row)!=len(actions) or any(type(j)is not int or not 0<=j<n for j in row) for row in trans):
            raise ValueError("total transition table")
        result=audit(range(n),actions,lambda a,s:trans[s][actions.index(a)],lambda s:o[s],
            dict(enumerate(t["masses"])) if "masses" in t else None)
        result.update(source_ref=t["source_ref"],source_sha256=hashlib.sha256(raw).hexdigest())
    out=json.dumps(result,allow_nan=False,indent=2)
    if a.output:
        with a.output.open("x") as f:f.write(out+"\n")
    else:print(out)
if __name__=="__main__":main()
