# Independently replay recorded capacity proofs, open boundary and rational witnesses.
# No new optimization is invoked. Old 82 demands retain previously replayed provenance.
import json,copy,sys
from pathlib import Path
from fractions import Fraction
from check_pnp_bidi_collective_capacity_20261215 import inventory,states
from check_pnp_bidi_collective_frontier_20261215 import frontier,bound
from check_pnp_bidi_collective_fraction_20261215 import validate
P=Path(__file__).resolve().parent

def exact(C,n,E,Y,A,z):
    S=list(map(set,C));Y=set(Y);A=set(A);g=set();p={};beta={};alpha={}
    assert len({r for j in Y for r in S[j]})==3*len(Y) and not A&Y
    assert all(not S[j].intersection(set().union(*(S[k] for k in Y))) for j in A)
    for i,w in z['alpha']:
        assert 0<=i<len(E) and type(w) is int and w>0 and i not in alpha;alpha[i]=w
        G,D=map(set,E[i]);assert G<=Y and not D&Y;g|=G
        for j in D:p[j]=p.get(j,0)+w
    for r,w in z['beta']:
        assert 0<=r<n and type(w) is int and w>0 and r not in beta;beta[r]=w
    delta=sum(alpha.values())-sum(beta.values());assert delta>0
    d={j:max(0,p.get(j,0)-sum(beta.get(r,0) for r in c)) for j,c in enumerate(S)};assert all(d[j]==0 for j in A)
    G=set().union(*(S[j] for j in g));D=[[j,d[j]] for j in range(len(C)) if d[j] and not S[j]&G]
    proof=dict(guard=sorted(g),deficit=D,gap=delta,alphaTerms=len(alpha),betaTerms=len(beta));assert proof==z['proof'];return proof

def main():
    C=json.loads((P/'columns.json').read_text());h=2166136261
    for c in C:
        for r in c:h=((h^r)*16777619)&0xffffffff
    assert h==2953556593 and len(C)==576
    old=json.loads((P/'selected_proofs.json').read_text())['clauses'];d=json.loads((P/'conditioned.json').read_text());tags=('full','conditioned');logs=[json.loads((P/(tag+'-transport-10k.json')).read_text()) for tag in tags];E=inventory(C,192,old,logs);a=json.loads((P/'collective-actual.json').read_text());f=json.loads((P/'collective-frontier.json').read_text());s=json.loads((P/'collective-strict.json').read_text());T=dict(probes=0,certs=0,frontier=0,frontierCerts=0,transportChecks=0,fractional=0,mutations=0);pool={}
    assert a['clauses']==len(E)
    for tag,z,B in zip(tags,logs,(range(len(C)),d['bank'])):
        lookup={x['node']:x for x in states(C,192,B,z,old)}
        for i,x in enumerate(a['events'][tag]):
            q=lookup[x['node']];Y=q['Y'];A=set(q['A']);j=x['pin']
            if j is not None:assert j in A and q['pivot'] in C[j];Y=Y+[j];A={k for k in A if not set(C[k])&set(C[j])}
            assert Y==x['Y'] and A==set(x['A']) and x['open']==(q['status']=='UNKNOWN');T['probes']+=1
            for mode,F in [('rows',E[:192]),('all',E)]:
                if x[mode]['status']=='CERT':pool[tag,i,mode]=exact(C,192,F,Y,A,x[mode]);T['certs']+=1
        ff=frontier(C,192,B,z,old);assert ff==[{k:x[k] for k in ('node','choice','Y','A')} for x in f[tag]]
        T['frontier']+=len(ff)
    for tag in tags:
        for x in f[tag]:
            for mode,F in [('rows',E[:192]),('all',E)]:
                if x[mode]['status']=='CERT':exact(C,192,F,x['Y'],x['A'],x[mode]);T['frontierCerts']+=1
            for test,b in x['transport'].items():
                v=pool[tuple(b['origin'])];q=bound(C,192,v,x['Y'],x['A']);assert q=={k:w for k,w in b.items() if k!='origin'};assert q['OR'] if test=='OR' else q[test]<q['gap'];T['transportChecks']+=1
    x=next(x for x in f['full'] if x['node']==s['node'] and x['choice']==s['choice']);I=[i for i,w in x['all']['alpha'] if i>=192];assert I==s['learnedIndices'] and len(I)==2;req=[set(E[i][1]) for i in I]
    assert [sorted(set(x['A'])&e) for e in req]==s['liveDomains'];assert [list(E[i][0]) for i in I]==s['guards']
    for label,R in [('rows',[]),('first',[req[0]]),('second',[req[1]])]:
        validate(C,192,x['Y'],x['A'],R,s['results'][label]['weights']);T['fractional']+=1
    for kind in ('zeroWeight','missingPrice','missingGuard','alteredDeficit','liveEscape'):
        bad=copy.deepcopy(x['all']);Y=x['Y'].copy();A=x['A'].copy()
        if kind=='zeroWeight':bad['alpha'][0][1]=0
        elif kind=='missingPrice':bad['beta']=[]
        elif kind=='missingGuard':Y.remove(bad['proof']['guard'][0])
        elif kind=='alteredDeficit':bad['proof']['deficit'].pop()
        else:A.append(bad['proof']['deficit'][0][0])
        try:exact(C,192,E,Y,A,bad)
        except AssertionError:T['mutations']+=1
        else:raise AssertionError('mutation accepted: '+kind)
    print(json.dumps(T))
if __name__=='__main__':main()
