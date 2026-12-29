"""Independent full pair-matrix replay for completely closed admission banks."""
import collections,json,itertools,time
from pathlib import Path
import numpy as np
from check_pnp_bidi_mixed_owner_gain_20261215 import ids,verify
P=Path(__file__).resolve().parent

def verify_closed():
    C=json.loads((P/'columns.json').read_text());S=list(map(set,C));X=json.loads((P/'incumbent.json').read_text());z=json.loads((P/'recombined.json').read_text());a=json.loads((P/'collective-admission.json').read_text());t=time.monotonic()
    for q in json.loads((P/'recombined-retry.json').read_text()):z[q['index']]['run']=q['run']
    tests=collections.defaultdict(dict)
    for q in a['tests']:
        if q['run']['status']=='EXACT' and len(q['run']['best'])+2<64:tests[q['index']][tuple(q['pair'])]=q['run']
    T=collections.Counter();out=[]
    for f in a['filters']:
        i=f['index'];claimed={(int(j),k) for j,v in f['survivors'].items() for k in ids(v)}
        if not claimed<=tests[i].keys():continue
        e=z[i];g=[X,e['L'],e['R']];verify(C,*g,e['run']);V=set().union(*map(set,g));O=sorted(set(range(len(C)))-V);m=len(O);rows=sorted(V);ix={j:k for k,j in enumerate(rows)}
        H=np.array([[bool(S[j]&S[k]) for k in rows] for j in O],dtype=bool)
        ok=np.triu(np.array([[not(S[j]&S[k]) for k in O] for j in O],dtype=bool),1);got=np.zeros((m,m),dtype=bool)
        for leaf in e['run']['trace']:
            if leaf['kind']!='bound':continue
            f0=list(ids(leaf['F']));v0=list(ids(leaf['V']));alive=~np.logical_or(H[:,[ix[j] for j in f0]].any(axis=1)[:,None],H[:,[ix[j] for j in f0]].any(axis=1)[None,:])
            upper=np.full((m,m),len(f0)+2,dtype=np.int16)
            # Recompute cardinality minus number of surviving disjoint edges.
            A={j:~(H[:,ix[j]][:,None]|H[:,ix[j]][None,:]) for j in v0}
            for j in v0:upper+=A[j]
            for j,k in leaf['matching']:upper-=A[j]&A[k]
            got|=alive&(upper>=64);T['leafMatrices']+=1
        got&=ok;real={(O[j],O[k]) for j,k in zip(*np.nonzero(got))};assert real==claimed
        for j,k in sorted(real):
            g0=[[h for h in w if not S[h]&(S[j]|S[k])] for w in g];verify(C,*g0,tests[i][j,k]);T['exactPairReplays']+=1
        T['banks']+=1;T['disjointPairs']+=int(ok.sum());T['survivingPairs']+=len(real);out.append(i)
    assert len(out)==6
    return dict(T,indices=out,seconds=time.monotonic()-t)
if __name__=='__main__':print(json.dumps(verify_closed()))
