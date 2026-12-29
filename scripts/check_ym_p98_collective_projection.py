from itertools import product, combinations
from fractions import Fraction as Q
import numpy as np

# Actual periodic 4D cellular curl and thin skeleton. Numerical projector
# identities checked separately from exact incidence inventory assertions.
checks = 0
for b,L in [(2,6),(3,9)]:
    sites=list(product(range(L),repeat=4)); idx={x:i for i,x in enumerate(sites)}
    def step(x,i):
        y=list(x); y[i]=(y[i]+1)%L; return tuple(y)
    # Build removed-link columns and face inventory without dense full curl.
    removed=[(x,i) for x in sites for i in range(4) if all(x[j]%b==0 for j in range(4) if j!=i)]
    rid={e:i for i,e in enumerate(removed)}
    faces=[]; by=[[] for _ in removed]
    for x in sites:
        for i,j in combinations(range(4),2):
            terms=[((x,i),1),((step(x,i),j),1),((step(x,j),i),-1),((x,j),-1)]
            row=[(rid[e],s) for e,s in terms if e in rid]
            f=len(faces); faces.append(row)
            assert len(row)<=2; checks+=1
            for k,s in row: by[k].append(f)
    pending=set(range(len(removed))); nstar=nsingle=0; active=set()
    while pending:
        start=pending.pop(); comp={start}; stack=[start]; fs=set()
        while stack:
            k=stack.pop()
            for f in by[k]:
                fs.add(f)
                for h,_ in faces[f]:
                    if h not in comp:
                        comp.add(h); pending.remove(h); stack.append(h)
        assert not (fs&active); active|=fs; checks+=1
        assert (len(comp),len(fs)) in ((1,6),(8,24)); checks+=1
        nstar+=len(comp)==8; nsingle+=len(comp)==1
    assert nstar==(L//b)**4; checks+=1
    assert nsingle==4*(b-2)*(L//b)**4; checks+=1
    print('period',L,'block',b,'stars',nstar,'singletons',nsingle,'untouched',len(faces)-len(active))
# Exact temporal power-law decrement bounds via binomial expansion.
for t in range(1,101):
    for s in range(1,11):
        d=Q(1,t**8)-Q(1,(t+s)**8)
        assert Q(8*s,(t+s)**9)<=d<=Q(8*s,t**9); checks+=1
# Fourier projection onto curl image at nonzero momentum.
rng=np.random.default_rng(98)
num=0
for _ in range(100):
    p=rng.uniform(-np.pi,np.pi,4); k=np.exp(1j*p)-1
    D=np.zeros((6,4),complex)
    for a,(i,j) in enumerate(combinations(range(4),2)):
        D[a,j]=k[i]; D[a,i]=-k[j]
    P=D@D.conj().T/np.vdot(k,k).real
    assert np.max(abs(P@P-P))<1e-12
    assert abs(np.trace(P)-3)<1e-12
    num+=2
print(checks,'exact inventory/decrement checks PASS;',num,'floating Fourier controls PASS')
