"""BA61-64 finite exact controls of signed conditional tangent and collar chain.
Synthetic rational carriers, not Wilson sampling or a proof of L5.
"""
from fractions import Fraction as Q
from itertools import product
from collections import defaultdict


def project(p, f):
    q=defaultdict(Q)
    for x,w in p.items(): q[f(x)]+=w
    return dict(q)


def cond(p, score, f):
    m=project(p,f); n=project({x:w*score[x] for x,w in p.items()},f)
    return {k:n[k]/v for k,v in m.items()}


def norm(p): return sum(abs(v) for v in p.values())


def diff(p,q): return {x:p.get(x,Q(0))-q.get(x,Q(0)) for x in p.keys()|q.keys()}


def normalize(p):
    z=sum(p.values()); return {x:w/z for x,w in p.items()}


def exchange_controls():
    # Arbitrary complete conditional laws, full nonseparable tests. Three iid
    # copies; score can depend on an additional hidden/pinned variable.
    n=0
    states=list(product(range(2),repeat=3))
    for seed in range(1,7):
        p=normalize({x:Q(1+(seed+3*x[0]+7*x[1]+11*x[2]+seed*x[0]*x[1])%13) for x in states})
        for score in ({x:Q(x[2]-x[0]+2*x[1]) for x in states}, {x:Q(x[0]*x[1]) for x in states}):
            b=sum(p[x]*score[x] for x in states)
            u=project(p,lambda x:x[0]);v=project(p,lambda x:x[1]);j=project(p,lambda x:x[:2])
            dp={x:w*(score[x]-b) for x,w in p.items()}
            du=project(dp,lambda x:x[0]);dv=project(dp,lambda x:x[1]);dj=project(dp,lambda x:x[:2])
            d={x:dj[x]-du[x[0]]*v[x[1]]-u[x[0]]*dv[x[1]] for x in j}
            for mask in range(16):
                h=lambda l,r:Q(1 if mask>>(2*l+r)&1 else -1)
                want=sum(h(*x)*w for x,w in d.items())
                for far in (0,1):
                    a0=a1=a2=mean=joint=Q(0)
                    for x,y,z in product(states,repeat=3):
                        w=p[x]*p[y]*p[z]
                        h00=h(x[0],x[1]);h10=h(y[0],x[1]) if far==0 else h(x[0],y[1]);h20=h(z[0],x[1]) if far==0 else h(x[0],z[1])
                        a0+=w*(h00-h10)*score[x]
                        a1+=w*(h10-h20)*score[y]
                        a2+=w*(h00-h10)
                        mean+=w*h20*score[y];joint+=w*h10
                    assert mean==b*joint; n+=1
                    assert want==a0-a1-b*a2; n+=1
    # Exact conditional independence at base does NOT imply tangent independence.
    p={x:Q(1,4) for x in product(range(2),repeat=2)}
    s={x:Q((2*x[0]-1)*(2*x[1]-1)) for x in p}
    dp={x:p[x]*s[x] for x in p}
    assert all(v==0 for v in project(dp,lambda x:x[0]).values())
    assert all(v==0 for v in project(dp,lambda x:x[1]).values())
    assert norm(dp)==1;n+=3
    return n


def chain_controls():
    # Four periodic collar states C0..C3 and three explicit gap marks H0..H2.
    # A local cycle base and optional nonlocal perturbation; last gap omitted.
    n=0; states=list(product(range(2),repeat=7))
    for seed in range(1,7):
        for perturb in (0,1):
            def weight(x):
                c=x[:4];h=x[4:];w=Q(1)
                for i in range(4):w*=1+(seed+i+2*c[i]+3*c[(i+1)%4])%5
                for i in range(3):w*=1+(seed+i+c[i]+2*h[i]+3*c[i+1])%7
                return w*(1+Q(perturb,13)*c[1]*h[2])
            p=normalize({x:weight(x) for x in states})
            for nonlocal_score in (0,1):
                A={x:Q(sum((i+1)*x[i]*x[(i+1)%4] for i in range(4))+sum((i+2)*x[i+4]*(x[i]-x[i+1]) for i in range(3))+nonlocal_score*x[4]*x[6]) for x in states}
                b=sum(p[x]*A[x] for x in states);B=max(abs(v) for v in A.values());dp={x:p[x]*(A[x]-b) for x in states}
                root=lambda x:x[:1]
                mu=project(p,root);dmu=project(dp,root);t=mu.copy();dt=dmu.copy()
                score_hat={x:cond(p,A,root)[root(x)]-b for x in states}
                start=root; E=Q(0);DE=Q(0)
                for i in range(3):
                    prefix=lambda x,i=i:x[:i+1]+x[4:4+i]
                    nxt=lambda x,i=i:x[:i+2]+x[4:5+i]
                    key=lambda x,i=i:(x[0],x[i])
                    edge=lambda x,i=i:(x[0],x[i],x[i+1],x[4+i])
                    marginal=project(p,key);m_edge=project(p,edge);ca=cond(p,A,key);cb=cond(p,A,edge)
                    K={z:m_edge[z]/marginal[z[:2]] for z in m_edge};DS={z:cb[z]-ca[z[:2]] for z in K}
                    for z in marginal:
                        assert sum(K[y] for y in K if y[:2]==z)==1;n+=1
                        assert sum(K[y]*DS[y] for y in K if y[:2]==z)==0;n+=1
                    for x in states:score_hat[x]+=DS[edge(x)]
                    actual=project(p,nxt);da=project(dp,nxt)
                    prop={};dprop={};tp={};tdp={}
                    for x in actual:
                        c=x[:i+2];h=x[i+2:];prev=c[:-1]+h[:-1];e=(c[0],c[-2],c[-1],h[-1]);k=K[e];dk=k*DS[e]
                        prop[x]=mu[prev]*k;dprop[x]=dmu[prev]*k+mu[prev]*dk
                        tp[x]=t[prev]*k;tdp[x]=dt[prev]*k+t[prev]*dk
                    eps=norm(diff(actual,prop));deps=norm(diff(da,dprop))
                    DE+=deps+2*B*E;E+=eps
                    assert norm(diff(actual,tp))<=E;n+=1
                    assert norm(diff(da,tdp))<=DE;n+=1
                    # Exact local edge marginals preserved in the chain.
                    assert project(tp,lambda x,i=i:(x[0],x[i],x[i+1],x[-1]))==m_edge;n+=1
                    if not perturb:assert eps==0;n+=1
                    if not perturb and not nonlocal_score:assert deps==0;n+=1
                    mu,dmu,t,dt=actual,da,tp,tdp
                for x in states:assert dt[x]==t[x]*score_hat[x];n+=1
                assert sum(dt.values())==0;n+=1
                # Exact martingale orthogonality, including root score.
                def inc(x,i):
                    if i<0:return cond(p,A,root)[root(x)]-b
                    k=lambda y:(y[0],y[i]);e=lambda y:(y[0],y[i],y[i+1],y[4+i])
                    return cond(p,A,e)[e(x)]-cond(p,A,k)[k(x)]
                incs=[{x:inc(x,i) for x in states} for i in range(-1,3)]
                for i in range(4):
                    for j in range(i):assert sum(t[x]*incs[i][x]*incs[j][x] for x in states)==0;n+=1
                assert sum(t[x]*score_hat[x]**2 for x in states)==sum(sum(t[x]*d[x]**2 for x in states) for d in incs);n+=1
    return n

if __name__=='__main__':
    a=exchange_controls();print('signed exchange and tangent negative controls',a,flush=True)
    b=chain_controls();print('neutral chain, derivative, exact edge marginals and orthogonality',b,flush=True)
    print('PASS',a+b,'exact rational assertions; synthetic carriers only',flush=True)
