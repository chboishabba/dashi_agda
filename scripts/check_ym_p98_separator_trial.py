"""Exact finite separator/positive residual controls; not continuous Wilson integration."""
from fractions import Fraction as Q
from itertools import product


def mean(p, x):
    return sum(a*b for a, b in zip(p, x))


def cov(p, x, y):
    return mean(p, [a*b for a,b in zip(x,y)])-mean(p,x)*mean(p,y)


def cum(p, x, y, z):
    a,b,c = (mean(p,v) for v in (x,y,z))
    return mean(p, [(i-a)*(j-b)*(k-c) for i,j,k in zip(x,y,z)])


def norm(w):
    s=sum(w)
    return [Q(x,s) for x in w]


def check(seed):
    # Arbitrarily correlated boundary, independent interiors conditional on it.
    # Positive residual costs are integer powers of a common rational tilt base.
    ps=norm([seed+1, 3, 5])
    z=Q(1+seed%4,5)
    ss=list(range(3))
    states=list(product(range(3), range(2)))
    allp=[]; allf=[]; alld=[]; allx=[]
    tilted=[]; qweights=[]; mf=[]; md=[]; mx=[]; cfd=[]; cfx=[]; cdx=[]; cc=[]
    base2=[]; tiltv=[]; allflag=[]; probs=[]; h2upper=[]
    n=0
    for s,p in zip(ss,ps):
        pa=norm([1+(seed+s+i*i)%7 for i in range(3)])
        pb=norm([1+(2*seed+s+j)%5 for j in range(2)])
        ua=[(seed+s+2*i)%6 for i in range(3)]
        ub=[(2*seed+s+j)%4 for j in range(2)]
        wa=[z**u for u in ua]; wb=[z**u for u in ub]
        qa=mean(pa,wa); qb=mean(pb,wb)
        ta=norm([p*w for p,w in zip(pa,wa)])
        tb=norm([p*w for p,w in zip(pb,wb)])
        for pp,tt,uu,ww,q in [(pa,ta,ua,wa,qa),(pb,tb,ub,wb,qb)]:
            sq=[u*u for u in uu]
            assert mean(tt,sq)<=mean(pp,sq); n+=1
            assert cov(tt,uu,uu)<=mean(pp,sq); n+=1
            pair=sum(a*b*(i*i-j*j)*(wi-wj) for a,i,wi in zip(pp,uu,ww) for b,j,wj in zip(pp,uu,ww))
            assert 2*(mean(pp,[i*i*w for i,w in zip(uu,ww)])-mean(pp,sq)*q)==pair<=0; n+=1
            assert sum(abs(a-b) for a,b in zip(pp,tt))/2 <= 1-q; n+=1
            assert cov(tt,uu,uu)>=0; n+=1
        f=[(i-s)**2-seed%3 for i,j in states]
        d=[(j+2*s)-(2*j-s)**2 for i,j in states]  # signed two-placement mark
        x=[ua[i]+ub[j] for i,j in states]
        p0=[pa[i]*pb[j] for i,j in states]; pt=[ta[i]*tb[j] for i,j in states]
        assert sum(pt)==1; n+=1
        assert all(a*z**u==qa*qb*b for a,u,b in zip(p0,x,pt)); n+=1
        assert cov(pt,x,x)==cov(ta,ua,ua)+cov(tb,ub,ub); n+=1
        base2.append(mean(pa,[u*u for u in ua])+mean(pb,[u*u for u in ub]))
        tiltv.append(cov(pt,x,x)); assert tiltv[-1]<=base2[-1]; n+=1
        assert cov(pt,f,d)==0 and cum(pt,f,d,x)==0; n+=2
        qweights.append(p*qa*qb)
        mf.append(mean(pt,f)); md.append(mean(pt,d)); mx.append(mean(pt,x))
        cfd.append(cov(pt,f,d)); cfx.append(cov(pt,f,x)); cdx.append(cov(pt,d,x)); cc.append(cum(pt,f,d,x))
        allp.extend(p*a for a in p0); tilted.extend(p*a*z**u for a,u in zip(p0,x)); allf.extend(f); alld.extend(d); allx.extend(x)
        allflag.append(p*(1-qa)*(1-qb))
        probs.append(p*mean(p0,[(1-wa[i])*(1-wb[j]) for i,j in states]))
        # A deliberately overlapping mark checks the full five-term cumulance.
    qt=norm(qweights); pt=norm(tilted)
    assert sum(allflag)==sum(probs); n+=1
    assert mean(ps,tiltv)<=mean(ps,base2); n+=1
    assert cov(pt,allf,alld)==cov(qt,mf,md); n+=1
    assert cum(pt,allf,alld,allx)==cum(qt,mf,md,mx)+cov(qt,mf,cdx)+cov(qt,md,cfx); n+=1
    for aa,bb in [(allf,alld),([f+d*x for f,d,x in zip(allf,alld,allx)],alld),(allf,[f*d for f,d in zip(allf,alld)])]:
        a=[]; b=[]; c=[]; ab=[]; ac=[]; bc=[]; abc=[]
        for s in ss:
            sl=slice(6*s,6*s+6); p=norm(tilted[sl]); u,v,w=aa[sl],bb[sl],allx[sl]
            a.append(mean(p,u)); b.append(mean(p,v)); c.append(mean(p,w))
            ab.append(cov(p,u,v)); ac.append(cov(p,u,w)); bc.append(cov(p,v,w)); abc.append(cum(p,u,v,w))
        assert cum(pt,aa,bb,allx)==mean(qt,abc)+cum(qt,a,b,c)+cov(qt,a,bc)+cov(qt,b,ac)+cov(qt,c,ab); n+=1
    return n


def main():
    checks=sum(check(i) for i in range(1,161))
    print(f'{checks} exact rational assertions PASS')


if __name__=='__main__':
    main()
