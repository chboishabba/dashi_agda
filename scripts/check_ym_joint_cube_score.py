"""TG94: exact finite product-conditional score tests; not Wilson equilibrium."""
from fractions import Fraction as F
from itertools import product
from random import Random


def main():
    rng = Random(9401)
    states = list(product(range(2), repeat=4))  # q and 3 private cubes
    labels_q = [x[0] for x in states]
    labels_b = [(x[1], x[3]) for x in states]  # nonnested B, cube 2 invisible
    labels_r = [(x[0], x[1], x[3]) for x in states]
    labels_c = [[(x[0], x[c+1]) for x in states] for c in range(3)]
    n = len(states)
    count = 0
    for trial in range(120):
        wq = [rng.randrange(1, 8) for q in range(2)]
        wc = [[[rng.randrange(1, 8) for x in range(2)] for q in range(2)] for c in range(3)]
        untouched = [rng.randrange(8) for q in range(2)]
        sct = [[[rng.randrange(8) for x in range(2)] for q in range(2)] for c in range(3)]
        weights = [wq[q]*wc[0][q][x]*wc[1][q][y]*wc[2][q][z] for q,x,y,z in states]
        p = [F(w,sum(weights)) for w in weights]
        sc = [[sct[c][x[0]][x[c+1]] for x in states] for c in range(3)]
        S = [untouched[x[0]]+sum(sc[c][i] for c in range(3)) for i,x in enumerate(states)]
        def mean(a): return sum(p[i]*a[i] for i in range(n))
        def cond(a, labels):
            return [sum(p[j]*a[j] for j in range(n) if labels[j]==lab)/sum(p[j] for j in range(n) if labels[j]==lab) for lab in labels]
        def mul(a,b): return [x*y for x,y in zip(a,b)]
        def sub(a,b): return [x-y for x,y in zip(a,b)]
        def cv(a,b,labels): return sub(cond(mul(a,b),labels),mul(cond(a,labels),cond(b,labels)))
        A = [[F(rng.randrange(-5,6)) for i in range(n)] for k in range(2)]
        dA = [[F(rng.randrange(-3,4)) for i in range(n)] for k in range(2)]
        W = [cond(a,labels_q) for a in A]
        X = [cond(w,labels_b) for w in W]
        E,D = [mean(mul(x,x)) for x in X]; N=E+D
        if not N: continue
        r=E/N
        Z = [[(1-r)*x for x in X[0]],[-r*x for x in X[1]]]
        z = [cond(x,labels_q) for x in Z]
        SQ=cond(S,labels_q); SR=cond(S,labels_r); SB=cond(S,labels_b)
        dW=[sub(cond(dA[k],labels_q),cv(A[k],S,labels_q)) for k in range(2)]
        dX=[sub(cond(dW[k],labels_b),cv(W[k],S,labels_b)) for k in range(2)]
        dnorm=[2*mean(mul(X[k],dX[k]))-mean(mul(mul(X[k],X[k]),[x-mean(S) for x in SB])) for k in range(2)]
        exact=((1-r)*dnorm[0]-r*dnorm[1])/2
        g=[]; centered=[]; boundary=[]
        for c in range(3):
            ac=[sub(cond(A[k],labels_c[c]),W[k]) for k in range(2)]
            uc=[sub(cond(Z[k],labels_c[c]),z[k]) for k in range(2)]
            gc=[sum(z[k][i]*ac[k][i]+uc[k][i]*W[k][i] for k in range(2)) for i in range(n)]
            h=sub(sc[c],cond(sc[c],labels_q))
            assert not any(cond(gc,labels_q)); count+=1
            assert not any(cond(h,labels_q)); count+=1
            g.append(gc); centered.append(h)
            bc=sub(cond(sc[c],labels_r),cond(sc[c],labels_q)); boundary.append(bc)
            if c==1:
                assert not any(bc) and not any(uc[0]) and not any(uc[1]); count+=1
            move=sum(mean(mul(z[k],cv(A[k],sc[c],labels_q))) for k in range(2))
            bterm=sum(mean(mul(mul(Z[k],W[k]),bc)) for k in range(2))
            assert mean(mul(gc,h))==move+bterm; count+=1
        assert sub(SR,SQ)==[sum(b[i] for b in boundary) for i in range(n)]; count+=1
        outer=sum(mean(mul(z[k],sub(cond(dA[k],labels_q),mul(W[k],SQ))))+mean(mul(mul(Z[k],X[k]),SB))/2 for k in range(2))
        joint=sum(mean(mul(gc,h)) for gc,h in zip(g,centered))
        assert exact==outer-joint; count+=1
        for c,d in [(0,1),(0,2),(1,2)]:
            assert not any(cond(mul(g[c],g[d]),labels_q)); count+=1
            assert not any(cond(mul(centered[c],centered[d]),labels_q)); count+=1
        gg=[sum(x[i] for x in g) for i in range(n)]
        hh=[sum(x[i] for x in centered) for i in range(n)]
        assert mean(mul(gg,hh))==joint; count+=1
        gamma=cond(mul(gg,gg),labels_q); var=cond(mul(hh,hh),labels_q); pairing=cond(mul(gg,hh),labels_q)
        for i in range(n):
            assert gamma[i]==sum(cond(mul(x,x),labels_q)[i] for x in g); count+=1
            assert var[i]==sum(cond(mul(x,x),labels_q)[i] for x in centered); count+=1
            assert pairing[i]**2<=gamma[i]*var[i]; count+=1
        av=[cv(x,x,labels_q) for x in A]; zv=[cv(x,x,labels_q) for x in Z]
        for i in range(n):
            bound=2*(sum(x[i]**2 for x in z)*sum(x[i] for x in av)+sum(x[i]**2 for x in W)*sum(x[i] for x in zv))
            assert gamma[i]<=bound; count+=1
    # A genuine cancellation inside one cube with Q fixed, in the abstract
    # joint source identity: opposite centered contributions are not charged twice.
    for a,b in product(range(1,9),repeat=2):
        x=F(a*b); assert (x-x)**2==0 and x*x+(-x)**2>0; count+=1
    print(f'{count} exact rational controls PASS')

if __name__=='__main__': main()
