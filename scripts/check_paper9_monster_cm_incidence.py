#!/usr/bin/env python3
"""Marked CM incidence; classical polynomial table is a source input, not proved here.
Source: Bilu et al., Rational Products of Singular Moduli, published Tables 1 and 2.
The alternate PDF extraction corrupted ten rows; use published-version coefficients.
No cross-characteristic isogeny or individual CM embedding is inferred.
"""
import json
from math import isqrt, lcm
from sympy import Matrix, ZZ, kronecker_symbol
from sympy.matrices.normalforms import smith_normal_form

ATLAS = {2:[0],3:[0],5:[0],7:[6],11:[0,1],13:[5],17:[0,8],19:[7,18],
         23:[0,3,19],29:[0,2,25],31:[2,4,23],41:[0,3,28,32],
         47:[0,9,10,36,44],59:[0,15,17,28,47,48],71:[0,17,24,40,41,48,66]}
J = {-3:0,-4:1728,-7:-3375,-8:8000,-11:-32768,-12:54000,-16:287496,
     -19:-884736,-27:-12288000,-28:16581375,-43:-884736000,-67:-147197952000,-163:-640320**3}
QUAD = {
 -15:(191025,-121287375), -20:(-1264000,-681472000), -24:(-4834944,14670139392),
 -32:(-52250000,12167000000), -35:(117964800,-134217728000), -36:(-153542016,-1790957481984),
 -40:(-425692800,9103145472000), -48:(-2835810000,6549518250000), -51:(5541101568,6262062317568),
 -52:(-6896880000,-567663552000000), -60:(-37018076625,153173312762625), -64:(-82226316240,-7367066619912),
 -72:(-377674768000,232381513792000000), -75:(654403829760,5209253090426880),
 -88:(-6294842640000,15798135578688000000), -91:(10359073013760,-3845689020776448),
 -99:(37616060956672,-56171326053810176), -100:(-44031499226496,-292143758886942437376),
 -112:(-274917323970000,1337635747140890625), -115:(427864611225600,130231327260672000),
 -123:(1354146840576000,148809594175488000000), -147:(34848505552896000,11356800389480448000000),
 -148:(-39660183801072000,-7898242515936467904000000), -187:(4545336381788160000,-3845689020776448000000),
 -232:(-604729957849891344000,14871070713157137145512000000000), -235:(823177419449425920000,11946621170462723407872000),
 -267:(19683091854079488000000,531429662672621376897024000000),
 -403:(2452811389229331391979520000,-108844203402491055833088000000),
 -427:(15611455512523783919812608000,155041756222618916546936832000000)}
POLY = {**{d:(1,-j) for d,j in J.items()}, **{d:(1,*cs) for d,cs in QUAD.items()}}


def split_field(d):
    # d = D_K f^2, D_K fundamental. Remove square factors from d.
    k = d
    for a in range(2,isqrt(-d)+1):
        while k%(a*a)==0: k//=a*a
    D = k if k%4==1 else 4*k
    f = isqrt(d//D)
    assert D*f*f==d
    return D,f


def factor_linear(cs,p):
    r=[v%p for v in cs]; roots={}
    for j in range(p):
        while len(r)>1:
            q=[r[0]]
            for v in r[1:]: q.append((v+j*q[-1])%p)
            if q[-1]: break
            r=q[:-1]; roots[j]=roots.get(j,0)+1
    rebuilt=r[:]
    for j,m in roots.items():
        for _ in range(m):
            q=[0]*(len(rebuilt)+1)
            for i,v in enumerate(rebuilt): q[i]=(q[i]+v)%p; q[i+1]=(q[i+1]-j*v)%p
            rebuilt=q
    assert rebuilt==[v%p for v in cs]
    return roots,r


def check_atlas():
    # Independent point-count check at every j, p>=5, using the trace criterion.
    for p,js in ATLAS.items():
        if p<5: continue
        found=[]
        for j in range(p):
            if j==0: a,b=0,1
            elif j==1728%p: a,b=1,0
            else:
                k=j*pow((1728-j)%p,-1,p)%p; a,b=3*k,2*k
            assert (4*a**3+27*b*b)%p
            trace=-sum(0 if (v:=(x**3+a*x+b)%p)==0 else 1 if pow(v,(p-1)//2,p)==1 else -1 for x in range(p))
            if trace%p==0: found.append(j)
        assert found==js


def main():
    check_atlas()
    coords=[(p,j) for p,js in ATLAS.items() for j in js]
    marks=sorted(POLY); assert len(coords)==len(marks)==42
    rows=[]; columns=[]; good_checks=0; excluded=0
    for d in marks:
        D,f=split_field(d); col=[]
        for p,js in ATLAS.items():
            roots,residual=factor_linear(POLY[d],p)
            ss={j:m for j,m in roots.items() if j in js}
            symbol=int(kronecker_symbol(D,p))
            if f%p:
                if symbol==1: assert not ss
                else: assert residual==[1] and sum(ss.values())==len(POLY[d])-1
                good_checks+=1
            else: excluded+=1
            col.extend(ss.get(j,0) for j in js)
            rows.append(dict(discriminant=d,field_discriminant=D,conductor=f,prime=p,
                             splitting=symbol,conductor_prime=f%p==0,polynomial=POLY[d],
                             rational_roots=roots,supersingular_roots=ss,residual=residual))
        columns.append(col)
    C=Matrix(columns).T
    assert C.shape==(42,len(marks))
    # The source polynomial is the mark: multiplicities retained, not roots individually lifted.
    coverage=[sum(C[i,k]!=0 for k in range(C.cols)) for i in range(C.rows)]
    missing=[coords[i] for i,n in enumerate(coverage) if not n]
    D=smith_normal_form(C,domain=ZZ); diag=[abs(int(x)) for x in D.diagonal()]
    assert len(diag)==42 and all(diag)
    inv=C.inv(method='DM'); den=lcm(*(int(v.q) for v in inv)); numer=den*inv
    assert all(v.q==1 for v in numer) and numer*C==C*numer==den*Matrix.eye(42)
    def decode(y):
        z=numer*y
        return None if any(v%den for v in z) else z/den
    for i in range(42):
        for sign in (-1,1):
            x=sign*Matrix.eye(42)[:,i]; assert decode(C*x)==x
    refused=[i for i in range(42) if decode(Matrix.eye(42)[:,i]) is None]
    assert refused
    # Build the true bipartite relation, never replace it by unmarked pairwise edges.
    vertices=[('j',i) for i in range(42)]+[('D',i) for i in range(len(marks))]
    adj={v:set() for v in vertices}
    for i in range(42):
        for k in range(len(marks)):
            if C[i,k]: adj['j',i].add(('D',k)); adj['D',k].add(('j',i))
    unseen=set(vertices); components=[]
    while unseen:
        work=[min(unseen)]; visited=set()
        while work:
            v=work.pop()
            if v in visited: continue
            visited.add(v); work.extend(adj[v]-visited)
        unseen-=visited; components.append(sorted(visited))
    # Reverse mark readout includes all matching marks, even at collisions.
    forward={d:tuple((coords[i],int(C[i,k])) for i in range(42) if C[i,k]) for k,d in enumerate(marks)}
    reverse={c:tuple((d,m) for d,edges in forward.items() for v,m in edges if v==c) for c in coords}
    assert all(dict(reverse[c])[d]==m for d,edges in forward.items() for c,m in edges)
    assert all(dict(forward[d])[c]==m for c,edges in reverse.items() for d,m in edges)
    cm163=dict(forward[-163]); assert len(cm163)==12 and not any(p in (41,47,71) for p,j in cm163)
    receipt=dict(scope='literal class-polynomial incidence; no CM embedding recognition',
        source='https://pure.mpg.de/pubman/item/item_3119300_2/component/file_3119302/Bilu_Rational%2Bproducts_oa_2016.pdf',coordinates=coords,marks=marks,rows=rows,
        matrix=C.tolist(),rank_Q=sum(d!=0 for d in diag),rank_F3=sum(d%3!=0 for d in diag),smith=diag,
        coverage=coverage,missing=missing,components=components,conductor_coprime_checks=good_checks,
        inverse_denominator=den,inverse_numerator=numer.tolist(),reverse_checks=84,refused_unit_targets=refused,
        conductor_prime_cases=excluded,support_edges=sum(coverage),weighted_edges=int(sum(C)),
        cm163=list(cm163.items()))
    print(json.dumps(receipt,default=int))
    print('PASS',good_checks,'coprime conductor cases;',excluded,'conductor-prime cases retained;',
          sum(1 for v in coverage if v),'covered coordinates;',sum(coverage),'marked support edges;',
          len(components),'components; Q/F3 ranks',receipt['rank_Q'],receipt['rank_F3'], 'Smith',diag)

if __name__=='__main__': main()
