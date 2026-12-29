"""Exact finite-law checks of signed separator shell resummation, TG177.
Wilson Z2 cube is an algebra control, not the compact-simple continuum theory.
"""
from fractions import Fraction as Q
from itertools import product
from collections import defaultdict
from random import Random

checks = 0

def ck(x):
    global checks
    assert x
    checks += 1

def mean(p, x):
    return sum((w*v for w,v in zip(p,x)), Q(0))

def cond(p, x, keys):
    mass, num = defaultdict(Q), defaultdict(Q)
    for w,v,k in zip(p,x,keys):
        mass[k] += w
        num[k] += w*v
    return [num[k]/mass[k] for k in keys]

def sub(x,y): return [a-b for a,b in zip(x,y)]
def mul(x,y): return [a*b for a,b in zip(x,y)]
def add(x,y): return [a+b for a,b in zip(x,y)]
def scale(c,x): return [c*a for a in x]

def run(w, f, g, a, keys):
    p = [Q(v)/sum(w) for v in w]
    n = len(w)
    F = [cond(p,f,k) for k in keys]
    G = [cond(p,g,k) for k in keys]
    A = [cond(p,a,k) for k in keys]
    fa,ga = mul(f,a),mul(g,a)
    dF = [sub(cond(p,fa,k),mul(x,z)) for k,x,z in zip(keys,F,A)]
    dG = [sub(cond(p,ga,k),mul(x,z)) for k,x,z in zip(keys,G,A)]
    cf,cg,ca = F[0],G[0],A[0]
    u,v,h = ([sub(x,y) for x,y in zip(z[1:],z[:-1])] for z in (F,G,A))
    L = len(u)
    C = [mean(p,mul(x,y)) for x,y in zip(u,v)]
    dC = [mean(p,add(add(mul(sub(A[k+1],ca),mul(u[k],v[k])),
                           mul(v[k],sub(dF[k+1],dF[k]))),
                       mul(u[k],sub(dG[k+1],dG[k])))) for k in range(L)]
    for k in range(L):
        for j in range(k):
            ck(mean(p,mul(u[k],v[j])) == 0)
            ck(mean(p,mul(u[j],v[k])) == 0)
        simple = mean(p,add(add(mul(sub(A[k+1],ca),mul(u[k],v[k])),
                                  mul(v[k],dF[k+1])),mul(u[k],dG[k+1])))
        ck(dC[k] == simple)
        # Resolve all nonlinear later-shell contacts plus final private marks.
        sf = mul(v[k],dF[-1]); sg = mul(u[k],dG[-1])
        for l in range(k+1,L):
            sf = add(sf,mul(v[k],mul(u[l],h[l])))
            sg = add(sg,mul(u[k],mul(v[l],h[l])))
        ck(mean(p,sf) == mean(p,mul(v[k],dF[k+1])))
        ck(mean(p,sg) == mean(p,mul(u[k],dG[k+1])))
    Fc,Gc = sub(F[-1],cf),sub(G[-1],cg)
    outer = mean(p,mul(Fc,Gc))
    dot = mean(p,add(add(mul(mul(Fc,Gc),sub(A[-1],ca)),mul(Gc,dF[-1])),mul(Fc,dG[-1])))
    ck(sum(C)==outer)
    ck(sum(dC)==dot)
    tri = mean(p,add(mul(Gc,dF[-1]),mul(Fc,dG[-1])))
    for k in range(L):
        tri += mean(p,add(mul(sub(A[k+1],ca),mul(u[k],v[k])),
                         mul(h[k],add(mul(sub(F[k],cf),v[k]),mul(sub(G[k],cg),u[k])))))
    ck(tri==dot)
    # Every contiguous omitted shell range is an endpoint covariance difference.
    for i in range(L+1):
        for j in range(i,L+1):
            x,y = sub(F[j],F[i]),sub(G[j],G[i])
            c = sum(C[i:j])
            ck(c==mean(p,mul(x,y)))
            plus = mean(p,mul(add(x,y),add(x,y)))/4
            minus = mean(p,mul(sub(x,y),sub(x,y)))/4
            ck(c==plus-minus)
            ck(c<=plus and -c<=minus)
    return C,dC

rng=Random(177)
states=list(product(range(2),repeat=5))
for trial in range(32):
    w=[rng.randrange(1,15)**2 for _ in states]
    f=[Q(rng.randrange(-9,10),3) for _ in states]
    g=[Q(rng.randrange(-8,9),5) for _ in states]
    a=[Q(rng.randrange(-7,8),2) for _ in states]
    order=list(range(5)); rng.shuffle(order)
    keys=[[tuple(x[t] for t in order[:k]) for x in states] for k in range(5)]
    c0,_=run(w,f,g,a,keys)
    w1=[v*(1+sum(x)) for v,x in zip(w,states)]
    c1,_=run(w1,f,g,a,keys)
    for k in range(len(c0)+1):
        p0=[Q(v)/sum(w) for v in w]; p1=[Q(v)/sum(w1) for v in w1]
        d0=sub(cond(p0,f,keys[-1]),cond(p0,f,keys[k])); e0=sub(cond(p0,g,keys[-1]),cond(p0,g,keys[k]))
        d1=sub(cond(p1,f,keys[-1]),cond(p1,f,keys[k])); e1=sub(cond(p1,g,keys[-1]),cond(p1,g,keys[k]))
        cap=(mean(p1,mul(add(d1,e1),add(d1,e1)))+mean(p0,mul(sub(d0,e0),sub(d0,e0))))/4
        ck(sum(c1[k:])-sum(c0[k:])<=cap)

# Actual open cube gauge quotient: six plaquette signs, product +1.
cube=[x for x in product((-1,1),repeat=6) if sum(t==-1 for t in x)%2==0]
# verify raw link multiplicity using axis-indexed oriented edges
verts=list(product(range(2),repeat=3))
edges=[(v,i) for v in verts for i in range(3) if v[i]==0]
faces=[]
for fixed in range(3):
    i,j=[k for k in range(3) if k!=fixed]
    for side in range(2):
        v=[0]*3; v[fixed]=side; v=tuple(v)
        vi=list(v); vi[i]=1; vj=list(v); vj[j]=1
        faces.append([edges.index((v,i)),edges.index((tuple(vi),j)),edges.index((tuple(vj),i)),edges.index((v,j))])
counts=defaultdict(int)
for links in product((-1,1),repeat=len(edges)):
    signs=tuple(__import__('math').prod(links[k] for k in face) for face in faces)
    counts[signs]+=1
ck(set(counts)==set(cube)); ck(set(counts.values())=={128})
for t in (1,2,5,11):
    a=[Q(sum(x[:2])) for x in cube]
    w=[Q(3)**sum(x[2:])*Q(t)**sum(x[:2]) for x in cube]
    f=[Q(x[0]+2*x[2]*x[3]) for x in cube]; g=[Q(x[1]-x[4]*x[5]) for x in cube]
    run(w,f,g,a,[[x[:k] for x in cube] for k in range(5)])

# Positive two-state transfer: mesh-first physical energy goes to zero.
# A fixed q cannot be inferred from local coupling, complete filtration or signed algebra.
q=Q(9,10)
for n in (10,20,40,80,160):
    a=Q(1,n); z=1-a*a; b=n; y=z**b; f=(1-y)**2/y
    ck(1-y <= a)
    if n>=40: ck((1-q)**2-q*f > 0)
    D=(1+y**8)*y**3; E=f*D
    ck((1-q)**2*D-q*E==((1-q)**2-q*f)*D)
print(f'PASS {checks} exact rational/integer assertions')
