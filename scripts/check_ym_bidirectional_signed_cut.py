from fractions import Fraction as Q
from itertools import product
from collections import defaultdict
import hashlib
from pathlib import Path

checks = 0

def check(condition):
    global checks
    assert condition
    checks += 1

def moments(rows, funcs):
    z = sum(w for x,w in rows)
    return [sum(w*f(x) for x,w in rows)/z for f in funcs]

def mean(rows,f):
    return moments(rows,[f])[0]

def cov(rows,f,g):
    a,b,c = moments(rows,[f,g,lambda x:f(x)*g(x)])
    return c-a*b

def cum(rows,f,g,h):
    a,b,c = moments(rows,[f,g,h])
    return mean(rows,lambda x:(f(x)-a)*(g(x)-b)*(h(x)-c))

def group(rows,key):
    d=defaultdict(list)
    for x,w in rows: d[key(x)].append((x,w))
    return d

def mass(rows): return sum(w for x,w in rows)

# Positive nearest-neighbour periodic law, endpoints 0,4; two wall cuts 2,6.
# The local interaction is genuinely nonproduct; retain both return arcs.
for seed in range(1,13):
    rows=[]
    for x in product(range(2),repeat=8):
        w=Q(1)
        for i in range(8):
            w*=1+((seed+i+1)*(x[i]+1)+(i+2)*(x[(i+1)%8]+1)+x[i]*x[(i+1)%8])%7
        rows.append((x,w))
    S=lambda x:(x[0],x[4]); M=lambda x:(x[2],x[6]); Qmid=lambda x:(x[2],x[6],x[1],x[5])
    a=lambda x:(1+seed)*x[0]*x[1]-2*x[7]+x[1]*x[7]
    b=lambda x:2*x[4]*x[3]+(seed+2)*x[5]-x[3]*x[5]
    U=lambda x:x[0]-2*x[2]+x[4]
    V=lambda x:x[1]-x[3]
    endpoint=[]
    for s,srows in group(rows,S).items():
        sw=mass(srows); ua,va=moments(srows,[U,V]); c=cov(srows,a,b)
        middle=[]
        for m,mrows in group(srows,M).items():
            ma,mb,mu,mv=moments(mrows,[a,b,U,V])
            check(cov(mrows,a,b)==0)
            check(cum(mrows,U,a,b)==0)
            check(cum(mrows,V,a,b)==0)
            middle.append(((ma,mb,mu,mv,cov(mrows,U,a),cov(mrows,U,b),cov(mrows,V,a),cov(mrows,V,b)),mass(mrows)))
        A=lambda x:x[0]; B=lambda x:x[1]
        check(c==cov(middle,A,B))
        for F,i,j,k in [(U,2,4,5),(V,3,6,7)]:
            target=cum(srows,F,a,b)
            check(target==cum(middle,lambda x:x[i],A,B)+cov(middle,B,lambda x:x[j])+cov(middle,A,lambda x:x[k]))
            # Exact mixed derivative of N/Z for exp(-t a-r b), at zero.
            n,na,nb,nab,za,zb,zab=moments(srows,[F,lambda x:-F(x)*a(x),lambda x:-F(x)*b(x),lambda x:F(x)*a(x)*b(x),lambda x:-a(x),lambda x:-b(x),lambda x:a(x)*b(x)])
            check(target==nab-na*zb-nb*za-n*zab+2*n*za*zb)
        partial=[]
        for q,qrows in group(srows,Qmid).items():
            ma,mb=moments(qrows,[a,b]); partial.append(((ma,mb,cov(qrows,a,b)),mass(qrows)))
        check(c==mean(partial,lambda x:x[2])+cov(partial,A,B))
        endpoint.append(((ua,va,c,cum(srows,U,a,b),cum(srows,V,a,b)),sw))
    E,D=moments(endpoint,[lambda x:x[0]**2,lambda x:x[1]**2]); check(E>0 and D>0)
    R=E/D; w=lambda x:(x[0]**2-R*x[1]**2)/D
    check(mean(endpoint,w)==0)
    c_diff=mean(endpoint,lambda x:w(x)*x[2])
    check(c_diff==mean(endpoint,lambda x:x[0]**2*x[2]/D)-R*mean(endpoint,lambda x:x[1]**2*x[2]/D))
    check(c_diff==mean(endpoint,lambda x:w(x)*(x[2]-Q(1000000))))
    total=mass(endpoint); tilt=[]
    for x,z in endpoint:
        p=x[0]**2/E; q=x[1]**2/D
        if p+q: tilt.append((( (p-q)/(p+q),x[2]),z*(p+q)/2))
    check(mass(tilt)==total); check(mean(tilt,A)==0)
    check(c_diff==2*R*mean(tilt,lambda x:x[0]*x[1]))
    check(c_diff**2<=4*R**2*mean(tilt,lambda x:x[0]**2)*cov(tilt,B,B))

# Exact two-state BC5 transfer. Equal padding makes U diagonal and V
# off-diagonal, even as the actual physical-clock ratio collapses.
def mul(a,b): return [[sum(x*y for x,y in zip(r,c)) for c in zip(*b)] for r in a]
def powmat(a,n):
    r=[[Q(1),Q(0)],[Q(0),Q(1)]]
    while n:
        if n%2:r=mul(r,a)
        a=mul(a,a);n//=2
    return r
for n in (2,4,8,16,32,64):
    l=1-Q(1,n*n); k=[[(1+l)/2,(1-l)/2],[(1-l)/2,(1+l)/2]]; H=[[Q(1),Q(0)],[Q(0),Q(-1)]]
    b=2*n; L=2*b
    p=[mul(mul(powmat(k,i*b//2),H),powmat(k,L-i*b//2)) for i in range(5)]
    u=[[p[0][i][j]-2*p[2][i][j]+p[4][i][j] for j in range(2)] for i in range(2)]
    v=[[p[1][i][j]-p[3][i][j] for j in range(2)] for i in range(2)]
    check(u[0][1]==u[1][0]==v[0][0]==v[1][1]==0)
    E=sum(x*x for row in u for x in row); D=sum(x*x for row in v for x in row)
    check(E>0 and D>0); check(E/D==(1-l**b)**2/l**b)
    check(E/D<=Q(16,n*n))
    # Squared endpoint likelihoods have disjoint supports; their mixture
    # signed likelihood is exactly +/-1, so its squared norm is one.
    check(sum((u[i][j]**2/E+v[i][j]**2/D)/2 for i,j in product(range(2),repeat=2))==1)
    check(all(u[i][j]*v[i][j]==0 for i,j in product(range(2),repeat=2)))

print(f'{checks} exact rational assertions PASS')
b=Path(__file__).read_bytes(); print('git blob',hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest())
