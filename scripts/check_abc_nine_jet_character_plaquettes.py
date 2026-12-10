"""DASHI: classical S3 invariant/covariant algebra and cubical cochain audit.
Pasten, Bost, classical symmetric polynomials/confluent evaluation retained.
No ABC proof or identification of native plaquettes with arithmetic charts.
"""
from itertools import product, combinations
from math import comb
import sympy as s

def mul(a,b,m):
    return [sum(a[j]*b[k-j] for j in range(k+1)) for k in range(m)]
def power(a,n,m):
    z=[1]+[0]*(m-1)
    while n:
        if n&1:z=mul(z,a,m)
        a=mul(a,a,m);n//=2
    return z
def add(a,b):return [x+y for x,y in zip(a,b)]
def scale(a,k):return [k*x for x in a]
def blocks(a,b,m):
    u,v,g=map(int,s.gcdex(a,b));assert g==1
    X=[a,-v]+[0]*(m-2);Y=[b,u]+[0]*(m-2)
    H=add(add(mul(X,X,m),mul(X,Y,m)),mul(Y,Y,m))
    C=mul(mul(X,Y,m),add(X,Y),m)
    E=mul(mul(add(X,scale(Y,-1)),add(X,scale(Y,2)),m),add(scale(X,2),Y),m)
    Q=[add(scale(mul(Z,Z,m),3),scale(H,-2)) for Z in (X,Y)]
    h=a*a+a*b+b*b;c=a*b*(a+b);e=(a-b)*(a+2*b)*(2*a+b)
    # D=6m-1; invariant/sign bases, two standard covariants.
    A=[];B=[];S=[]
    for j in range(m):
        common=mul(power(H,3*m-2-3*j,m),power(C,2*j,m),m)
        A.append(mul(C,common,m));B.append(mul(E,common,m))
        f=mul(H,common,m);g=mul(C,power(H,3*m-3-3*j,m),m)
        g=mul(g,power(C,2*j,m),m)
        S.append(mul(X,f,m)+mul(Y,f,m))
        S.append(mul(Q[0],g,m)+mul(Q[1],g,m))
    q=m*(m-1)//2
    # Exact determinants of selected scalar and multiplicity evaluation blocks.
    assert abs(s.Matrix(A).det())==abs(c**(m+q)*e**q*h**(m*m))
    assert abs(s.Matrix(B).det())==abs(e**(m+q)*c**q*h**(m*m))
    assert abs(s.Matrix(S).det())==abs(c*e)**(m*m)*h**(2*m*m)
    return 3

def cube():
    cells={}
    for k in range(4):
        cells[k]=[(axes,p) for axes in combinations(range(3),k) for p in product(*(range(2 if i in axes else 3) for i in range(3)))]
    ds=[]
    for k in range(3):
        ids={x:i for i,x in enumerate(cells[k])};M=s.zeros(len(cells[k+1]),len(cells[k]))
        for i,(axes,p) in enumerate(cells[k+1]):
            for j,d in enumerate(axes):
                A=axes[:j]+axes[j+1:];q=list(p);q[d]+=1
                M[i,ids[A,tuple(q)]]=(-1)**j;M[i,ids[A,p]]=-(-1)**j
        ds.append(M)
    assert ds[1]*ds[0]==s.zeros(36,27) and ds[2]*ds[1]==s.zeros(8,54)
    assert [M.rank() for M in ds]==[26,28,8]
    B=s.zeros(36,6)
    for i,(a,b) in enumerate(product(range(6),repeat=2)):
        B[i,a]+=1;B[i,b]-=1
    assert B.rank()==5
    print('cube cells 27,54,36,8; coboundary ranks 26,28,8; ordered pair difference rank 5')
if __name__=='__main__':
    a,b,u,v=s.symbols('a b u v');H=a*a+a*b+b*b;C=a*b*(a+b);E=(a-b)*(a+2*b)*(2*a+b)
    d=lambda f:s.diff(f,a)*u+s.diff(f,b)*v
    assert s.expand(2*H*d(C)-3*C*d(H)-E*(a*v-b*u))==0
    assert s.expand(a*(3*b*b-2*H)-b*(3*a*a-2*H)+E)==0
    n=0
    for a,b in [(1,2),(1,8),(3,5),(5,27),(32,49)]:
        for m in [2,3,9]:n+=blocks(a,b,m)
    cube();print('SymPy',s.__version__,'exact block determinants',n,'including m=9 (9,9,18 multiplicity blocks)')
