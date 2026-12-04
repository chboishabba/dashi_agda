from itertools import product
from sympy import Matrix, eye
A = Matrix([[0,-1],[1,-1]])
B = eye(2)-A
C = Matrix([[1,0],[1,1]])
R = Matrix([[1,0],[0,-1]])
assert A**2+A+eye(2) == Matrix.zeros(2)
assert B**2 == -3*A and B.det() == 3
assert C.det() == 1 and (R*C).det() == -1
assert all(x % 3 == 0 for x in C*A*C.inv()-Matrix([[1,-1],[0,1]]))
assert all(x % 3 == 0 for x in R*C*A*(R*C).inv()-Matrix([[1,1],[0,1]]))
def act(x,y): return (-y,x-y)
def chart(x,y): return (x,x+y)
def det(v,w): return v[0]*w[1]-v[1]*w[0]
pts=list(product(range(3), repeat=2))
for v in pts:
    a,b=chart(*v)
    assert tuple(x%3 for x in chart(*act(*v))) == ((a-b)%3,b%3)
    assert tuple(x%3 for x in (a,b-a)) == v
for v,w in product(pts,repeat=2):
    a,b=chart(*v); c,d=chart(*w)
    assert (det((a,b),(c,d))-det(v,w))%3 == 0
    assert (det((a,-b),(c,-d))+det(v,w))%3 == 0
count=0
for x,y in product(range(-40,41),repeat=2):
    d=(x+y)%3
    q,r=2*(x-d)-y,(x-d)+y
    assert q%3 == r%3 == 0
    q,r=q//3,r//3
    assert (d+q+r,-q+2*r)==(x,y)
    count+=1
for n in range(1,5):
    m=3**n
    fixed=sum(((-y-x)%m==0 and (x-2*y)%m==0) for x,y in product(range(m),repeat=2))
    assert fixed==3
    print(f'n={n}: points={m*m}, fixed={fixed}, three-cycles={(m*m-fixed)//3}')
print(f'PASS: 9 chart cases, 81 pairing pairs (both orientations), {count} digit roundtrips')
