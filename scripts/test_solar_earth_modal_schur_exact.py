import sympy as s
from random import Random
r=Random(369); ncheck=0
for n in (3,4,5,6):
 for k in range(12):
  J=s.Matrix(n,n,lambda i,j:r.randint(-3,3)); A=s.diag(*[r.randint(1,5) for i in range(n)])+J-J.T
  L=s.diag(1,2); M=A+s.diag(1,2,*([0]*(n-2)))
  C=s.Matrix(n,3,lambda i,j:r.randint(-3,3)); Q=C*C.T
  a,b,c,d=M[:2,:2],M[:2,2:],M[2:,:2],M[2:,2:]; S=a-b*d.inv()*c
  K=s.eye(2).row_join(-b*d.inv()); V=S.inv()*K; F=M.inv()[:2,:]
  assert V==F; ncheck+=1
  assert s.trace(L*V*Q*V.T)==s.trace(L*F*Q*F.T); ncheck+=1
  x=M.inv()*C[:,0]; z=x[:2,:]; E=s.eye(2).col_join(-d.inv()*c)
  assert (S+S.T)==E.T*(M+M.T)*E; ncheck+=1
  assert (x.T*C[:,0])[0]==(x.T*(A+A.T)/2*x)[0]+(z.T*L*z)[0]; ncheck+=1
print(ncheck)
