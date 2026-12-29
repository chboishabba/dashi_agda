#!/usr/bin/env python3
"""Exact four-state positive transfer control for joint/one-sided vacuum pads."""
from fractions import Fraction as F
from itertools import product
N=0
def ck(v):
    global N
    assert v
    N+=1
states=list(product((-1,1),repeat=2))
chars=[lambda x:1,lambda x:x[0],lambda x:x[1],lambda x:x[0]*x[1]]
perm=(3,2,1,0)
for m in (1,2,4,8,16,32,64,128):
    a=F(3,5); d=a-F(1,100*m); c=F(1,4); lam=(F(1),a,d,c)
    K=[[sum(lam[i]*chars[i](x)*chars[i](y) for i in range(4))/4 for y in states] for x in states]
    for i,x in enumerate(states):
        ck(sum(K[i])==1)
        for j in range(4):ck(K[i][j]>0 and K[i][j]==K[j][i])
        for k in range(4):
            ck(sum(K[i][j]*chars[k](y) for j,y in enumerate(states))==lam[k]*chars[k](x))
            ck(chars[3](x)*chars[k](x)==chars[perm[k]](x))
    ck(a*d>c); ck(max(lam[1:])==a)
    for b in (2,4,6):
        def weight(i,u,v):
            j=perm[i];return lam[i]**(2*u+b)*lam[j]**(2*v+b)*(lam[i]**b-lam[j]**b)**2
        def accel(i,u,v):
            j=perm[i];return lam[i]**(2*u)*lam[j]**(2*v)*(lam[i]**b-lam[j]**b)**4
        vv=(1-c**b)**2/c**b; ee=(a**b-d**b)**2/(a*d)**b
        for n in (0,1,4,12,32):
            W=[weight(i,n,n) for i in range(4)]; Y=[accel(i,n,n) for i in range(4)]
            V=W[0]+W[3]; A=W[1]+W[2]; R=V/(V+A)
            ck(V==2*c**(2*n+b)*(1-c**b)**2)
            ck(A==2*(a*d)**(2*n+b)*(a**b-d**b)**2)
            ck(sum(Y)/sum(W)==R*vv+(1-R)*ee)
            ck(V/A==(c/(a*d))**(2*n+b)*(1-c**b)**2/(a**b-d**b)**2)
        for u in (0,1,8,24):
            v=2; W=[weight(i,u,v) for i in range(4)]; Y=[accel(i,u,v) for i in range(4)]
            ck(sum(W[1:])/W[0]<=a**(2*u)*sum(weight(i,0,v) for i in range(1,4))/weight(0,0,v))
            ck(sum(Y[1:])/W[0]<=a**(2*u)*sum(accel(i,0,v) for i in range(1,4))/weight(0,0,v))
    # Joint calendar u=v=m, b=2, eps=1/(100m).
    b=2; W=[weight(i,m,m) for i in range(4)]; Y=[accel(i,m,m) for i in range(4)]
    print('pad',m,'vacuum share',float((W[0]+W[3])/sum(W)), 'E/D',float(sum(Y)/sum(W)))
print(N,'exact rational assertions PASS')
