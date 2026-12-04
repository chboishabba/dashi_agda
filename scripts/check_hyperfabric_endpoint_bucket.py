#!/usr/bin/env python3
"""Known public Paper 9 recurrence; independent exact endpoint referee."""
from math import gcd, isqrt
from fractions import Fraction
from sympy import symbols, expand
A,B,C=13591409,545140134,640320**3
checks=0; accepted=refused=0

def ck(x):
    global checks
    assert x
    checks+=1

def leaf(i):
    p=-24*(2*i-1)*(6*i-5)*(6*i-1) if i else 1
    q=C*i**3 if i else 1
    return p,q,(A+B*i)*p

def merge(l,r):
    p,q,t=l;P,Q,T=r
    return p*P,q*Q,t*Q+p*T

def split(a,b,compact):
    if a+1==b:return leaf(a)
    m=(a+b)//2;l=split(a,m,compact);r=split(m,b,compact)
    if compact:
        g=gcd(l[0],r[1]);l=(l[0]//g,l[1],l[2]);r=(r[0],r[1]//g,r[2])
    return merge(l,r)

def corners(s,n,bits,digits):
    p,q,t=s;P,Q,T=merge(s,leaf(n));lo,ld,hi,hd=t,q,T,Q
    if hi*ld<lo*hd:lo,ld,hi,hd=hi,hd,lo,ld
    scale=1<<bits;root=isqrt(10005*scale*scale);decimal=10**digits
    return (426880*root*decimal*hd,scale*hi),(426880*(root+1)*decimal*ld,scale*lo)

def admit(x,l,u):
    a,b=l;c,d=u
    return b>0 and d>0 and x*b<=a<(x+1)*b and a*d<=c*b and c<(x+1)*d

if __name__=="__main__":
    for n in range(1,41):
        raw=split(0,n,False); comp=split(0,n,True)
        ck(raw[1]%comp[1]==0);g=raw[1]//comp[1];ck(tuple(g*x for x in comp)==raw)
        for bits in [16,32,64,128,256]:
            for digits in [0,3,12,30,60,120,300]:
                l,u=corners(comp,n,bits,digits);L,U=corners(raw,n,bits,digits)
                x=l[0]//l[1];ck(x==L[0]//L[1]);ck(Fraction(*l)==Fraction(*L));ck(Fraction(*u)==Fraction(*U))
                result=admit(x,l,u);ck(result==admit(x,L,U));ck(result==(Fraction(*l)<=Fraction(*u) and u[0]//u[1]==x))
                accepted+=result;refused+=not result
                for k,j in [(1,7),(13,2),(2**53,3**41)]:
                    ls=tuple(k*v for v in l);us=tuple(j*v for v in u)
                    ck(admit(x,ls,us)==result)
                ck(not admit(x,l,((x+1)*u[1],u[1])))
                ck(not admit(x,(l[0],0),u))
                ck(not admit(x,l,(u[0],0)))
                ck(not admit(x+1,l,u))
                ck(not admit(x-1,l,u))
                ck(not admit(x,l,(l[0]-1,l[1])))
    k,j,a,b,c,d,x=symbols('k j a b c d x')
    for expr in [(k*a)*(j*d)-(j*c)*(k*b)-k*j*(a*d-c*b),k*a-x*k*b-k*(a-x*b),(x+1)*j*d-j*c-j*((x+1)*d-c)]:
        ck(expand(expr)==0)
    print({'assertions':checks,'windows':40*5*7,'admitted':accepted,'refused':refused,'symbolic_identities':3})
