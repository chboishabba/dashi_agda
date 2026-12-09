#!/usr/bin/env python3
"""Exact rational implications for a weak, massive scalar vacuum exterior.
Assumes the stated potential curvature enclosure; does not solve interior matching.
"""
from fractions import Fraction as Q
L=Q(50); mu=Q(1,5); k=Q(1,10)
eps=Q('0.00001'); vmax=mu*mu+eps
Y=Q('1e-7'); Z=Q('3e-8'); M=Q('1e-4'); T=Z+Y/L
Fmin=1-2*M/L; dF=2*M/L
assert Fmin>Q('.99999')
# m' = F (y'-y/r)^2/4 + r^2 V(y/r)/2.
# y''-mu^2 y = r V'(y/r)/F-mu^2 y - B (y'-y/r).
# B=(2m/r^2-r V)/F. Curvature bound on |q|<=Y/L.
Bnum=2*M/L**2+vmax*Y**2/(2*L)
B=Bnum/Fmin
H=((eps+mu*mu*dF)*Y)/Fmin+B*T
# Norm max of exp(k x)|y|/Y, exp(k x)|y'|/Z, |m|/M.
# Dirichlet Green inverse and derivative absolute weighted bounds.
G=1/(mu*mu-k*k); Gd=mu*G+1/(2*(mu+k))
yL=Q('7.5e-8'); mL=Q('9e-5')
mloss=(T*T+vmax*Y*Y)/(8*k)
assert yL+G*H<Y and mu*yL+Gd*H<Z and mL+mloss<M
# Lipschitz estimates in the weighted max norm.
DB=(2*M/L**2+vmax*Y**2/L)/Fmin+Bnum*dF/Fmin**2
DH=(eps+mu*mu*dF)*Y/Fmin+vmax*Y*dF/Fmin**2+B*T+DB*T
DM=((2+dF)*T*T/4+vmax*Y*Y/2)/(2*k)
rows=[G*DH/Y,Gd*DH/Z,DM/M]
assert max(rows)<Q('.001')
# Positive boundary value and V'(q)q>=0 give q>=0 by maximum principle.
# The extension for q<0 may be taken quadratic with the same curvature bounds.
assert Y/L==Q('2e-9') and T/L<Q('1e-9') and T<Q('1e-7')
# log W' = r q'^2/2, W(L) in [.9995,1.0005].
loggain=T*T/(4*k*L)
# exp(x)<=1/(1-x) for 0<=x<1.
assert Q('1.0005')/(1-loggain)<Q('1.001')
# If m(L)>=5e-5, lapse strictly increases: r^3 V/2 <= vmax L Y^2/4.
assert 2*k*L>1 and vmax*L*Y*Y/4<Q('5e-5')
# Dirichlet-to-Neumann defect at L from exact boundary derivative of Green kernel.
robin=H/(L*(mu+k))
assert robin<Q('1e-13')
print('self map y,yprime,m increments',float(G*H),float(Gd*H),float(mloss))
print('contraction rows',list(map(float,rows)))
print('qprime bound',float(T/L),'rqprime bound',float(T),'log W gain',float(loggain))
print('Robin defect bound',float(robin))
print('PASS: conditional exact half-line vacuum existence and matching bounds')
