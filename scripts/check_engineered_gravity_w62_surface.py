#!/usr/bin/env python3
"""Exact exterior contraction at the matter surface, conditional on surface mass."""
from check_engineered_gravity_w59_vacuum import I,Q,alpha,J,J2,expneg,contained
# Enclose curvature on the full scalar box by subdividing q.
f=Q(1,10); mu=Q(1,5); k=Q(1,10); L=Q(1)
Y=Q('.0014'); Z=Q('.0004'); M=Q('.0001'); T=Z+Y/L
lo=Q(1); hi=Q(0)
for i in range(32):
    q=I(Y*i/32,Y*(i+1)/32); b=1+(1/expneg(alpha*q)-1)/f; bp=alpha/expneg(alpha*q)/f
    j,jp,jpp=J(b)
    vpp=mu**2*f*f/(alpha**2*J2)*expneg(2*alpha*q)*(jpp*bp**2-3*alpha*jp*bp+4*alpha**2*j)
    l,h=vpp.bounds(); lo=min(lo,l); hi=max(hi,h)
assert lo>Q('.0357') and hi<Q('.0403')
# Curvature bounds also apply to auxiliary quadratic extension at negative q.
eps=Q('.0043'); vmax=Q('.0403'); Fmin=1-2*M/L; dF=2*M/L
Bnum=2*M/L**2+vmax*Y**2/(2*L); B=Bnum/Fmin
H=((eps+mu*mu*dF)*Y)/Fmin+B*T
G=1/(mu*mu-k*k); Gd=mu*G+1/(2*(mu+k))
yL=Q('.001'); mL=Q('.00009'); mloss=(T*T+vmax*Y*Y)/(8*k)
assert yL+G*H<Y and mu*yL+Gd*H<Z and mL+mloss<M
DB=(2*M/L**2+vmax*Y**2/L)/Fmin+Bnum*dF/Fmin**2
DH=(eps+mu*mu*dF)*Y/Fmin+vmax*Y*dF/Fmin**2+B*T+DB*T
DM=((2+dF)*T*T/4+vmax*Y**2/2)/(2*k)
rows=[G*DH/Y,Gd*DH/Z,DM/M]
assert max(rows)<Q('.2')
# Nonnegative solution and monotonic q follow by W60 maximum principle/flux.
# For r>=1, r exp(-2k(r-1)) <= 5 (by differentiation, maximum at r=5).
# Lapse derivative is positive since m>=5e-5 and r^3 V/2<=5 vmax Y^2/4.
assert 5*vmax*Y*Y/4<Q('.00005')
# With nu(1)=0, rest-energy threshold increases strictly outside r=1.
# W(1)=1/sqrt(F(1)), log W increment bounded by T^2/(4*k*L).
assert Q('1.0002')/(1-T*T/(4*k*L))<Q('1.001')
assert Q('1.0002')**2*Fmin>1
# Comparison supersolution y_s=.001 exp(-lambda*(r-1)). With B>=0
# and V'(q)/q>=.0357, its image under the scalar differential operator
# y''+B y'-(V'/q/F+B/r)y is nonpositive. Thus 0<=y<=y_s.
lam=Q('.188'); assert lam**2<Q('.0357')
R=Q(50); yr=yL*(expneg(I(lam*(R-1)/8))**8).bounds()[1]
assert yr/R<Q('2e-9')
# Flux integral bounds derivative; W<=1.001 and A>=sqrt(Fmin)>.999.
qr=Q('1.001')/Q('.999')*vmax*yr*(1/lam+1/(lam**2*R))/R
assert qr<Q('1e-9') and R*qr<Q('1e-7')
print('tail q(50) upper',float(yr/R),'qprime upper',float(qr),'rqprime upper',float(R*qr))
# Exact boundary derivative correction and sensitivity in m_s/1e-4.
robin=H/(L*(mu+k)); lip=DH/(L*(mu+k)*(1-max(rows)))
print('Vpp enclosure',float(lo),float(hi))
print('self map increments',float(G*H),float(Gd*H),float(mloss))
print('contraction rows',list(map(float,rows)))
print('surface Robin correction and mass-scaled Lipschitz bound',float(robin),float(lip))
print('PASS: exact exterior contraction from r=1, conditional on matched surface mass')
