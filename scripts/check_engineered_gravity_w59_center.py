#!/usr/bin/env python3
"""Rational local regular-center self-map and contraction certificate."""
from check_engineered_gravity_w59_vacuum import I,Q,alpha,J,J2,expneg,contained,z

# All quantities below are bounds on the exact winding-series model.
q=I(0,'0.004'); f=Q(1,10); mu=Q(1,5)
b=1+(1/expneg(alpha*q)-1)/f; bp=alpha/expneg(alpha*q)/f
_,_,Jqq=J(b); contained(Jqq,5,35)
Jp=I(0,(Jqq*(b-1)).bounds()[1]); Jv=I(0,(Jqq*(b-1)**2/2).bounds()[1])
fac=mu**2*f*f/(alpha*alpha*J2)*expneg(2*alpha*q)
V=fac*Jv; Vp=fac*(Jp*bp-2*alpha*Jv)
Vpp=fac*(Jqq*bp**2-3*alpha*Jp*bp+4*alpha**2*Jv)
contained(V,0,'0.001'); contained(Vp,'-0.01','0.01'); contained(Vpp,-1,1)
# w in [.99,1], including n=3,4 using pi>3.14.
assert 9/(9+(z.bounds()[1]/Q('6.28'))**2)>Q('.99')
# m=exp(-q/sqrt(6))*sqrt(1-w+w/b^2), 1/sqrt(6)=alpha/2.
assert (expneg(alpha*q/2)/b).bounds()[0]>Q('.96')
j=(bp/b).bounds()[1]; slope=alpha.bounds()[1]/2+j
assert slope<9
# |(log m)''| <= j^2/2 + alpha*j+j^2, m<=1.
assert slope*slope+j*j/2+alpha.bounds()[1]*j+j*j<200
# In momentum ball, e<=1.05, |e_q|<=9, |e_qq|<=500.
assert 1+Q('.3')**2<Q('1.05')**2
assert (9**2+200+9**2)/Q('.96')<500
# N in [.999,1.001], cutoff ec<=1; f0=C[ec-N e]_+, C<=26.
contained(expneg(I('.00015','.0002')),'.999','1.001')
assert (1/Q('.999'))**2-Q('.96')**2<Q('.3')**2
assert 26*(1-Q('.999')*Q('.96'))<Q('1.1')
# Volume upper bound using pi<22/7. Moment Lipschitz constants follow by
# integrating the product Lipschitz bounds over the fixed ball p<=.3.
vol=Q(4,3)*Q(22,7)*Q('.3')**3
fq=26*Q('1.001')*9; fn=26*Q('1.001')*Q('1.05'); fm=Q('1.1')
e=Q('1.05'); em=Q('.96'); h=Q('.3')**2/(3*em); hq=h*9/em
assert vol*fm*e<Q('.14') and vol*fm*h<Q('.005') and vol*fm*9<Q('1.29')
assert vol*(fq*e+fm*9)<40 and vol*fn*e<4
assert vol*(fq*h+fm*hq)<5 and vol*fn*h<1
assert vol*(fq*9+fm*500)<400 and vol*fn*9<40

# Local parameter box q0 in [.0038,.0039], nu0 in [-.00019,-.00016],
# C in [24,26], w in [.99,1]. On r in [0,R] the function box is
# q in [.0037,.004], nu in [-.0002,-.00015], u=mgrav/r^3 in [0,.05],
# v=q'/r in [-1,1]. Integral equations are stated in accompanying note.
R=Q('.001'); Fmin=1-2*R*R*Q('.05'); assert Fmin>Q('.999999')
ratio=Q('1.001')/Q('.999')/Fmin; assert ratio<Q('1.003')
# Uniform bound for v kernel W(s)/A(r) and its Lipschitz constants.
assert 2*ratio<3 and 2*ratio/Fmin<3
# Uniform bounds for nu integrand M=u/F+(p-V)/(2F)+r^2 v^2/4.
assert (Q('.05')+Q('.006')/2)/Fmin+R*R/4<Q('.06')
assert 1/Fmin+2*R*R*(Q('.05')+Q('.006')/2)/Fmin**2<2
assert (5+Q('.01'))/(2*Fmin)<3 and 1/(2*Fmin)<1
# Self map of the closed continuous function box, nonnegative u by V,rho>=0.
assert R*R/2<Q('.0001') and R*R/2*Q('.06')<Q('.00001')
assert (Q('.14')+R*R/2+Q('.001'))/6<Q('.05')
assert ratio*Q('1.3')/3<1
# Weighted max norm with scales q,nu=1e-4, u,v=1.
a=Q('.0001'); r2=R*R
rows=[r2/(2*a),r2/(2*a)*(3*a+a+2+r2),
      (41*a+4*a+r2+r2*r2)/6,
      (ratio*(401*a+40*a)+Q('1.3')*(3*a+3*r2))/3]
assert max(rows)<Q('.02')
print('center potential V,Vprime,Vsecond',V,Vp,Vpp)
print('contraction row bounds',list(map(float,rows)))
print('PASS: exact rational local regular-center existence/uniqueness for parameter box; no BVP matching claim')
