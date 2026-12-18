"""DASHI / Johl Brown: finite analytic geometry checks; no Lean receipt."""
import mpmath as m
import sympy as s
m.mp.dps = 60
counts = dict(cell=0, prefix=0, limit=0, arch=0, integral=0, contour=0)
mins = {}
def ck(k, l, r):
    d = r-l
    if d < -m.mpf('1e-54'):
        raise ArithmeticError((k,l,r))
    mins[k] = min(mins.get(k,m.inf),d)
    counts[k] += 1
for a in map(m.mpf,['.01','.05','.325','.575','1','1.5','3','20']):
    for b in map(m.mpf,['.01','.1','1','4','9','50','1000']):
        for sign in [-1,1]:
            z = m.mpc(a,sign*b)
            A = lambda x: m.atan((x+a)/b)/b
            for j in [0,1,5,25]:
                ck('cell',abs(1/(j+z)-(m.log(j+1+z)-m.log(j+z))),A(j+1)-A(j))
            for n in [1,2,8,32,128]:
                ck('prefix',abs(m.fsum(1/(j+z) for j in range(n))-m.log(n+z)+m.log(z)),A(n)-A(0))
            ck('limit',abs(m.digamma(z)-m.log(z)),m.pi/(2*b))
for w in map(m.mpf,['.5001','.65','1','1.5','10','100']):
    for t in map(m.mpf,['0','.01','1','9','11','100','100000']):
        for a in [0,1]:
            z = (m.mpc(m.mpf('.5')+w,t)+a)/2
            B = m.log((w+m.mpf('1.5'))**2+t*t)/2-m.log(2)
            ck('arch',m.re(m.digamma(z)),B+(2/(w+m.mpf('.5')) if t else 0))
            if t:
                ck('arch',m.re(m.digamma(z)),B+m.pi/abs(t))
for C in map(m.mpf,['.01','.5','1','2','30','1000']):
    for ratio in map(m.mpf,['1','1.01','2','10','100']):
        H = C*ratio
        v = H*m.log(H*H+C*C)/2-H+C*m.atan(H/C)
        ck('integral',v,H*m.log(H)-H+m.pi*C/2)
for T in map(m.mpf,['10','10.001','11','20','100','100000']):
    for k in range(21):
        t = T-1+m.mpf(k)/10
        ck('contour',-m.log(2*m.pi)+m.log(9+t*t)/2+2+m.pi/t,m.log(T+1)+m.mpf('.5'))
# Exact symbolic primitives and endpoint cancellation; no floating arithmetic.
t,C,K = s.symbols('t C K',positive=True)
R = K+s.log(t)-1
E = t**(-s.Rational(1,3))*(s.Rational(54,100)*R+s.Rational(21,10))
P = K*s.log(t)+s.log(t)**2/2-s.Rational(3,2)/t+4*s.log(2-1/t)
F = (K+s.log(t))/t+s.Rational(3,2)/t**2+2/(t*(t-s.Rational(1,2)))
G = t*s.log(C*C+t*t)/2-t+C*s.atan(t/C)
V = (s.log(t)**2/2+(K-1)*s.log(t))/s.pi-3*t**(-s.Rational(1,3))*(s.Rational(54,100)*(R+3)+s.Rational(21,10))
end = (s.log(t)**2/2+K*s.log(t)+K-1)/s.pi-t**(-s.Rational(1,3))*(2*(s.Rational(54,100)*R+s.Rational(21,10))+9*s.Rational(54,100))
identities = [s.diff(P,t)-F,s.diff(G,t)-s.log(C*C+t*t)/2,s.diff(V,t)-(R/s.pi+E)/t,R/s.pi+E+V-end]
for identity in identities:
    if s.simplify(identity) != 0:
        raise ArithmeticError(identity)
print('mpmath',m.__version__,'dps',m.mp.dps,'counts',counts,'total',sum(counts.values()))
for k,v in mins.items():
    print(k,m.nstr(v,12))
print('PASS exact symbolic identities',len(identities))
