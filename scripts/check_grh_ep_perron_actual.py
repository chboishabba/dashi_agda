"""DASHI / Johl Brown. Independent controls, not Lean kernel acceptance."""
import mpmath as m
import sympy as s
m.mp.dps=35
counts=dict(pair=0,small=0,large=0,half=0,ratio=0,reflection=0,series=0,integral=0)
minmargin={}
def ck(k,l,r):
    d=r-l
    if d < 0:
        raise ArithmeticError((k,l,r,d))
    counts[k]+=1
    minmargin[k]=min(minmargin.get(k,m.inf),d)
def P(a,c,T):
    return m.exp(a*c)/m.pi*m.quad(lambda t:(c*m.cos(a*t)+t*m.sin(a*t))/(c*c+t*t),[0,T])
for c in map(m.mpf,['.3','1.5','2.443']):
    for T in map(m.mpf,['.5','2','5']):
        for v in map(m.mpf,['-3','-1','-.01','0','.01','1','3']):
            a=v/T
            p=P(a,c,T)
            direct=m.quad(lambda t:m.exp(a*(c+1j*t))/(c+1j*t),[-T,0,T])/(2*m.pi)
            ck('pair',abs(direct-p),m.mpf('1e-26')*(1+abs(p)))
            delta=1 if a>0 else 0 if a<0 else m.mpf('.5')
            if a:
                e=abs(p-delta)
                ck('small' if abs(v)<=1 else 'large',e,m.exp(a*c)*min(1,1/abs(v)))
                ck('large',e,m.exp(a*c)/(m.pi*T*abs(a)))
            else:
                ck('half',abs(p-delta),c/T)
                ck('half',abs(p-delta+m.atan(c/T)/m.pi),m.mpf('1e-26'))
chars=[([0,1,-1],1),([0,1,-1,-1,1],0),([0,1,1j,-1j,-1],1)]
# Actual Hurwitz-zeta representation, independently of our reflected formula.
def Ld(z,chi):
    return m.dirichlet(z,chi,derivative=1)/m.dirichlet(z,chi)
print('scalar',counts,flush=True)
for chi,k in chars:
    q=len(chi); inv=[m.conj(v) for v in chi]
    for sig in map(m.mpf,['-1','-1.5','-2.5','-7.5']):
        for t in map(m.mpf,['0','.25','3','11']):
            z=m.mpc(sig,t); w=(z+k)/2
            if t==0 and w==int(w.real): continue
            rhs=-Ld(1-z,inv)-m.log(q/m.pi)-(m.digamma(1-w)+m.digamma((1-z+k)/2))/2+m.pi*m.cot(m.pi*w)/2
            ck('reflection',abs(Ld(z,chi)-rhs),m.mpf('1e-24'))
    for x in [2,5,13]:
        for n in [1,2,3,5,13,21]:
            z=m.mpc('2.5','.7'); f=chi[n%q]
            a=m.log(m.mpf(x)/n)
            ck('ratio',abs(f*m.exp(a*z)/z-f/n**z*x**z/z),m.mpf('1e-26'))
# Exact von Mangoldt support on the finite prefix; integral tail for log(n)n^-c.
N=128
coeff=[(int(n),m.log(int(s.factorint(n).popitem()[0]))) for n in range(2,N+1) if len(s.factorint(n))==1]
c=m.mpf('2.5'); x=m.mpf(5); T=m.mpf('.5')
tail=N**(1-c)*(m.log(N)/(c-1)+1/(c-1)**2)
print('reflection and ratio',counts,flush=True)
# Fixed 24-node Gaussian quadrature (non-directed), moderate interval.
nodes,weights=m.gauss_quadrature(24,'legendre')
for chi,k in chars:
    q=len(chi)
    terms=[(n,v*chi[n%q]) for n,v in coeff if chi[n%q]]
    for t in map(m.mpf,['-1','0','.3','2']):
        z=m.mpc(c,t)
        finite=m.fsum(v/n**z for n,v in terms)
        ck('series',abs(-Ld(z,chi)-finite),tail)
    # Integrate the actual logarithmic derivative; compare finite prefix of
    # scalar Perron integrals. Only numerical control, with a mathematical
    # truncation majorant (quadrature itself is not directed).
    direct=T*m.fsum(weights[j]*(-Ld(c+1j*T*nodes[j],chi))*x**(c+1j*T*nodes[j])/(c+1j*T*nodes[j]) for j in range(len(nodes)))/(2*m.pi)
    # Integrate the finite sum as a whole (fast finite-prefix check).
    finite=T*m.fsum(weights[j]*m.fsum(v*(x/n)**(c+1j*T*nodes[j])/(c+1j*T*nodes[j]) for n,v in terms) for j in range(len(nodes)))/(2*m.pi)
    ck('integral',abs(direct-finite),T*x**c*tail/(m.pi*c))
print('mpmath',m.__version__,'sympy',s.__version__,'dps',m.mp.dps)
print('PASS',counts,'total',sum(counts.values()))
for k,v in minmargin.items(): print(k,m.nstr(v,10))
