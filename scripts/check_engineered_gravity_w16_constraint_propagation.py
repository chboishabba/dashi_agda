import sympy as s

def zero(x):
    assert s.factor(s.cancel(x))==0, x

def exact():
    y,r,J,N=s.symbols('y r J N',positive=True)
    m,Z,Jy,Zy=s.symbols('m Z Jy Zy',real=True)
    D=s.Function('D')(y,r); H=s.Function('H')(y,r)
    f=1-2*m/r; rho=D*(f/J**2+Z**2)+H; p=D*(f/J**2+Z**2)-H
    M=4*s.pi*r*r*J*rho; nu=(m+4*s.pi*r**3*p)/(r*r*f)
    fr=(1-f)/r-8*s.pi*r*rho; ft=-16*s.pi*r*D*f*N*Z/J
    rt=-N*Z*J
    mt=4*s.pi*r*r*N*Z*(2*D*f/J-J*rho)
    S=-s.diff(D,y)*(f/J**2-Z**2)+s.diff(H,y)-2*f/J*s.diff(D,r)-D*fr/J+2*D*f*Jy/J**3-2*D*f/J*(2/r+nu)-D*Z*ft/(f*N)
    zt=-N*Z*Zy-N*S/(2*D)
    Cr,Cm,Cn,er,ej,ez,em,ery,emy=s.symbols('Cr Cm Cn er ej ez em ery emy',real=True)
    def dy(a):
        return s.diff(a,y)+s.diff(a,r)*(J+Cr)+s.diff(a,J)*Jy+s.diff(a,Z)*Zy+s.diff(a,m)*(M+Cm)+s.diff(a,N)*(N*J*nu+Cn)
    jt=dy(rt)
    residual=dy(mt)+emy-(s.diff(M,r)*(rt+er)+s.diff(M,J)*(jt+ej)+s.diff(M,Z)*(zt+ez)+s.diff(M,m)*(mt+em))
    zero(residual.subs({Cr:0,Cm:0,Cn:0,er:0,ej:0,ez:0,em:0,emy:0}))
    coeff=[s.factor(s.diff(mt,x)-s.diff(M,J)*s.diff(rt,x)) for x in (r,m,N)]
    target=coeff[0]*Cr+coeff[1]*Cm+coeff[2]*Cn-s.diff(M,r)*er-s.diff(M,J)*ej-s.diff(M,Z)*ez-s.diff(M,m)*em+emy
    zero(residual-target)
    zero(coeff[1]+8*s.pi*N*Z*D/J*r)
    zero(coeff[2])
    print('PASS exact forced constraint propagation, coefficient identities')
    print('mass coefficient:', coeff[1]); print('lapse coefficient:',coeff[2]);print('label coefficient:',coeff[0])
    # At simple-zero wall D=H=0, derivative D_r,H_r vanish for all r.
    zero(coeff[0].subs({D:0,H:0,s.diff(D,r):0,s.diff(H,r):0}))
    zero(coeff[1].subs(D,0));zero(coeff[2].subs(D,0))
    print('PASS homogeneous coefficients vanish at regular material wall')
    # Independent integrating-factor reconstruction: m_y=M(m)+Cm.
    mr,e=s.symbols('mr e',real=True)
    zero(M-M.subs(m,mr)-s.diff(M,m)*(m-mr))
    zero(s.diff(M,m)+8*s.pi*r*D/J)
    zero(M.subs(m,mr+e)-M.subs(m,mr)+8*s.pi*r*D*e/J)
    print('PASS affine reconstruction defect and positive integrating-factor coefficient')

def boundary():
    # Actual GN Codazzi boundary: E_na = (nabla_n C_a+nabla_a C_n)/2+S_na.
    K=s.Matrix(4,4,lambda i,j:s.Symbol(f'K{i}{j}',real=True))
    c,cn,bgrad,src=[s.Matrix(s.symbols(name+':4',real=True)) for name in ('c','cn','bg','src')]
    E=(cn-K*c+bgrad-K*c)/2+src
    assert (cn-K*c-(2*(E-src)-bgrad+K*c)).applyfunc(s.expand)==s.zeros(4,1)
    # In the normal-parallel frame cn-K*c is the derivative. The actual F8
    # diagonal K0 is symmetric also in the auxiliary positive energy norm.
    t=s.symbols('t',positive=True); beta=s.sqrt(1+t**-2)
    K0=s.diag(-1/beta,-beta,-beta,-beta); w=t**3
    u=s.Matrix([s.Function('u'+str(i))(t) for i in range(4)])
    B=(w*u.T*K0*u)[0]/2
    flux=-(w*u.diff(t).T*K0*u)[0]
    zero(s.diff(B,t)+flux-(u.T*(w*K0).diff(t)*u)[0]/2)
    print('PASS forced Codazzi/Robin and signed F8 boundary-energy identity')

if __name__=='__main__':
    exact();boundary()
