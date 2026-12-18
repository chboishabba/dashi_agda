import sympy as s

def exact():
    r,J,N,Z,D,H,f,v=s.symbols('r J N Z D H f v', nonzero=True)
    rho=D*(f/J**2+Z**2)+H
    p=D*(f/J**2-Z**2)-H
    rt=-N*Z*J
    ft=-16*s.pi*r*D*f*N*Z/J
    mt=-r*ft/2
    mr=4*s.pi*r*r*rho
    assert s.expand(mt+rt*mr+4*s.pi*r*r*p*rt)==0
    assert s.expand((mt+rt*mr).subs({D:0,H:0}))==0
    # Different strain extensions of the same reference Hamiltonian.
    k,x,b=s.symbols('k x b', real=True)
    h=s.Matrix([[k,1],[1,-k]])
    a=s.Matrix([[1,0],[0,0]])
    h1=h+x*b*a
    assert h1.subs(x,0)==h
    assert h1.diff(k).subs(x,0)==h.diff(k)
    assert h1.diff(k,2).subs(x,0)==h.diff(k,2)
    assert h1.diff(x)==b*a
    print('PASS material mass-flux identity, free-wall conservation, reference-band strain nonidentifiability')

if __name__=='__main__':exact()
