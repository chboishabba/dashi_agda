"""W6 mixed anchor constraint solve and all-order time graph recurrence.
Fixed ADM mass and exterior clock anchor m,q at the wall; radius is
anchored at the inner collar. Conditional linearized coefficient bounds.
"""
import sympy as s


def zero(x):assert s.cancel(s.expand(x))==0,x


def main():
    z,d,M=s.symbols('z delta M',positive=True)
    # V_z=B V+C w; r from delta, mass and relative lapse from 0.
    # C_radius bounded, C_mass/q = z times bounded. Integrate via
    # Cauchy-Schwarz: ||T_B||_L2->L2 <= M*delta, including mixed anchors.
    zero(s.integrate(d,(z,0,d))-d*d)
    zero(s.integrate(s.log(d/z),(z,0,d))-d)
    zero(s.integrate(z*z/2,(z,0,d))-d**3/6)
    # Explicit Neumann contraction at M*delta <= 1/2.
    assert (1/(1-M*d)).subs(d,1/(2*M))==2
    # Thus ||V||_L2 <=2(sqrt(delta)|anchor|+
    # M*(sqrt(delta)+delta**(3/2)/sqrt(6))*||w||_z).
    # Time differentiation preserves the weighted source class: z fixed.
    t=s.symbols('t',real=True); C=s.Function('C')(t); w=s.Function('w')(t)
    for n in range(1,9):
        zero(s.diff(z*C*w,t,n)-z*sum(s.binomial(n,j)*s.diff(C,t,j)*s.diff(w,t,n-j) for j in range(n+1)))
    # For w_t=A G w+F, write G w=K*(w_t-F), K=A^-1.
    # For all j, G(w^(j))=sum_{i=0}^j binom(j,i)K^(i)
    # *(w^(j-i+1)-F^(j-i)). Thus order-n commutator needs only
    # time derivatives of w through n (not n+1) and F through n-1.
    A=s.Function('A')(t); K=s.Function('K')(t); W=s.Function('W')(t); F=s.Function('F')(t)
    for n in range(1,9):
        lhs=sum(s.binomial(n,i)*s.diff(A,t,i)*s.diff(K*(W.diff(t)-F),t,n-i) for i in range(1,n+1))
        rhs=sum(s.binomial(n,i)*s.diff(A,t,i)*sum(s.binomial(n-i,j)*s.diff(K,t,j)*(s.diff(W,t,n-i-j+1)-s.diff(F,t,n-i-j)) for j in range(n-i+1)) for i in range(1,n+1))
        zero(lhs-rhs)
        assert not lhs.has(s.diff(W,t,n+1),s.diff(F,t,n))
    # Same-source constraint coefficient: mass/relative lapse derivatives
    # in material variables carry the exact degenerating D,H factors.
    r,J,f=s.symbols('r J f',positive=True); Z=s.symbols('Z',real=True)
    D,H=s.symbols('D H',real=True)
    rho=D*(f/J**2+Z**2)+H
    mass=r*r*J*rho/2; lapse=r*J*D*(f/J**2+Z**2)/f
    for a in (J,Z):
        zero(s.diff(mass,a).subs({D:0,H:0}))
        zero(s.diff(lapse,a).subs(D,0))
    assert s.diff(J,J)==1
    print('PASS mixed wall mass/clock and inner radius Volterra contraction constants')
    print('PASS time graph commutator orders 1..8 without extra time derivative')
    print('PASS exact degenerating material forcing in relative constraints')
    print('OPEN uniform nonlinear tame bounds and actual interior anchor/flux estimate')


if __name__=='__main__':main()
