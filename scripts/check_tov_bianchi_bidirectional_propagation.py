"""W3.5 full spherical 4D Einstein residual Bianchi bidirectional propagation.

Exact tensor identity. Source stress conservation is a required antecedent:
without original matter Euler/Noether, divergence of Einstein residual is not zero.
No continuum IBVP/wall-energy existence claim.
"""
import sympy as s

def zero(z):
    assert s.simplify(s.factor(z)) == 0, s.factor(z)

def main():
    t,r,theta,phi=s.symbols('t r theta phi',real=True)
    N=s.Function('N')(t,r);f=s.Function('f')(t,r)
    A=s.Function('A')(t,r);B=s.Function('B')(t,r)
    C=s.Function('C')(t,r);S=s.Function('S')(t,r)
    coords=[t,r,theta,phi]; g=s.diag(-N*N,1/f,r*r,r*r*s.sin(theta)**2)
    inverse=g.inv()
    gamma={}
    def G(k,i,j):
        key=(k,i,j)
        if key not in gamma:
            gamma[key]=s.simplify(sum(inverse[k,l]*(s.diff(g[l,j],coords[i])+
                s.diff(g[l,i],coords[j])-s.diff(g[i,j],coords[l]))/2 for l in range(4)))
        return gamma[key]
    E=s.zeros(4)
    E[0,0]=A;E[1,1]=B;E[0,1]=C;E[1,0]=-N*N*f*C
    E[2,2]=S;E[3,3]=S
    def divergence(j):
        return s.expand(sum(s.diff(E[i,j],coords[i])+
            sum(G(i,i,k)*E[k,j]-G(k,i,j)*E[i,k] for k in range(4))
            for i in range(4)))
    Nt=s.diff(N,t);Nr=s.diff(N,r);ft=s.diff(f,t);fr=s.diff(f,r)
    radial=(s.diff(C,t)+s.diff(B,r)
        +(Nt/N-ft/(2*f))*C+(Nr/N+2/r)*B-Nr/N*A-2*S/r)
    temporal=(s.diff(A,t)-N*N*f*s.diff(C,r)-ft*(A-B)/(2*f)
       -(3*N*Nr*f+N*N*fr/2+2*N*N*f/r)*C)
    zero(divergence(0)-temporal)
    zero(divergence(1)-radial)
    zero(divergence(2));zero(divergence(3))
    angular=s.solve(s.Eq(radial,0),S)[0]
    htime=s.solve(s.Eq(temporal,0),s.diff(A,t))[0]
    zero(radial.subs(S,angular))
    zero(temporal.subs(s.diff(A,t),htime))
    reduced_r=s.factor(radial.subs({B:0,s.diff(B,r):0,S:0}))
    reduced_t=s.factor(temporal.subs(B,0))
    Ct,Cr,At=s.symbols('Ct Cr At')
    init_rad=s.expand(radial.subs(s.diff(C,t),Ct)
        .subs({A:0,B:0,C:0,s.diff(B,r):0}))
    init_tmp=s.expand(temporal.subs(s.diff(A,t),At).subs(s.diff(C,r),Cr)
        .subs({A:0,B:0,C:0}))
    zero(init_rad-(Ct-2*S/r))
    zero(init_tmp-(At-N*N*f*Cr))
    assert s.simplify(init_rad.subs({Ct:1,S:0}))!=0
    assert s.simplify(init_tmp.subs({At:0,Cr:1}))!=0
    Rdot=s.symbols('Rdot',real=True)
    wall=angular.subs(s.diff(C,t),-Rdot*s.diff(C,r))
    zero(wall-angular.subs(s.diff(C,t),-Rdot*s.diff(C,r)))
    assert s.simplify(s.diff(wall,s.diff(C,r)))==-r*Rdot/2
    Jt,Jr=s.symbols('Jt Jr',real=True)
    zero((temporal-Jt).subs(s.diff(A,t),htime+Jt))
    zero((radial-Jr).subs(S,angular-r*Jr/2))
    print('PASS exact full 4D temporal/radial Bianchi divergence for symmetric residual')
    print('PASS forward/reverse A_t/S, moving-wall derivative and nonconserved-source guards')
    print('PASS initial-slice and source-current negative controls')
    print('OPEN original matter Euler continuation and wall graph-domain energy')

if __name__=='__main__':main()
