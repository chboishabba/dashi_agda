from fractions import Fraction as F
from itertools import combinations, product
import sympy as s

checks = 0
def ck(x):
    global checks
    assert x
    checks += 1

def amp(H, n):
    I = s.eye(H.rows)
    return n * H * (I + (n-1)*H).inv()

def short(H, G, B):
    return H.extract(G,G) - H.extract(G,B)*H.extract(B,B).inv()*H.extract(B,G)

def psd(H, W):
    M = W*H
    ck(M == M.T)
    for k in range(1,M.rows+1):
        for ix in combinations(range(M.rows),k):
            ck(M.extract(ix,ix).det() >= 0)

# Actual conditional-expectation matrices for three overlapping partitions,
# with nonuniform stationary probability. Comparator only, not a Wilson law.
for masses in [(1,2,3,4),(2,5,1,3),(3,3,2,1)]:
    W = s.diag(*masses)
    I = s.eye(4)
    def proj(parts):
        return s.Matrix(4,4,lambda i,j: next((s.Rational(masses[j],sum(masses[k] for k in p)) for p in parts if i in p and j in p),0))
    K1=proj(((0,1),(2,3)))
    K2=proj(((0,2),(1,3)))
    K3=proj(((0,3),(1,2)))
    K=(K1+2*K2+3*K3)/6
    # noncommuting positive addition to I-P, preserving positivity of P
    P=(K+I)/4+K1/2
    H=(I-K)/4 # I-P >= H
    psd(I-P-H,W)
    ck(P*s.ones(4,1)==s.ones(4,1))
    ck(K1*K2 != K2*K1)
    for r in (1,2):
        for B in combinations(range(4),r):
            G=tuple(i for i in range(4) if i not in B)
            WG=s.diag(*(masses[i] for i in G))
            Ht=short(H,G,B)
            for n in (1,2,3,5,11):
                # Exact trace/amplification commutation and source comparison.
                ck(short(amp(H,n),G,B)==amp(Ht,n))
                psd(short(I-P**n,G,B)-amp(Ht,n),WG)
                if n>1:
                    q=s.Rational(n-1,n+3) # H=(I-K)/4
                    S=s.eye(len(G))-4*Ht
                    R=(1-q)*(s.eye(len(G))-q*S).inv()
                    ck(amp(Ht,n)==s.Rational(n,n-1)*(s.eye(len(G))-R))
                    ck(R*s.ones(len(G),1)==s.ones(len(G),1))
                    ck(all(x>=0 for x in R))
# Scalar threshold, and exact denominator-cleared commutation identity.
for n in range(1,32):
    for j in range(33):
        x=F(j,32)
        ck(1-(1-x)**n>=n*x/(1+(n-1)*x))
for a,d,l,t in product(range(1,7),range(1,7),range(-3,4),range(5)):
    if a*d<=l*l: continue
    # Resolvent Schur determinant identity: det(I+tH) times the
    # compressed resolvent complement is the corresponding shorted term.
    # t=0 is allowed in the polynomial identity.
    delta=a*d-l*l
    ck((a+t*delta)*(d+t*delta)-l*l==delta*(1+t*(a+d)+t*t*delta))
print(f'PASS {checks} exact assertions')
