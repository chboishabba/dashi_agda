"""JMD/DASHI bounded global stationary history decision.
Composes the original Eisenstein polynomial field with the algebraic fan.
Positive/negative receipts are exact conditional on the analytic and Baker
lemmas in the roadmap. Exhaustion is unknown, never guessed equality.
"""
from itertools import combinations, product
import sympy as S
from check_loewner_algebraic_phase import (
    Unknown, simp, zero, sg, visit, boundary_roots, chart_factors)
from check_loewner_finite_history import field, lie

I=S.I; O=(-1+S.sqrt(3)*I)/2
RAYS=(S.S.One,1+O,O,-S.S.One,-1-O,-O)
OUT=(S.Matrix([1,0]),S.Matrix([0,1]),S.Matrix([-1,-1]))

def coords(z):
    z=simp(z);a,b=z.as_real_imag(deep=False)
    return simp(a+b/S.sqrt(3)),simp(2*b/S.sqrt(3))

def complex_of(v):return simp(v[0]+O*v[1])
def row_matrix(row):return S.Matrix([row])
def opposite(row):return tuple(-v for v in row)
def independent(a,b):return a[0]*b[1]-a[1]*b[0]!=0

def active(z):
    # Literal six scalar branches of DirectionalMultisignResidualExact.
    a,b=coords(z)
    if sg(a-b)>=0:
        if sg(a)<=0:row,label=(-1,0),2
        elif sg(b)<=0:row,label=(1,0),0
        else:row,label=(1,-1),0
    else:
        if sg(b)<=0:row,label=(0,-1),2
        elif sg(a)<=0:row,label=(0,1),1
        else:row,label=(-1,1),1
    return (row,label) if sg(row[0]*a+row[1]*b)>0 else None

def representatives(v):
    kind,rays,indices=v
    if kind=='origin':return []
    if kind=='ray':return [rays[indices[0]]]
    return [simp(rays[j]+rays[(j+1)%len(rays)]) for j in indices]

def rowset(v):return sorted(set(r for p in representatives(v) if (r:=active(p)) is not None))
def rank(rows):
    if not rows:return 0
    return 2 if any(independent(a,b) for (a,_),(b,_) in combinations(rows,2)) else 1

def matrix_at(z):
    item=active(z)
    if item is None:return S.zeros(2)
    row,label=item
    return OUT[label]*row_matrix(row)

class RowOracle:
    def __init__(self,drivers,x,y,depth):
        self.vs=S.symbols('x y u v');a,b,c,d=self.vs
        self.x=coords(x);self.y=coords(y);self.pt=dict(zip(self.vs,self.x+self.y))
        sites=[(coords(p),w) for p,w in drivers]
        self.F,self.D=field(sites,(a,b));G,E=field(sites,(c,d))
        self.joint=tuple(S.expand(f*E) for f in self.F)+tuple(S.expand(g*self.D) for g in G)
        coeffs=set(k for f in self.joint for k in S.Poly(f,*self.vs).coeffs() if not k.is_Rational)
        self.K=S.QQ.algebraic_field(*sorted(coeffs,key=str)) if coeffs else S.QQ
        self.depth=depth;self.graphs=[];self.memo={}

    def graph(self,T):
        # Verify a global graph certificate using the original rational field.
        # No equivariance is assumed solely from the initial pair.
        if any(not zero(v) for v in T*S.Matrix(self.x)-S.Matrix(self.y)):return False
        a,b=self.vs[-4:-2];tx=T*S.Matrix([a,b]);sub=dict(zip((a,b),tx))
        FD=S.Matrix([f.subs(sub,simultaneous=True) for f in self.F])
        DD=self.D.subs(sub,simultaneous=True)
        diff=FD*self.D-T*S.Matrix(self.F)*DD
        if not all(S.Poly(S.expand(f),*self.vs[:-4],a,b,domain=self.K).is_zero for f in diff):return False
        if T not in self.graphs:self.graphs.append(T)
        return True

    def identity(self,A,B):
        key=(A,B)
        if key in self.memo:return self.memo[key]
        if any(row_matrix(A)==row_matrix(B)*T for T in self.graphs):
            self.memo[key]=True;return True
        a,b,c,d=self.vs[-4:];p=A[0]*a+A[1]*b-B[0]*c-B[1]*d;L=[]
        for k in range(self.depth+1):
            p=S.Poly(p,*self.vs,domain=self.K).as_expr()
            if not zero(p.subs(self.pt)):self.memo[key]=False;return False
            if p==0 or (L and S.groebner(L,*self.vs,domain=self.K).reduce(p)[1]==0):
                self.memo[key]=True;return True
            L.append(p)
            if k<self.depth:p=lie(p,self.joint,self.vs)
        self.memo[key]=None;return None

def labels(rows,base):
    return {(1 if row==base else -1):label for row,label in rows}

def decide(drivers,factors,x,y,depth=3,max_n=128):
    """Return (equal/distinct/unknown, receipt kind). Driver factors must
    have passed chart_factors validation. Exact algebraic physical states.
    """
    try:
        # A current mismatch or a mismatch on initial open-chamber germs
        # is already a whole-history refusal; do not pay for the whole fan.
        ax,by=active(x),active(y)
        def current(z,item):
            if item is None:return S.zeros(2,1)
            row,label=item;return OUT[label]*(row_matrix(row)*S.Matrix(coords(z)))[0]
        if any(not zero(v) for v in current(x,ax)-current(y,by)):
            return 'distinct','current-readout'
        oracle=RowOracle(drivers,x,y,depth)
        # Useful candidate graph: reflection about each original positive ray.
        # Verify the actual vector field, not a symmetry assumption.
        for eta in (S.S.One,O,O**2):
            T=S.Matrix.hstack(*[S.Matrix(coords(simp(eta**2*S.conjugate(z)))) for z in (S.S.One,O)])
            if oracle.graph(T):break
        def interior(z):
            a,b=coords(z);return not any(zero(t) for t in (a,b,a-b))
        if ax is not None and by is not None and interior(x) and interior(y):
            if ax[1]!=by[1] or oracle.identity(ax[0],by[0]) is False:
                return 'distinct','initial-germ'
        vx=visit(drivers,factors,x,RAYS,max_n)
        vy=vx if zero(x-y) else visit(drivers,factors,y,RAYS,max_n)
        A,B=rowset(vx),rowset(vy);ra,rb=rank(A),rank(B)
        if ra!=rb:return 'distinct','row-rank'
        if ra==0:return 'equal','invisible'
        pending=False
        if ra==1:
            a=A[0][0];b=B[0][0]
            for q in (b,opposite(b)):
                if labels(A,a)!=labels(B,q):continue
                v=oracle.identity(a,q)
                if v is True:return 'equal','rank-one'
                pending|=v is None
            return ('unknown','Lie budget') if pending else ('distinct','rank-one')
        # Rank two: equality forces a fixed invertible T by the prior proof.
        ((a,la),(b,lb))=next(p for p in combinations(A,2) if independent(p[0][0],p[1][0]))
        MA=S.Matrix([a,b]);seen=set()
        for (c,lc),(d,ld) in product(B,B):
            if (la,lb)!=(lc,ld) or not independent(c,d):continue
            MB=S.Matrix([c,d]);T=MB.inv()*MA;key=tuple(T)
            if key in seen:continue
            seen.add(key)
            if any(not zero(v) for v in T*S.Matrix(oracle.x)-S.Matrix(oracle.y)):continue
            # Either a certified invariant graph or general synchronized Lie identities.
            if not oracle.graph(T):
                v,w=oracle.identity(a,c),oracle.identity(b,d)
                if v is False or w is False:continue
                if v is None or w is None:pending=True;continue
            inv=T.inv();refined=list(RAYS)+[complex_of(inv*S.Matrix(coords(r))) for r in RAYS]
            try:rv=visit(drivers,factors,x,refined,max_n)
            except Unknown:pending=True;continue
            assert rv[0]=='sectors'
            if all(matrix_at(z)==matrix_at(complex_of(T*S.Matrix(coords(z))))*T for z in representatives(rv)):
                return 'equal','rank-two'
        return ('unknown','rank-two budget') if pending else ('distinct','rank-two')
    except Unknown as e:return 'unknown',str(e)

def main():
    # Non-antipodal sources, not a disguised use of the rational-chart classifier.
    D=[(S.S.One,S.S.One),(I,S.S.One),(-I,S.S.One)]
    F=chart_factors(D,boundary_roots(D));x=S.Rational(1,4)+I/8
    r=decide(D,F,x,S.conjugate(x));print('reflection',r,flush=True);assert r==('equal','rank-one')
    r=decide(D,F,-S.Rational(1,4),-S.Rational(1,2));print('invisible',r,flush=True);assert r==('equal','invisible')
    # Same current scalar magnitude, distinct future under unequal drivers.
    D2=[(S.S.One,S.S.One),(I,S.Integer(2))];F2=chart_factors(D2,boundary_roots(D2))
    r=decide(D2,F2,x,S.conjugate(x));print('asymmetric',r,flush=True);assert r[0]=='distinct'
    # Exercise rank-two forcing and refined fan with a trajectory crossing two walls.
    D3=[(-S.S.One,S.S.One)];F3=chart_factors(D3,[S.S.One]);z=S.Rational(15,16)+I/8
    r=decide(D3,F3,z,z);print('rank two identity',r,flush=True);assert r==('equal','rank-two')
    r=decide(D3,F3,z,S.conjugate(z));print('rank two refusal',r,flush=True);assert r[0]=='distinct'
    # Explicit insufficient precision returns unknown, not a fabricated decision.
    r=decide(D,F,x,S.conjugate(x),max_n=1);print('budget',r,flush=True);assert r[0]=='unknown'
    print('PASS 6 bounded global row-rank decisions')
if __name__=='__main__':main()
