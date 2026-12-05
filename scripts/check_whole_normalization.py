"""R1/R2/R3 finite reference: original monic producer -> same carrier -> Born cuts.
Public finite tables only. Not a native kernel or original task/resource run.
"""
from fractions import Fraction as Q
from math import factorial
from itertools import product
from check_shor_native_general_cyclotomic import build,divide,add,mul,scale,rational_op
from check_cut60_reference_acceptance import admit
from check_shor_native_all_order_family import construct
from check_bishop_fast_pi_binary_split import MACHIN, enclosure, split, atan_naive

class Refusal(Exception): pass

def leibniz_pi_ball(k):
    # Existing certified Leibniz lower sum and next-term error. Round the
    # center outward with an extra exact rational error to limit bit size.
    p=4*sum((Q((-1)**j,2*j+1) for j in range(2*k)),Q(0))
    scale_bits=max(24,k.bit_length()+8)
    c=Q(p*2**scale_bits//1,2**scale_bits)
    return c,Q(4,4*k+1)+abs(p-c)

def pi_terms(k):
    if type(k) is not int or k<1:raise Refusal("positive precision level")
    # Equal argument lengths, using the existing Machin error <=4/25^n.
    # With n=2*bit_length(k), this is <=1/k and matches the
    # even-prefix interval theorem in ShorCertifiedAngleEnclosureExact.
    return 2*k.bit_length()

def pi_split_size_bound(k):
    # For either donor argument q<=239, each term denominator is
    # <= (2*n+1)*239^2. Every segment has at most n ratios with
    # magnitude <=1. Its integer merge triple satisfies |P|<=Q,
    # |T|<=n*Q, and Q <= ((2*n+1)*239^2)^n.
    # Bound on stored integer bit lengths, not measured peak RSS.
    n=pi_terms(k)
    return n*((2*n+1)*239**2).bit_length()+n.bit_length()+1

def pi_ball(k,observe=None,rational_observe=None):
    # Reuse Paper 9's exact integer binary-splitting and alternating
    # interval producer, preserving the old level interface.
    n=pi_terms(k)
    lo,hi=enclosure(MACHIN,(n,n),observe)
    assert 0<=lo<=hi<=4
    assert hi-lo<=Q(4,25**n)
    bits=max(24,k.bit_length()+8)
    op=lambda tag,x,y:rational_op(tag,x,y,rational_observe)
    mid=op("div",op("add",lo,hi),2)
    c=op("div",op("mul",mid,2**bits)//1,2**bits)
    radius=max(op("sub",c,lo),op("sub",hi,c))
    assert radius<=Q(1,k)+Q(1,2**bits)
    return c,radius

class PiSplitAudit:
    """Actual donor node/operand receipts; schoolbook proxy, not runtime."""
    def __init__(self,k):
        self.n=pi_terms(k)
        self.bound=pi_split_size_bound(k)
        self.leaves=self.merges=self.max_node_bits=self.max_temp_bits=0
        self.schoolbook_mul_bit_products=self.add_bit_columns=0

    @staticmethod
    def bits(x):
        return max(1,abs(x).bit_length())

    def __call__(self,q,a,b,node,children):
        p,d,t=node
        length=b-a
        assert 0<=a<b<=self.n and q in (5,239)
        assert d>0 and abs(p)<=d and abs(t)<=length*d
        assert d<=((2*self.n+1)*q*q)**length
        size=max(map(self.bits,node))
        assert size<=self.bound
        self.max_node_bits=max(self.max_node_bits,size)
        if not children:
            assert length==1
            self.leaves+=1
            return
        self.merges+=1
        (pl,ql,tl),(pr,qr,tr)=children
        # Four literal multiplications and one addition. Charge operand
        # bit products (schoolbook proxy) and upper bounds on result bits;
        # Python bigint dispatch and Fraction/gcd are separate costs.
        pairs=((pl,pr),(ql,qr),(tl,qr),(pl,tr))
        sizes=[self.bits(x)+self.bits(y) for x,y in pairs]
        self.schoolbook_mul_bit_products+=sum(self.bits(x)*self.bits(y) for x,y in pairs)
        self.add_bit_columns+=max(sizes[2:])+1
        self.max_temp_bits=max(self.max_temp_bits,*sizes,max(sizes[2:])+1)

    def finish(self):
        assert self.leaves==2*self.n and self.merges==2*(self.n-1)
        return dict(vars(self))

def coefficient_l1(rows):
    return sum((abs(x) for row in rows for x in row),Q(0))

def precision_plan(rows,eps,max_level):
    # For k>=1 the symmetric cosine table uses |t|<=4, angle
    # radius <=1/k+1/(256*k), and m=32+2*bit_length(k).
    # Since 2*4^32/32!<1 and each extra tail term contracts
    # by <=1/2, its Taylor tail is <=1/k.
    # Thus every root-power real radius is <=3/k.
    # Match uniform_power_budget in the formal source: 4/2^b
    # with b=bit_length(k), which is at most 4/k. Use 8*S/eps
    # so both the stronger executable and conservative formal bounds pay.
    # This is deliberately a sufficient, not minimal, allocation.
    if eps<=0 or max_level<1:raise Refusal("precision allocation")
    S=coefficient_l1(rows)
    q=8*S/eps
    k=max(1,(q.numerator+q.denominator-1)//q.denominator)
    if k>max_level:raise Refusal("precision allocation exceeds level cap")
    b=k.bit_length()
    m=32+2*b
    assert 8*S<=eps*(1<<b)
    return k,m,S

def root_radius_bound(k,m):
    if k<1 or m<32+2*k.bit_length():raise Refusal("precision shape")
    angle=Q(4,25**pi_terms(k))+Q(1,2**max(24,k.bit_length()+8))
    tail=Q(2*4**m,factorial(m))
    bound=angle+tail
    assert bound<=Q(3,k)
    return bound

class Carrier:
    def __init__(self,n,table,observe=None):
        self.observe=observe
        if type(n) is not int or n<=0:raise Refusal('positive order')
        self.n=n;self.M=4*n;self.p=table[self.M];self.one=[Q(1)]
        if not self.p or self.p[0]!=1:raise Refusal('monic modulus')
        self.roots=[self.reduce([Q(1)]+[Q(0)]*j) for j in range(self.M)]
        H=[]
        for a in range(2*n):H=self.plus(H,self.root(a*a))
        self.alpha=self.times(scale(self.plus(self.one,scale(self.root(n),-1,self.observe)),Q(1,2*n),self.observe),H)
        if self.star(self.alpha)!=self.alpha or self.times(self.alpha,self.alpha)!=[Q(1,n)]:raise Refusal('normalization algebra')
        self.cache={};self.precision_receipts={};self.positive_level=None
    def reduce(self,a):
        d=divide(self.p,a,self.observe)
        if d is None:raise Refusal('monic reduction')
        q,r=d;return r
    def root(self,j):return self.roots[j%self.M]
    def plus(self,a,b):return add(a,b,self.observe)
    def times(self,a,b):return self.reduce(mul(a,b,self.observe))
    def fold(self,xs):
        a=[]
        for b in xs:a=self.plus(a,b)
        return a
    def star(self,a):return self.fold(scale(self.root(-j),x,self.observe) for j,x in enumerate(reversed(a)) if x)
    def real_ball(self,a,k,m=None):
        if type(k) is not int or k<=0:raise Refusal('positive precision level')
        if m is None:m=32+2*k.bit_length()
        if self.star(a)!=a:raise Refusal('nonreal mass')
        if (k,m) not in self.cache:
            audit=PiSplitAudit(k)
            pi,e=pi_ball(k,audit,self.observe);B=[]
            op=lambda tag,x,y:rational_op(tag,x,y,self.observe)
            self.precision_receipts[k,m]=audit.finish()
            assert 0<=pi<=4
            bound=root_radius_bound(k,m) if m>=32+2*k.bit_length() else None
            for j in range(self.M):
                # Symmetric representative keeps |angle| <= pi.
                j=j if 2*j<=self.M else j-self.M
                t=op("div",op("mul",op("mul",2,pi),j),self.M)
                radius=op("div",op("mul",op("mul",2,e),abs(j)),self.M)
                if op("div",abs(t),m+1)>Q(1,2):raise Refusal('Taylor tail guard')
                c=Q(0)
                for i in range(0,m,2):
                    term=op("div",op("mul",(-1)**(i//2),op("pow",t,i)),factorial(i))
                    c=op("add",c,term)
                r=op("add",radius,op("div",op("mul",2,op("pow",abs(t),m)),factorial(m)))
                if bound is not None:assert r<=bound
                B.append((c,r))
            self.cache[k,m]=B
        B=self.cache[k,m];c=e=Q(0)
        op=lambda tag,x,y:rational_op(tag,x,y,self.observe)
        for j,x in enumerate(reversed(a)):
            u,v=B[j%self.M]
            c=op("add",c,op("mul",x,u))
            e=op("add",e,op("mul",abs(x),v))
        return c,e
    def positive(self,levels):
        for k in levels:
            c,e=self.real_ball(self.alpha,k)
            if c-e>0:self.positive_level=k;return k
        raise Refusal('positive branch precision')
    def transform(self,t,sign):
        if self.positive_level is None:raise Refusal('uncertified positive normalization')
        assert len(t)==self.n and t and all(len(row)==len(t[0]) for row in t)
        return [[self.times(self.alpha,self.fold(self.times(self.root(4*sign*k*x),t[x][j]) for x in range(self.n))) for j in range(len(t[0]))] for k in range(self.n)]
    def gram(self,t):
        return [[self.fold(self.times(self.star(row[i]),row[j]) for row in t) for j in range(len(t[0]))] for i in range(len(t[0]))]
    def masses(self,t):return [self.fold(self.times(self.star(a),a) for a in row) for row in t]
    def cuts(self,masses,eps,levels):
        if not self.fold(masses):raise Refusal('zero root')
        for k in levels:
            b=admit([self.real_ball(a,k) for a in masses],eps)
            if b is not None:return k,b
        raise Refusal('precision budget')


def grid(cuts,D):
    lo,hi=cuts;out=[]
    for k in range(D):
        a,b=Q(k,D),Q(k+1,D)
        out.append(next((j for j in range(len(lo)-1) if hi[j]<=a and b<=lo[j+1]),None))
    return out


def precision_controls():
    # Independent finite sum checks on the actual imported integer
    # donor; no synthesized replacement for its merge output.
    for k in (1,2,8,32,128,512,2048,1<<32,1<<64):
        n=pi_terms(k)
        audit=PiSplitAudit(k)
        c,r=pi_ball(k,audit)
        receipt=audit.finish()
        assert receipt['max_node_bits']<=receipt['bound']
        for q in (5,239):
            p,d,t=split(q,0,n)
            assert d>0 and Q(t,d)==atan_naive(q,n)
            assert abs(p)<=d and abs(t)<=n*d
            assert max(abs(p).bit_length(),d.bit_length(),abs(t).bit_length())<=pi_split_size_bound(k)
        lo,hi=enclosure(MACHIN,(n,n))
        assert c-r<=lo<=hi<=c+r
        assert r<=Q(1,k)+Q(1,2**max(24,k.bit_length()+8))
        if k<=512:
            old,err=leibniz_pi_ball(k)
            assert old-err<=c+r and c-r<=old+err
        assert root_radius_bound(k,32+2*k.bit_length())<=Q(3,k)
    print("PASS finite donor merge, outward interval, and root radius controls",flush=True)

def main():
    precision_controls()
    from sympy import Poly,QQ,Symbol,cyclotomic_poly
    z=Symbol('z');table,family_counts=construct(32)
    assert table==build(32)
    print('same-family witness counts',family_counts,flush=True)
    levels=(8,32,128,512);checks=0;cells=accepted=refused=0
    for n in range(1,9):
        C=Carrier(n,table);assert C.p==[Q(c) for c in Poly(cyclotomic_poly(4*n,z),z,domain=QQ).all_coeffs()]
        try:C.transform([[C.one] for _ in range(n)],1)
        except Refusal:pass
        else:raise AssertionError('unpaid sign')
        k=C.positive(levels)
        assert C.reduce([Q(1)]+[Q(0)]*(4*n))==C.one
        assert all(C.root(j)!=C.one for j in range(1,4*n));checks+=4
        # The SAME coefficients are passed through a public row-local
        # permutation, Fourier map, Gram and original cumulative admission.
        for width in (1,2):
            t=[[C.root(x+j) if (x+j)%3 else [Q(2,3)] for j in range(width)] for x in range(n)]
            for x in range(n):t[x]=t[x][x%width:]+t[x][:x%width]
            u=C.transform(t,1);assert C.transform(u,-1)==t;assert C.gram(u)==C.gram(t);checks+=2
            masses=C.masses(u);total=C.fold(masses);assert total==C.fold(C.masses(t));checks+=1
            _,cuts=C.cuts(masses,Q(1,4),levels);g=grid(cuts,64);cells+=len(g);accepted+=sum(i is not None for i in g);refused+=sum(i is None for i in g)
            # Exact rational constant masses independently check every cell
            # when the same reduced mass table happens to be rational.
            if all(len(a)<=1 for a in masses):
                w=[a[0] if a else Q(0) for a in masses];s=sum(w);p=[Q(0)]
                for x in w:p.append(p[-1]+x/s)
                for j,i in enumerate(g):
                    if i is not None:assert p[i]<=Q(j,64)<Q(j+1,64)<=p[i+1];checks+=1
        try:C.cuts([[]]*n,Q(1,4),levels)
        except Refusal:pass
        else:raise AssertionError('zero root')
        try:C.cuts([[Q(1)]]*n,Q(-1),levels[:1])
        except Refusal:pass
        else:raise AssertionError('precision')
        print('order',n,'positive at',k,'PASS',flush=True)
    assert accepted+refused==cells
    print('PASS',checks,'exact identities/cell checks;',cells,'grid cells;',accepted,'accepted;',refused,'refused',flush=True)
if __name__=='__main__':main()
