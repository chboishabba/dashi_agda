"""Original finite Shor table: clean pulse -> uniform -> row swap -> QFT -> event.
Public small fixtures; not a cryptanalytic benchmark or hardware gate-cost claim.
Reuses actual rational-list carrier and enclosure admission. Positive normalization
is checked on that same carrier; no uniform odd-phase theorem is assumed here.
"""
from collections import Counter
from fractions import Fraction as Q
from math import gcd, ceil, floor
from time import perf_counter
import tracemalloc
from check_whole_normalization import Carrier, Refusal, grid, precision_plan, pi_terms, pi_split_size_bound
from check_shor_native_general_cyclotomic import build, scale, rational_op

class Meter:
    def __init__(self, cap):
        self.cap=cap; self.count=Counter(); self.by_stage={}; self.stage='carrier'; self.max_bits=0
    def pay(self, key, n=1):
        if sum(self.count.values())+n>self.cap: raise Refusal("budget:"+key)
        self.count[key]+=n
        self.by_stage.setdefault(self.stage,Counter())[key]+=n
    def inspect(self, a):
        self.max_bits=max([self.max_bits]+[max(abs(x.numerator).bit_length(), x.denominator.bit_length()) for x in a])
        return a

class RationalOperandAudit:
    """Per-operation integer-size envelope of ordinary rational arithmetic.

    Counts actual Python Fraction operands and results; models an
    independent unreduced cross-product plus classical gcd, NOT the
    implementation's optimized internal dispatch or measured bit cost.
    """
    def __init__(self,stage):
        self.stage=stage
        self.rows={}
    @staticmethod
    def bits(x):
        return max(1,abs(x).bit_length())
    def __call__(self,op,x,y,z):
        row=self.rows.setdefault(self.stage(),Counter())
        a,b,c,d=map(self.bits,(x.numerator,x.denominator,y.numerator,y.denominator))
        if op in ('add','sub'):
            p=max(a+d,c+b)+1
            q=b+d
            work=a*d+c*b+b*d+p
        elif op=='mul':
            p=a+c;q=b+d
            work=a*c+b*d
        elif op=='div':
            assert y!=0
            p=a+d;q=b+c
            work=a*d+b*c
        elif op=='pow':
            assert y.denominator==1 and y>=0
            k=y.numerator
            p=max(1,a*k);q=max(1,b*k)
            # Conservative separate binary-power multiplication proxy.
            work=(2*k.bit_length()+1)*max(p,q)**2
        else:raise AssertionError("unknown rational operand operation")
        B=max(p,q)
        actual=max(self.bits(z.numerator),self.bits(z.denominator))
        assert actual<=B
        row[op]+=1
        row['schoolbook_cross_product_proxy']+=work
        # Classical Euclid halves the larger operand within two
        # divisions; use a conservative (2B+2) division count.
        # B² is a digit-operation proxy, not a calibrated instruction count.
        row['classical_gcd_division_bit_proxy']+=(2*B+2)*B*B
        row['max_unreduced_bits']=max(row['max_unreduced_bits'],B)
        row['max_result_bits']=max(row['max_result_bits'],actual)
    def report(self):
        return {k:dict(v) for k,v in self.rows.items()}

def powmod_count(a,x,n,m):
    y=1%n; a%=n
    while x:
        if x&1: m.pay("modular_product"); y=y*a%n
        x>>=1
        if x: m.pay("modular_product"); a=a*a%n
    return y

def add(C,m,a,b):
    m.pay("coefficient_add"); return m.inspect(C.plus(a,b))

def mul(C,m,a,b):
    m.pay("coefficient_multiply"); return m.inspect(C.times(a,b))

def root(C,m,k):
    m.pay("root_lookup"); return C.root(k)

def direct(C,m,table,sign=1):
    n=C.n; w=len(table[0]); result=[]
    for k in range(n):
        row=[]
        for j in range(w):
            v=[]
            for x in range(n):
                v=add(C,m,v,mul(C,m,C.alpha,mul(C,m,root(C,m,4*sign*k*x),table[x][j])))
            row.append(v)
        result.append(row)
    return result

def compile_radix(n,sign,m):
    if n<2 or n&(n-1):raise Refusal("radix-two scope")
    trace=[]
    def rec(ids):
        r=len(ids)
        if r==1:return ids
        m.pay("row_address",r)
        E,O=rec(ids[::2]),rec(ids[1::2])
        for k,(i,j) in enumerate(zip(E,O)):
            m.pay("trace_instruction")
            trace.append(("butterfly",i,j,4*sign*(n//r)*k))
        return E+O
    order=rec(list(range(n)))
    # Convert logical output order to the original physical row order
    # using explicit transpositions, not an uncharged gather.
    at=list(range(n)); where=list(range(n))
    for k,src in enumerate(order):
        m.pay("output_address")
        j=where[src]
        if j!=k:
            m.pay("trace_instruction")
            trace.append(("swap",k,j,0))
            x,y=at[k],at[j]
            at[k],at[j]=y,x
            where[x],where[y]=j,k
    assert at==order
    assert sum(t[0]=="butterfly" for t in trace)==n*(n.bit_length()-1)//2
    return tuple(trace)

def replay_radix(C,m,table,trace,reverse=False):
    n=C.n
    a=scale(add(C,m,root(C,m,C.M//8),root(C,m,-C.M//8)),Q(1,2),C.observe)
    m.pay("rational_scale"); m.inspect(a)
    m.pay("butterfly_normalization_check")
    if C.star(a)!=a or C.times(a,a)!=[Q(1,2)]:raise Refusal("butterfly normalization")
    rows=[list(row) for row in table]
    for op,i,j,exponent in reversed(trace) if reverse else trace:
        if not 0<=i<n or not 0<=j<n or i==j:raise Refusal("invalid trace address")
        if op=="swap":
            m.pay("output_row_swap"); rows[i],rows[j]=rows[j],rows[i]
        elif op=="butterfly":
            m.pay("two_level_butterfly")
            phase=root(C,m,-exponent if reverse else exponent)
            left=[]; right=[]
            for v,u in zip(rows[i],rows[j]):
                if reverse:
                    # (H diag(1,w))^* = diag(1,w^-1) H.
                    m.pay("coefficient_negate"); neg=m.inspect(scale(u,-1,C.observe))
                    left.append(mul(C,m,a,add(C,m,v,u)))
                    right.append(mul(C,m,phase,mul(C,m,a,add(C,m,v,neg))))
                else:
                    q=mul(C,m,phase,u)
                    m.pay("coefficient_negate"); neg=m.inspect(scale(q,-1,C.observe))
                    left.append(mul(C,m,a,add(C,m,v,q)))
                    right.append(mul(C,m,a,add(C,m,v,neg)))
            rows[i],rows[j]=left,right
        else:raise Refusal("unknown trace instruction")
    return rows

def radix(C,m,table,sign=1):
    trace=compile_radix(C.n,sign,m)
    return replay_radix(C,m,table,trace)

def compile_wire_qft(n,sign=1):
    # Exact parameterized H / controlled-phase / wire-swap library.
    # LSB wire 0; positive Fourier convention. This is a register
    # circuit schedule, not a fixed finite-alphabet hardware cost.
    if n<2 or n&(n-1) or sign not in (-1,1):
        raise Refusal("wire QFT scope")
    e=n.bit_length()-1
    trace=[]
    for t in range(e-1,-1,-1):
        trace.append(("H",t,0,0))
        for c in range(t-1,-1,-1):
            trace.append(("CP",t,c,sign*4*n//(1<<(t-c+1))))
    for i in range(e//2):
        trace.append(("SWAP",i,e-1-i,0))
    counts=Counter(g[0] for g in trace)
    assert counts["H"]==e and counts["CP"]==e*(e-1)//2 and counts["SWAP"]==e//2
    return tuple(trace)

def sqir_wire_chart(n):
    # inQWIRE/SQIR examples/examples/QPE.v, blob
    # 5be98119696c6f159b1b0cc8627eb6053e39b9a7.
    # QFT: H 0, rotations from controls 1..n-1, recurse on
    # shifted wires. SQIR wire 0 is most significant.
    e=n.bit_length()-1
    ops=[]
    for i in range(e):
        t=e-1-i
        ops.append(("H",t,0,0))
        for j in range(i+1,e):
            ops.append(("CP",t,e-1-j,4*n//(1<<(j-i+1))))
    # Reverse-qubits swaps are unordered pairs.
    for i in range(e//2):
        ops.append(("SWAP",i,e-1-i,0))
    return tuple(ops)

def public_wire_phase_check(n,trace):
    # Check the path phase of the literal instruction list, on public
    # basis paths only. After H, that wire's bit is the pre-reversal
    # output bit; before H it remains the original input bit.
    e=n.bit_length()-1; M=4*n
    assert trace==sqir_wire_chart(n)
    for x in range(n):
        for y in range(n):
            bits=[(x>>i)&1 for i in range(e)]
            exp=0
            for op,t,c,p in trace:
                if op=="H":
                    v=(y>>(e-1-t))&1
                    exp+=M//2*bits[t]*v
                    bits[t]=v
                elif op=="CP":
                    exp+=p*bits[t]*bits[c]
                elif op=="SWAP":
                    bits[t],bits[c]=bits[c],bits[t]
                else:raise Refusal("unknown wire instruction")
            assert sum(v<<i for i,v in enumerate(bits))==y
            assert (exp-4*x*y)%M==0

def swap_wire_rows(rows,t,c,pay):
    # Same literal in-place operation as the wire SWAP branch.
    # Require a complete binary chart and distinct in-range addresses.
    n=len(rows)
    if n<2 or n&(n-1) or not 0<=t<n.bit_length()-1 or not 0<=c<n.bit_length()-1 or t==c:
        raise Refusal("wire swap address")
    mask=(1<<t)|(1<<c)
    for i in range(n):
        if not i&(1<<t) and i&(1<<c):
            j=i^mask
            pay("wire_simulated_row_swap")
            rows[i],rows[j]=rows[j],rows[i]

def word_reversal(i,e):
    # Independent coordinate pullback, not an in-place SWAP replay.
    return sum(((i>>t)&1)<<(e-1-t) for t in range(e))

def public_terminal_swap_check(n,trace,table=None):
    # Compare the actual mutating row operation with a pointwise
    # coordinate pullback. Distinct row labels detect all permutations;
    # the supplied native table separately checks the actual data path.
    if n not in (2,4,8) or trace!=compile_wire_qft(n):
        raise Refusal("public terminal control scope")
    e=n.bit_length()-1
    swaps=[(t,c) for op,t,c,p in trace if op=="SWAP"]
    for values in ([tuple([i]) for i in range(n)],table):
        if values is None:continue
        rows=list(values);m=Meter(1000)
        for t,c in swaps:
            before=list(rows)
            swap_wire_rows(rows,t,c,m.pay)
            # Explicit bit coordinate exchange, calculated separately
            # from the xor mask used by the mutating implementation.
            def pull(i):
                bits=[(i>>j)&1 for j in range(e)]
                bits[t],bits[c]=bits[c],bits[t]
                return sum(b<<j for j,b in enumerate(bits))
            assert rows==[before[pull(i)] for i in range(n)]
        assert rows==[values[word_reversal(i,e)] for i in range(n)]
        assert m.count["wire_simulated_row_swap"]==len(swaps)*n//4
        for t,c in reversed(swaps):
            swap_wire_rows(rows,t,c,m.pay)
        assert rows==list(values)
    return tuple(word_reversal(i,e) for i in range(n))

def replay_wire_qft(C,m,table,trace,reverse=False):
    # Explicit amplitude simulation of wire gates, separately charged
    # from logical wire instructions. Target fibres are spectators.
    rows=[list(row) for row in table]
    a=scale(add(C,m,root(C,m,C.M//8),root(C,m,-C.M//8)),Q(1,2),C.observe)
    if C.star(a)!=a or C.times(a,a)!=[Q(1,2)]:raise Refusal("wire H normalization")
    for op,t,c,exp in reversed(trace) if reverse else trace:
        m.pay("wire_"+op)
        if op=="H":
            for i in range(C.n):
                if i&(1<<t):continue
                j=i|(1<<t)
                left=[];right=[]
                for v,u in zip(rows[i],rows[j]):
                    left.append(mul(C,m,a,add(C,m,v,u)))
                    m.pay("coefficient_negate")
                    right.append(mul(C,m,a,add(C,m,v,m.inspect(scale(u,-1,C.observe)))))
                rows[i],rows[j]=left,right
        elif op=="CP":
            phase=root(C,m,-exp if reverse else exp)
            mask=(1<<t)|(1<<c)
            for i in range(C.n):
                if i&mask==mask:
                    rows[i]=[mul(C,m,phase,v) for v in rows[i]]
        elif op=="SWAP":
            swap_wire_rows(rows,t,c,m.pay)
        else:raise Refusal("wire instruction")
    return rows

def oracle(C,m,table,base,modulus):
    result=[]
    for x,row in enumerate(table):
        target=1+powmod_count(base,x,modulus,m)
        m.pay("oracle_row_swap"); t=list(row); t[0],t[target]=t[target],t[0]
        result.append(t)
    return result

def order_candidate(k,n,base,modulus,m):
    # Literal mirror of ShorContinuedFractionCandidateExact:
    # Euclidean coefficients, convergent denominators, first period.
    x,y=k,n; qm2,qm1=1,0
    while y:
        m.pay("euclidean_divmod")
        q,r=divmod(x,y); x,y=y,r
        m.pay("convergent_update")
        qm2,qm1=qm1,q*qm1+qm2
        if qm1>0 and powmod_count(base,qm1,modulus,m)==1:
            return qm1
    return None

def verify_order(base,modulus,candidate,m):
    # Mirror ExactOrderCertificate's period equation and exclusion of
    # every smaller positive period. This deliberately charges the
    # full minimality scan; it is NOT a polynomial-bit-cost claim.
    if candidate is None or candidate<=0:return False
    m.pay("period_verify")
    if powmod_count(base,candidate,modulus,m)!=1:return False
    for r in range(1,candidate):
        m.pay("earlier_period_check")
        if powmod_count(base,r,modulus,m)==1:return False
    return True

def recovery_event(n,base,modulus,m):
    # Analysis of the complete outcome law, not a cost-free
    # precomputed true order. No supplied period or factor.
    return tuple((c,verify_order(base,modulus,c,m))
        for k in range(n) for c in (order_candidate(k,n,base,modulus,m),))

def accepted_intervals(bounds,D,m):
    # The certified cell condition is ceil(D*upper_cut[i]) <= u
    # < floor(D*lower_cut[i+1]); discard empty intervals.
    lo,hi=bounds
    intervals=[]; end=0
    for i in range(len(lo)-1):
        m.pay("interval_count")
        a=max(0,ceil(D*hi[i])); b=min(D,floor(D*lo[i+1]))
        if a<b:
            if a<end:raise Refusal("overlapping certified intervals")
            intervals.append((a,b,i)); end=b
    return tuple(intervals)

def observe_ticket(intervals,D,u,m):
    if type(u) is not int or not 0<=u<D:raise Refusal("invalid entropy ticket")
    for a,b,k in intervals:
        m.pay("ticket_interval_test")
        if a<=u<b:return k
    return None

def unit_mass_bounds(balls,eps,observe=None):
    # The original table has already passed exact total=one.
    # Each cumulative error is at most the total absolute radius.
    # Clipping to [0,1] preserves soundness for nonnegative unit weights.
    if eps<0 or any(r<0 for _,r in balls):return None
    op=lambda tag,x,y:rational_op(tag,x,y,observe)
    total=Q(0)
    for _,r in balls:total=op("add",total,r)
    if op("mul",2,total)>eps:return None
    lo=[Q(0)];hi=[Q(0)];c=Q(0);r=Q(0)
    for center,radius in balls:
        c=op("add",c,center);r=op("add",r,radius)
        lo.append(max(Q(0),op("sub",c,r)));hi.append(min(Q(1),op("add",c,r)))
        if lo[-1]>hi[-1]:return None
    if not lo[-1]<=1<=hi[-1]:return None
    lo[-1]=hi[-1]=Q(1)
    return lo,hi

def charged_real_ball(C,m,a,k):
    # The cache key matches the actual Carrier.real_ball default.
    # Charge full table acquisition on a miss, including the pi
    # producer and all root cosine Taylor terms. A cache hit still
    # pays coefficient projection and reality check.
    order=32+2*k.bit_length()
    if (k,order) not in C.cache:
        n=pi_terms(k)
        m.pay("pi_series_terms",2*n)
        m.pay("pi_binary_split_merges",2*max(0,n-1))
        m.max_pi_split_bits_bound=max(getattr(m,"max_pi_split_bits_bound",0),pi_split_size_bound(k))
        m.pay("cosine_series_terms",C.M*(order//2))
        m.pay("root_enclosure_rows",C.M)
    m.pay("enclosure_coefficients",len(a))
    m.pay("enclosure_reality_check")
    miss=(k,order) not in C.cache
    result=C.real_ball(a,k,order)
    if miss:
        receipt=C.precision_receipts[k,order]
        m.pi_split_receipts=getattr(m,'pi_split_receipts',[])+[dict(level=k,**receipt)]
    return result

def event(C,m,table,predicate,bits=6,levels=(8,32,128,512)):
    # The actual marginal is computed from the same table used by
    # the primitive execution. Each cell is one finite entropy ticket.
    if not 0<=bits<=12: raise Refusal("entropy scope")
    weights=[]
    for row in table:
        w=[]
        for a in row:
            m.pay("coefficient_star"); b=m.inspect(C.star(a))
            w=add(C,m,w,mul(C,m,b,a))
        weights.append(w)
    total=[]
    for w in weights:total=add(C,m,total,w)
    if total!=C.one: raise Refusal("original norm-one")
    selected=[]
    for k,w in enumerate(weights):
        if predicate(k):selected=add(C,m,selected,w)
    # Exact rational masses need no transcendental enclosure.
    if all(len(w)<=1 for w in weights):
        cuts=[Q(0)]
        for w in weights:cuts.append(rational_op('add',cuts[-1],w[0] if w else Q(0),C.observe))
        if any(a>b for a,b in zip(cuts,cuts[1:])):raise Refusal("negative rational mass")
        bounds=(cuts,cuts); level=0
    else:
        # Charge each attempted full-table enclosure, not only success.
        # Reverse-solved sufficient endpoint; retain the existing
        # cheaper adaptive attempts even when the conservative bound
        # exceeds the caller's cap. No unbounded refinement.
        if not levels or any(k<1 for k in levels):raise Refusal("precision levels")
        try:
            planned,_,_=precision_plan(weights,Q(1,64),max(levels))
            attempts=sorted(set(levels+(planned,)))
        except Refusal:
            attempts=levels
        for level in attempts:
            m.pay("enclosure_row",len(weights))
            bounds=unit_mass_bounds([charged_real_ball(C,m,w,level) for w in weights],Q(1,64),C.observe)
            if bounds is not None:break
        else:raise Refusal("precision budget")
    D=1<<bits
    intervals=accepted_intervals(bounds,D,m)
    yes=sum(b-a for a,b,k in intervals if predicate(k))
    no=sum(b-a for a,b,k in intervals if not predicate(k))
    reject=D-yes-no
    assert yes+no+reject==D
    # Accepted event cells are disjoint and enclosed in the actual
    # ideal event. All uncertainty is charged to the refused cells.
    # Independently check the event bracket when its algebraic value
    # happens to be rational, even if individual masses are not.
    if len(selected)<=1:
        ideal=selected[0] if selected else Q(0)
        assert Q(yes,D)<=ideal<=Q(yes+reject,D)
    return weights,selected,(D,intervals),(yes,no,reject),level,bounds

def replay_ticket(ticket_law,tape,m):
    # Explicit finite entropy input, not an invented random outcome.
    # The per-attempt law is uniform only for uniform independent tickets.
    D,intervals=ticket_law
    if D==0 or D&(D-1):raise Refusal("ticket radix")
    bits=D.bit_length()-1
    for i,u in enumerate(tape):
        if type(u) is not int or not 0<=u<D:raise Refusal("invalid entropy ticket")
        m.pay("entropy_bits",bits)
        m.pay("ticket_attempt")
        k=observe_ticket(intervals,D,u,m)
        if k is not None:return ("ACCEPTED",k,i+1)
    return ("REFUSED",None,len(tape))

def execute(n,base,modulus,transform,table,cap=10**7,bits=6,tape=None):
    m=Meter(cap); stage="carrier"; start=perf_counter()
    rational_audit=RationalOperandAudit(lambda:m.stage)
    try:
        # Cold canonical family acquisition is measured by cold_execute.
        m.pay("carrier_order",4*n); C=Carrier(n,table,rational_audit)
        for level in (8,32,128,512):
            m.pay("positive_enclosure_attempt")
            c,e=charged_real_ball(C,m,C.alpha,level)
            if c-e>0:
                C.positive_level=level
                break
        else:raise Refusal("positive branch precision")
        m.stage=stage="prepare"; pulse=[[[] for _ in range(modulus+1)] for _ in range(n)]
        pulse[0][0]=C.one
        U=transform(C,m,pulse)
        assert U==[[C.alpha]+[[] for _ in range(modulus)] for _ in range(n)]
        m.stage=stage="oracle"; O=oracle(C,m,U,base,modulus)
        m.stage=stage="fourier"; F=transform(C,m,O)
        m.stage=stage="event-analysis"; recovery=recovery_event(n,base,modulus,m)
        m.stage=stage="measurement"; E=event(C,m,F,lambda k:recovery[k][1],bits)
        m.stage=stage="entropy"; sample=replay_ticket(E[2],tape if tape is not None else (0, (1<<bits)-1),m)
        # Actual sampled outcome is independently screened/verified;
        # the all-outcome event analysis is not used as an oracle.
        m.stage=stage="recovery"; recovered=None
        if sample[0]=="ACCEPTED":
            c=order_candidate(sample[1],n,base,modulus,m)
            if verify_order(base,modulus,c,m):recovered=c
            assert (c,recovered is not None)==recovery[sample[1]]
        # Scope: same table and complete finite-ticket law, not recovery
        # of private factors or an end-to-end hardware complexity claim.
        return ("COMPLETE", (U,O,F,E,sample,recovery,recovered), {"total":dict(m.count),"stages":{k:dict(v) for k,v in m.by_stage.items()},"pi_split_integer_bits_bound":getattr(m,"max_pi_split_bits_bound",0),"pi_split_operand_receipts":getattr(m,"pi_split_receipts",[]),"rational_operand_receipts":rational_audit.report()},m.max_bits,perf_counter()-start,None)
    except Refusal as e:
        return ("REFUSED",None,{"total":dict(m.count),"stages":{k:dict(v) for k,v in m.by_stage.items()},"rational_operand_receipts":rational_audit.report()},m.max_bits,perf_counter()-start,(stage,str(e)))

def cold_execute(n,base,modulus,transform):
    # Both routes acquire the same order-specific canonical family,
    # independently. Wall and Python allocation peaks include acquisition,
    # carrier normalization, preparation, oracle, Fourier and observation.
    # tracemalloc is instrumentation overhead, not hardware memory.
    tracemalloc.start()
    start=perf_counter()
    try:
        family_audit=RationalOperandAudit(lambda:'family')
        table=build(4*n,family_audit)
        acquisition=perf_counter()-start
        result=execute(n,base,modulus,transform,table)
        elapsed=perf_counter()-start
        _,peak=tracemalloc.get_traced_memory()
        return result,dict(acquisition_seconds=acquisition,
                           instrumented_total_seconds=elapsed,
                           peak_python_traced_bytes=peak,
                           family_rational_operand_receipts=family_audit.report())
    finally:
        tracemalloc.stop()

def main():
    for n,base,modulus in ((2,2,3),(4,2,5),(8,2,5),(8,2,7)):
        a,acost=cold_execute(n,base,modulus,direct)
        b,bcost=cold_execute(n,base,modulus,radix)
        assert a[0]==b[0]=="COMPLETE", (a[-1],b[-1])
        assert a[1]==b[1]
        # Independent exhaustive audit is outside cold execution.
        E=a[1][3]; D,intervals=E[2]
        audit=Meter(10**7)
        assert [observe_ticket(intervals,D,u,audit) for u in range(D)]==grid(E[5],D)
        print("independent grid audit",D,"cells",dict(audit.count),flush=True)
        for mode,r,cost in (("literal",a,acost),("radix2",b,bcost)):
            print(n,base,modulus,mode,"counts",r[2],"max_observed_coefficient_bits",r[3],
                  "execution_seconds",r[4],"cold_resources",cost,
                  "event accepted/non-event/refused",r[1][3][3],"entropy",r[1][4],"verified_order",r[1][6],flush=True)
        # Direct inverse and normalized butterfly inverse on the same
        # actual final table, not a separate synthetic fixture.
        table=build(4*n); C=Carrier(n,table); C.positive((8,32,128,512))
        assert radix(C,Meter(10**7),a[1][2],-1)==a[1][1]
        assert direct(C,Meter(10**7),a[1][2],-1)==a[1][1]
        trace=compile_radix(n,1,Meter(10**7))
        assert replay_radix(C,Meter(10**7),a[1][2],trace,reverse=True)==a[1][1]
        # Independent wire-QFT model on the same original public
        # prefix tables, with inverse and every basis vector control.
        wire=compile_wire_qft(n)
        public_wire_phase_check(n,wire)
        public_terminal_swap_check(n,wire,a[1][2])
        wm=Meter(10**7)
        assert replay_wire_qft(C,wm,a[1][1],wire)==a[1][2]
        assert replay_wire_qft(C,Meter(10**7),a[1][2],wire,reverse=True)==a[1][1]
        for x in range(n):
            basis=[[C.one if k==x else []] for k in range(n)]
            assert replay_wire_qft(C,Meter(10**7),basis,wire)==direct(C,Meter(10**7),basis)
        print("public wire QFT control",n,"gate counts",dict(Counter(g[0] for g in wire)),
              "simulated costs",dict(wm.count),flush=True)
    # Explicit known public controls; no trusted order supplied to
    # either execution. Zero outcome is not a successful period.
    m=Meter(10**7)
    assert order_candidate(0,8,2,5,m) is None
    assert order_candidate(2,8,2,5,m)==4
    assert verify_order(2,5,4,m) and not verify_order(2,5,8,m)
    # Fixed public replay fixture with a nonzero successful Fourier cell.
    # A deterministic fixture is not a draw from a random source.
    a=execute(8,2,5,direct,build(32),tape=(24,))
    b=execute(8,2,5,radix,build(32),tape=(24,))
    assert a[0]==b[0]=="COMPLETE" and a[1]==b[1]
    assert a[1][4]==("ACCEPTED",2,1) and a[1][6]==4
    # Exercise actual finite tape failure independently from precision.
    assert replay_ticket((2,((1,2,3),)),(0,0),Meter(100))==("REFUSED",None,2)
    assert replay_ticket((2,((1,2,3),)),(0,1),Meter(100))==("ACCEPTED",3,2)
    r=execute(4,2,5,radix,build(16),cap=0)
    assert r[0]=="REFUSED" and r[1] is None
    print("PASS original preparation/oracle/QFT/marginal/event law; inverse and budget refusal",flush=True)

if __name__=="__main__":main()
