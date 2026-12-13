"""Bounded local existential projection, with original Boolean patches.
Classical variable elimination; retain boundary and (for affine sources) syndrome.
No assertion that arbitrary inhabited CNF has a bounded separator.
"""
from itertools import product


def canon(F):
    return tuple(sorted({tuple(sorted(set(c))) for c in F if not any(-l in c for l in c)}))


def accepts(F,x):
    return all(any(x[abs(l)-1]==int(l>0) for l in c) for c in F)


def project(F,n,D,cap,width=4,rows=(),observe=None):
    """Return (receipt or None, charged work). D is forgotten, S retained.
    A table key is (boundary bits, exact F3 contribution of D). Each value
    is (representative patch, number of original interior assignments).
    Reserve all enumeration before it starts. Logical, not physical units.
    """
    if min(n,cap,width)<0:raise ValueError('bounds')
    F=tuple(tuple(c) for c in F);rows=tuple(tuple(r) for r in rows);D=tuple(sorted(set(D)))
    if not D or any(not 0<=i<n for i in D) or any(not 1<=abs(l)<=n for c in F for l in c) or any(len(r)!=n for r in rows):raise ValueError('source')
    if observe is not None and observe not in D:raise ValueError('observe')
    scan=1+sum(1+len(c) for c in F)+len(rows)*(n+1)+len(D)
    if scan>cap:return None,0
    I=set(D);H=tuple(c for c in F if any(abs(l)-1 in I for l in c));G=tuple(c for c in F if not any(abs(l)-1 in I for l in c))
    S=tuple(sorted({abs(l)-1 for c in H for l in c}-I))
    if len(D)>width or len(S)>width:return None,scan
    cost=scan+(1<<(len(D)+len(S)))*(scan+len(D)+len(S)+1)
    if cost>cap:return None,scan
    table={};hist={} if observe is not None else None
    oi=D.index(observe) if observe is not None else None
    for s in product((0,1),repeat=len(S)):
        for d in product((0,1),repeat=len(D)):
            x=dict(zip(S,s));x.update(zip(D,d))
            if not accepts(H,x):continue
            y=tuple(sum(r[i]*b for i,b in zip(D,d))%3 for r in rows)
            key=(s,y);p,k=table.get(key,(d,0));table[key]=(p,k+1)
            if hist is not None:
                h=hist.setdefault(key,[0,0]);h[d[oi]]+=1
    # Plain CNF projection is one common residual with exact blockers.
    # With affine rows, retain a syndrome relation rather than erase it.
    blockers=tuple(tuple(-i-1 if b else i+1 for i,b in zip(S,s)) for s in product((0,1),repeat=len(S)) if (s,()) not in table) if not rows else ()
    out=dict(D=D,S=S,G=canon(G+blockers),table=table,rows=rows)
    if hist is not None:out['hist']=hist
    return out,cost


def reopen(P,x,target=()):
    """Residual membership plus matching syndrome is necessary/sufficient."""
    D,S,G,R=P['D'],P['S'],P['G'],P['rows'];I=set(D)
    if len(R)!=len(target) or not accepts(G,x):return None
    s=tuple(x[i] for i in S);y=tuple((t-sum(a*b for i,(a,b) in enumerate(zip(r,x)) if i not in I))%3 for r,t in zip(R,target))
    entry=P['table'].get((s,y))
    if entry is None:return None
    d,k=entry;p=dict(zip(D,d))
    return tuple(p.get(i,b) for i,b in enumerate(x)),k


def descend(F,n,cap,width=4):
    """Compose exact plain-CNF projections; reverse order reopening."""
    F=tuple(tuple(c) for c in F);G=canon(F);left=cap;patches=[];gone=set()
    while G and () not in G:
        # Deterministic source-derived singleton or clause neighbourhood.
        scan=1+sum(1+len(c) for c in G)+n
        if scan>left:break
        left-=scan
        candidates={(i,) for c in G for i in (abs(l)-1 for l in c)}
        candidates.update(tuple(sorted({abs(l)-1 for l in c})) for c in G if 0<len(c)<=width)
        for D in sorted(candidates,key=lambda d:(len(d),d)):
            assert not gone.intersection(D)
            P,used=project(G,n,D,left,width);left-=used
            if P is None:continue
            patches.append(P);gone.update(D);G=P['G'];break
        else:break
    if () in G:return 'EMPTY',None,G,patches,cap-left
    if not G:
        x=lift(patches,(0,)*n);assert accepts(F,x)
        return 'WITNESS',x,G,patches,cap-left
    return 'UNKNOWN',None,G,patches,cap-left


def lift(patches,x):
    for P in reversed(patches):
        q=reopen(P,x);assert q is not None
        x=q[0]
    return x


def productive_polarity(F,n,i,rows,cap,width=4,constituents=None):
    """Reuse exact local projection. A single polarity must occur in every
    admitted boundary/syndrome key. Return its uniform conditional fraction,
    not a claim that any key is globally inhabited. Refusal is UNKNOWN."""
    from fractions import Fraction
    if not 0<=i<n or cap<0 or width<1:raise ValueError('bounds')
    F=tuple(tuple(c) for c in F);rows=tuple(tuple(r) for r in rows)
    scan=1+n+sum(1+len(c) for c in F)+len(rows)*(n+1)
    if scan>cap:return dict(status='UNKNOWN',used=0)
    used=scan;touch=[c for c in F if i+1 in c or -i-1 in c]
    candidates={(i,)}
    candidates.update(tuple(sorted({abs(l)-1 for l in c})) for c in touch if len(c)<=width)
    near=tuple(sorted({i}|{abs(l)-1 for c in touch for l in c}))
    if len(near)<=width:candidates.add(near)
    calls=0
    for D in sorted(candidates,key=lambda d:(len(d),d)):
        if i not in D or used>=cap:continue
        if constituents is not None:
            c,cost=constituents.probe(F,n,D,rows,i,cap-used,width);used+=cost
            if c is not None:return dict(c,used=used,calls=calls)
        P,cost=project(F,n,D,cap-used,width,rows,observe=i);used+=cost;calls+=1
        if P is None:continue
        bill=1+len(P['table'])*(2+len(D)+len(P['S'])+len(rows))
        if bill>cap-used:continue
        used+=bill
        if not P['table']:return dict(status='EMPTY',used=used,D=D,calls=calls)
        assert set(P['hist'])==set(P['table'])
        fraction=[Fraction(1),Fraction(1)]
        for key,(a,b) in P['hist'].items():
            k=P['table'][key][1];assert a+b==k and k>0
            fraction[0]=min(fraction[0],Fraction(a,k))
            fraction[1]=min(fraction[1],Fraction(b,k))
        d=max(range(2),key=lambda j:(fraction[j],-j))
        if fraction[d]:
            q=fraction[d]
            return dict(status='PRODUCTIVE',bit=d,ratio=(q.numerator,q.denominator),D=D,S=P['S'],keys=len(P['table']),used=used,calls=calls)
    return dict(status='UNKNOWN',used=used,calls=calls)

class ProductiveConstituents:
    """Bounded bank of canonical *operations*, not residuals or witness tables.

    Role zero is the observed bit; other interior roles are ordered by original
    label. An operation is an XOR mask on these roles. A program covers every
    bad local point by at least one admitted mask, preserving the entire local
    boundary and F3 contribution. Different charts can admit the same program.
    Each mask is injective, so a program of m masks certifies rho >= 1/(m+1).
    Every attachment is checked against the new ORIGINAL touched clauses and
    restricted affine rows. No negative cache and no universal width claim.
    """
    def __init__(self,capacity=64,patch_cap=20000,symbolic_cap=0):
        if min(capacity,patch_cap,symbolic_cap)<0:raise ValueError('constituent bounds')
        self.capacity=capacity;self.patch_cap=patch_cap;self.bank={};self.symbolic_cap=symbolic_cap
        self.stats=dict(probes=0,attachments=0,hits=0,discovered=0,rejected=0,refused=0,work=0)

    def probe(self,F,n,D,rows,observe,cap,width):
        cap=min(cap,self.patch_cap);used=0
        class Refusal(Exception):pass
        def pay(k=1):
            nonlocal used
            if k>cap-used:raise Refusal
            used+=k
        def finish(receipt=None):
            self.stats['work']+=used
            return receipt,used
        self.stats['probes']+=1
        try:
            scan=1+sum(1+len(c) for c in F)+len(rows)*(n+1)+len(D)
            pay(scan)
            if not D or observe not in D or any(not 0<=i<n for i in D) or any(not 1<=abs(l)<=n for c in F for l in c) or any(len(r)!=n for r in rows):raise ValueError('source')
            I=set(D);H=tuple(c for c in F if any(abs(l)-1 in I for l in c))
            S=tuple(sorted({abs(l)-1 for c in H for l in c}-I))
            roles=(observe,)+tuple(i for i in D if i!=observe)
            k=len(roles);p=k+len(S)
            if len(D)>width:return finish()
            if len(S)>width:
                if self.symbolic_cap and k<=8:
                    program=self.bank.get(k)
                    q,cost=guarded_repair(H,roles,rows,program,min(cap-used,self.symbolic_cap))
                    pay(cost)
                    self.stats['symbolic_work']=self.stats.get('symbolic_work',0)+cost
                    if q is not None:
                        bit,masks,split=q;pay(3+k+len(S)+len(masks))
                        origin='transport' if program is not None and all(m in program for m in masks) else 'discovery'
                        self.stats['attachments']+=1
                        self.stats['symbolic_'+origin]=self.stats.get('symbolic_'+origin,0)+1
                        if self.capacity:
                            if k not in self.bank and len(self.bank)==self.capacity:self.bank.pop(next(iter(self.bank)))
                            self.bank[k]=masks
                        return finish(dict(status='PRODUCTIVE',bit=bit,ratio=(1,1+len(masks)),D=tuple(D),S=S,
                            constituent=dict(roles=roles,masks=masks,origin=origin,method='guarded-clause',split=split)))
                return finish()
            # Bound materialisation before allocating any packed chart.
            if p>16:return finish()
            N=1<<p;W=(N+31)//32;pay(1+(p+1)*(W+1)**2)
            allbits=(1<<N)-1
            pos=[]
            for j in range(p):
                block=1<<j;pos.append((allbits//((1<<block)+1))<<block)
            index={v:j for j,v in enumerate(roles+S)}
            Hmask=allbits
            for c in H:
                pay((len(c)+1)*(W+1));cm=0
                for l in c:
                    q=pos[index[abs(l)-1]];cm|=q if l>0 else allbits^q
                Hmask &= cm
            if not Hmask:return finish() # existing exact producer owns EMPTY
            valid_cache={}
            def valid(mask):
                if mask in valid_cache:
                    pay();return valid_cache[mask]
                if mask<=0 or mask>=1<<k or not mask&1:raise AssertionError('role mask')
                changed=tuple(j for j in range(k) if mask>>j&1)
                z=Hmask
                for j in changed:
                    pay(4*(W+1));lo=allbits^pos[j];shift=1<<j
                    z=((z&lo)<<shift)|((z&pos[j])>>shift)
                if rows:
                    # Compute the admissible SAME-syndrome input points on
                    # interior roles alone. Exterior coordinates are unchanged.
                    d=1<<k;safe=0
                    pay(d*(1+len(rows)*(len(changed)+1))+W+1)
                    for a in range(d):
                        if all(sum(r[roles[j]]*(1-2*((a>>j)&1)) for j in changed)%3==0 for r in rows):safe|=1<<a
                    # Replicate the same interior mask across all boundary bits.
                    pay((W+1)**2);z &= safe*(allbits//((1<<d)-1))
                pay(W+1);valid_cache[mask]=z
                return z
            def accept(b,program,origin):
                # A mask program needs no exact histogram. On an inhabited
                # parent the selected child has positive conditional fraction.
                pay(1+len(program)+len(roles)+len(S));self.stats['attachments']+=1
                return dict(status='PRODUCTIVE',bit=b,ratio=(1,1+len(program)),D=tuple(D),S=S,
                            constituent=dict(roles=roles,masks=tuple(program),origin=origin))
            bad_by_bit=[]
            for b in (0,1):
                pay(W+1);bad=Hmask & (pos[0] if b==0 else allbits^pos[0])
                if not bad:return finish(accept(b,(),'trivial'))
                bad_by_bit.append((b,bad))
                pay()
                program=self.bank.get(k)
                if program is not None:
                    pay(1+len(program))
                    rest=bad
                    for mask in program:
                        pay(W+1);rest &= ~valid(mask)
                        if not rest:break
                    if not rest:
                        receipt=accept(b,program,'transport');self.stats['hits']+=1
                        return finish(receipt)
                    self.stats['rejected']+=1
            for b,bad in bad_by_bit:
                # Discover only demanded operations, greedily cover remaining
                # bad points. Do not enumerate boundary-key histograms.
                rest=bad;program=[]
                pay(1<<(k-1))
                for mask in sorted(range(1,1<<k,2),key=lambda v:(v.bit_count(),v)):
                    pay(W+1);q=rest&valid(mask)
                    if not q:continue
                    rest ^= q;program.append(mask)
                    if not rest:break
                if not rest:
                    receipt=accept(b,program,'discovery')
                    pay(1+len(program))
                    if self.capacity:
                        if k not in self.bank and len(self.bank)==self.capacity:
                            self.bank.pop(next(iter(self.bank)))
                        self.bank[k]=tuple(program)
                    self.stats['discovered']+=1
                    return finish(receipt)
            return finish()
        except Refusal:
            self.stats['refused']+=1
            return finish()

def guarded_repair(H, roles, rows, program, cap):
    """Check canonical XOR repairs by guarded clause implications, without
    building a boundary truth table. RUP is sufficient, not complete.
    A complementary one-bit guard can dispatch distinct repairs. Every
    attachment is checked anew; only the mask program is retained.
    """
    used=0
    class Refused(Exception):pass
    def pay(k=1):
        nonlocal used
        if k>cap-used:raise Refused
        used+=k
    try:
        pay(1+len(roles)+sum(1+len(c) for c in H))
        k=len(roles);obs=roles[0]+1
        def reduced(c,guard):
            pay(1+len(c));s=frozenset(c)
            if s & guard or any(-l in s for l in s):return None
            return s-{-l for l in guard}
        def conflict(clauses,assumptions):
            a=set()
            for l in assumptions:
                pay()
                if -l in a:return True
                a.add(l)
            while True:
                changed=False
                for c in clauses:
                    pay(1+len(c))
                    if c & a:continue
                    rem=[l for l in c if -l not in a]
                    if not rem:return True
                    if len(rem)==1:
                        a.add(rem[0]);changed=True
                if not changed:return False
        ordered=[]
        for m in program or ():
            pay()
            if m not in ordered:ordered.append(m)
        for m in sorted(range(1,1<<k,2),key=lambda m:(m.bit_count(),m)):
            pay()
            if m not in ordered:ordered.append(m)
        def choose(bit,extra=0):
            guard={obs if bit==0 else -obs}
            if extra:guard.add(extra)
            clauses=tuple(dict.fromkeys(q for c in H if (q:=reduced(c,guard)) is not None))
            indexed=set(clauses);failures=[]
            for mask in ordered:
                pay()
                if not (0<mask<1<<k and mask&1):raise ValueError('repair mask')
                flips={roles[j]+1 for j in range(k) if mask>>j&1}
                ok=True
                for c in H:
                    pay(1+len(c))
                    if not any(abs(l) in flips for l in c):continue
                    q=reduced(tuple(-l if abs(l) in flips else l for l in c),guard)
                    if q is None or q in indexed:continue
                    if not conflict(clauses,tuple(-l for l in q)):
                        failures.extend(abs(l) for l in sorted(q,key=lambda l:(abs(l),l)))
                        ok=False;break
                if not ok:continue
                fixed={abs(l):int(l>0) for l in guard}
                coords=tuple(sorted(flips-set(fixed)))
                pay(1+len(rows)*len(flips))
                if any(r[v-1]%3 for r in rows for v in flips):
                    for bits in product((0,1),repeat=len(coords)):
                        pay(1+len(rows)*len(flips))
                        vals=dict(zip(coords,bits));vals.update(fixed)
                        if any(sum(r[v-1]*(1-2*vals[v]) for v in flips)%3 for r in rows):
                            if not conflict(clauses,tuple(v if vals[v] else -v for v in coords)):
                                failures.extend(coords);ok=False;break
                if ok:return mask,failures
            return None,failures
        misses=[]
        for bit in (0,1):
            mask,failed=choose(bit)
            if mask is not None:return (bit,(mask,),None),used
            misses.append((bit,failed))
        # A failed sufficient implication is not an unsatisfiability proof.
        # Try at most four coordinates from the failed obligations; both
        # complementary guards must acquire an independently valid repair.
        for bit,failed in misses:
            pay(1+len(failed))
            for v in tuple(dict.fromkeys(x for x in failed if x!=obs))[:4]:
                a,_=choose(bit,-v)
                if a is None:continue
                b,_=choose(bit,v)
                if b is not None:
                    return (bit,tuple(dict.fromkeys((a,b))),v-1),used
        return None,used
    except Refused:return None,used
