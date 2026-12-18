"""Exact Section53 factor/bit-PHP generator translation; native Z3 C API."""
import ctypes as C, ctypes.util, json, re, time

def factor(w,N):
    n=2*w; F=[]
    def gate(xs,fn):
        nonlocal n
        n+=1; o=n
        for v in range(1<<len(xs)):
            b=[v>>i&1 for i in range(len(xs))]
            F.append([-x if b[i] else x for i,x in enumerate(xs)]+[o if fn(*b) else -o])
        return o
    def AND(a,b):return gate([a,b],lambda x,y:x&y)
    def XOR(a,b):return gate([a,b],lambda x,y:x^y)
    def OR(a,b):return gate([a,b],lambda x,y:x|y)
    n+=1; zero=n; F.append([-zero]); S=[zero]*(2*w)
    for j in range(w):
        row=[AND(i-j+1,w+j+1) if j<=i<j+w else zero for i in range(2*w)]
        carry=zero; T=[]
        for a,b in zip(S,row):
            t=XOR(a,b);T.append(XOR(t,carry));carry=OR(AND(a,b),AND(carry,t))
        S=T;F.append([-carry])
    F.extend([S[i] if N>>i&1 else -S[i]] for i in range(2*w))
    F.extend([list(range(2,w+1)),list(range(w+2,2*w+1))]);return n,F

def bitphp(l,p):
    h=1<<l; n=p*l; F=[]
    for i in range(p):
        for j in range(i+1,p):
            for a in range(h):
                F.append([-(r*l+k+1) if a>>k&1 else r*l+k+1 for r in (i,j) for k in range(l)])
    return n,F

def fingerprint(n,F):
    h=14695981039346656037
    for c in json.dumps([n,F],separators=(',',':')).encode():h=((h^c)*1099511628211)&((1<<64)-1)
    return format(h,'016x')

class Z3:
    def __init__(self):
        self.z=C.CDLL(C.util.find_library('z3') or 'libz3.so.4');z=self.z
        z.Z3_mk_config.restype=C.c_void_p;z.Z3_mk_context.argtypes=[C.c_void_p];z.Z3_mk_context.restype=C.c_void_p
        z.Z3_del_config.argtypes=[C.c_void_p];z.Z3_del_context.argtypes=[C.c_void_p]
        z.Z3_eval_smtlib2_string.argtypes=[C.c_void_p,C.c_char_p];z.Z3_eval_smtlib2_string.restype=C.c_char_p
        z.Z3_get_full_version.restype=C.c_char_p;self.version=z.Z3_get_full_version().decode()
    def solve(self,n,F,limit):
        names=[f'x{i}' for i in range(1,n+1)];P=[f'(set-option :timeout {limit})']+[f'(declare-const {v} Bool)' for v in names]
        def lit(l):return f'x{l}' if l>0 else f'(not x{-l})'
        P.extend('(assert '+('(or '+' '.join(map(lit,c))+')' if c else 'false')+')' for c in F);P.append('(check-sat)')
        t=time.perf_counter();z=self.z;cfg=z.Z3_mk_config();ctx=z.Z3_mk_context(cfg);z.Z3_del_config(cfg)
        try:
            s=z.Z3_eval_smtlib2_string(ctx,'\n'.join(P).encode()).decode().strip();assert s in ('sat','unsat','unknown'),s
            x=None
            if s=='sat':
                raw=z.Z3_eval_smtlib2_string(ctx,('(get-value ('+' '.join(names)+'))').encode()).decode();M=dict(re.findall(r'\(x(\d+) (true|false)\)',raw));assert len(M)==n
                x=sum((v=='true')<<(int(i)-1) for i,v in M.items());assert all(any(bool(x>>(abs(l)-1)&1)==(l>0) for l in c) for c in F)
            return dict(status=s,ms=round(1000*(time.perf_counter()-t),3),witness=None if x is None else str(x))
        finally:z.Z3_del_context(ctx)

def main():
    Z=Z3();R=[]
    for w,N in [(3,15),(3,17),(3,21),(4,35),(4,37),(5,77),(5,83)]:
        n,F=factor(w,N);q=Z.solve(n,F,500);truth=any(N%a==0 and 2<=N//a<1<<w for a in range(2,1<<w));assert q['status']=='unknown' or (q['status']=='sat')==truth
        if q['status']=='sat':
            x=int(q['witness']);m=(1<<w)-1;a,b=x&m,(x>>w)&m;assert a*b==N and a>=2 and b>=2;q['factors']=[a,b]
        R.append(dict(id=f'factor_{N}',n=n,m=len(F),fingerprint=fingerprint(n,F),expected='sat' if truth else 'unsat',z3=q))
    for l in (1,2,3,4):
        for extra in (0,1):
            p=(1<<l)+extra;n,F=bitphp(l,p);q=Z.solve(n,F,500);assert q['status']=='unknown' or (q['status']=='sat')==(not extra)
            R.append(dict(id=f'bitphp_{l}_{extra}',n=n,m=len(F),fingerprint=fingerprint(n,F),expected='unsat' if extra else 'sat',z3=q))
    print(json.dumps(dict(z3=Z.version,timeout_ms=500,cases=R),indent=2))
if __name__=='__main__':main()
