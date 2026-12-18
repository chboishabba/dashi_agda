from check_ym_actual_laurent_vertices import *
import sys
from itertools import product

def assemble(out,kind):
    dst={}; covered=set()
    for key,val in out['chunks'].items():
        k,lo,hi=key.split(':');lo,hi=int(lo),int(hi)
        if k!=kind:continue
        assert 0<=lo<hi<=45 and not covered.intersection(range(lo,hi))
        covered.update(range(lo,hi))
        for d,m in load(val).items():
            dst.setdefault(d,S.zeros(45))[:,lo:hi]=m
    assert covered==set(range(45)), (kind, sorted(covered))
    return dst

def dm(x):
    den=lcm(*(int(v.q) for v in x));return np.array([int(v*den) for v in x],dtype=object).reshape(x.shape),den

def mm(x,y):
    a,d=dm(x);b,e=dm(y);return S.Matrix((a@b).tolist())/(d*e)
def jm(a,b):
    out=[]
    for j in range(3):out.append(sum((mm(a[i],b[j-i]) for i in range(j+1)),S.zeros(a[0].rows,b[0].cols)))
    return out

def run():
    out=json.loads(Path(sys.argv[1]).read_text());H=load(out['H']);B=assemble(out,'bubble');R=assemble(out,'transverse');Z0=assemble(out,'longitudinal')
    for a in (R,Z0):
        assert all(v==(-1)**k[0]*a.get((k[0],)+tuple(-x for x in k[1:]),S.zeros(45)).T for k,v in a.items())
    expected=['883/3072','48617/88200','17681/29400','3467/4608','-93384671/74088000','-15089/13824','-15383/13824','-69383/72000','581971/592704','8509/13824','4223/6912','50791/72000','-259/324','-1210249/1620000','-1226239/1620000','-733/1024']
    sums=[]
    for k,e in zip(product((0,1),repeat=4),expected):
        h=node(H,k)[0];g=h.inv(method='DM');hs=node({(j,)+d[1:]:m*Q((-d[1])**j,factorial(j)) for d,m in H.items() for j in range(3)},k);g1=-mm(mm(g,hs[1]),g);g2=mm(mm(mm(mm(g,hs[1]),g),hs[1]),g)-mm(mm(g,hs[2]),g)
        b=node(B,k);r=node(R,k);z=node(Z0,k);td=-S.trace(mm(g,2*r[2]+z[2]))/2
        bb=S.trace(jm(jm(jm([g,S.zeros(45),S.zeros(45)],b),[g,g1,g2]),[(-1)**j*m.T for j,m in enumerate(b)])[2])/2
        ans=td+bb+S.Rational(33,64);print(k,ans,e,flush=True);assert ans==S.Rational(e);sums.append(ans)
    assert sum(sums)/16==S.Rational(-1486855541,10160640000)
    print('PASS all 16 exact sign node totals and grid average')
    print('supports',*[len(x) for x in (H,B,R,Z0)])
if __name__=='__main__':run()
