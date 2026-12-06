import sys
from verify_nodes import *
from time import monotonic

def at(a,z,j=0,deriv=0):
    return sum((v*(S.I*d[2])**deriv* S.prod(w**i for w,i in zip(z,d[1:])) for d,v in a.items() if d[0]==j),S.zeros(45)).applyfunc(S.expand)
def mulc(a,b):
    ar,ai=a.applyfunc(S.re),a.applyfunc(S.im);br,bi=b.applyfunc(S.re),b.applyfunc(S.im)
    return mm(ar,br)-mm(ai,bi)+S.I*(mm(ar,bi)+mm(ai,br))
o=json.loads(Path(sys.argv[1]).read_text());H=load(o['H']);B=assemble(o,'bubble');R=assemble(o,'transverse');Z0=assemble(o,'longitudinal')
for z in [(S.I,S.Integer(1),S.Integer(1),S.Integer(1)),(S.Integer(1),S.I,S.Integer(1),S.Integer(1)),(S.I,S.I,S.Integer(1),S.Integer(1))]:
    h=at(H,z);g=h.inv(method='DM').applyfunc(S.expand);b=at(B,z);c=2*at(R,z)+at(Z0,z);v=at(H,z,deriv=1);w=at(H,z,deriv=2)
    assert h==h.conjugate().T and c==c.conjugate().T
    td=S.trace(mulc(g,c))/2;bb=-S.trace(mulc(mulc(mulc(g,b),g),b.conjugate().T))/2
    gv=mulc(g,v);ward=2*S.trace(mulc(g,w)-mulc(gv,gv));assert S.expand(td+bb-ward)==0,(z,td+bb,ward)
    print(z,S.expand(ward),'PASS',flush=True)
