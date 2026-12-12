import sys
from certify_actual import *

def matrix_proposal(H):
    # Exact least-squares constant inverse: min int ||I-H P||_HS^2.
    A,d=H;C=sum((m.T.astype(object)@m.astype(object) for m in A.values()),np.zeros((45,45),dtype=object));G=S.Matrix(C.tolist())/d**2;M=S.Matrix(A[Z].tolist())/d;P=G.inv(method='DM')*M
    den=256;n=np.array([int(round(Q(v)*den)) for v in P],dtype=np.int64).reshape(45,45);return ({Z:n},den)

def run():
    out=json.loads(Path(sys.argv[1]).read_text());H=load(out['H']);B=split(assemble(out,'bubble'));C=split({k:2*v for k,v in assemble(out,'transverse').items()});Z0=split(assemble(out,'longitudinal'));C=[addp(x,y) for x,y in zip(C,Z0)]
    HL=split(H);HR=split({(j,)+d[1:]:m*Q((-d[1])**j,factorial(j)) for d,m in H.items() for j in range(3)})
    P=matrix_proposal(HL[0]);PS=({tuple(-x for x in k):v.T for k,v in P[0].items()},P[1]);I=pack({Z:S.eye(45)})
    res=addp(I,sc(prodp(HL[0],P),-1));L=addp(addp(P,PS),sc(prodp(prodp(PS,HL[0]),P),-1));tv=-pair(C[2],L);te=pc(C[2])*pair(res,res)*48
    X=[prodp(prodp(P,b),PS) for b in B];AX=jmul(jmul(HL,X),HR);r=[addp(x,sc(y,-1)) for x,y in zip(B,AX)];rr=[sqrt_up(pair(x,x)) for x in r]
    m=Q(1,48)**2;l=list(map(pc,HL));h=list(map(pc,HR));c1=l[0]*h[1]+l[1]*h[0];c2=l[0]*h[2]+l[1]*h[1]+l[2]*h[0]
    val=-(2*jpair(B,X,2)-jpair(X,AX,2));err=(rr[1]**2+2*rr[0]*rr[2])/m+2*c1*rr[0]*rr[1]/m**2+(c1*c1/m**3+c2/m**2)*rr[0]**2
    mid=(tv-val)/2+Q(33,64);e=(err+te)/2
    print('P residual squared',pair(res,res),float(pair(res,res)));print('bubble residual norms',rr);print('bubble value, error',val,float(err));print('tadpole value, error',tv,float(te));print('mid',float(mid),'radius',float(e));print('interval',mid-e,mid+e)
if __name__=='__main__':run()
