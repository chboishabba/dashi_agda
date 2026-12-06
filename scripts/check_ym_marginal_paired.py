#!/usr/bin/env python3
"""Exact paired-column first-shell sign grid for native averaged Wilson.
Reuse literal rational vertex owner; no dense quartic Hessian. Finite grid only.
"""
import argparse,json,os
from fractions import Fraction as Q
from itertools import product
from math import lcm
from pathlib import Path
import numpy as np
import sympy as S
from check_ym_averaged_rational_taylor_node import Exact,R,constR,colour,jmap,jmul,jadd,jscale,motion
from check_ym_exact_external_alias_taylor import jets,sharp,const,eq

def dm(x):
    den=lcm(*(int(v.q) for v in x));return np.array([int(v*den) for v in x],dtype=object).reshape(x.shape),den

def mm(x,y):
    a,d=dm(x);b,e=dm(y);return S.Matrix((a@b).tolist())/(d*e)

def mul(a,b):
    aa=[dm(x) for x in a];bb=[dm(x) for x in b];out=[]
    for j in range(3):
        ds=[aa[i][1]*bb[j-i][1] for i in range(j+1)];d=lcm(*ds)
        z=sum((aa[i][0]@bb[j-i][0])*(d//ds[i]) for i in range(j+1));out.append(S.Matrix(z.tolist())/d)
    return out

def inv(h):
    g=h[0].inv(method='DM');x=mm(g,h[1]);return [g,-mm(x,g),mm(mm(x,x),g)-mm(mm(g,h[2]),g)]

class Paired(Exact):
    def symbols(self,flags,v):
        key=(tuple(flags),Q(v))
        if key not in self.cache:
            a=jets(self.A,45,*key);b=jets(self.B,4,*key);H=mul(sharp(a),a);G=inv(H);assert eq(mul(H,G),const(S.eye(45)))
            T=[-x for x in mul(mul(G,sharp(a)),b)];self.cache[key]=(G,T)
        return self.cache[key]
    def external(self,p,v,q=None):
        q=const(S.eye(4)[:,1]) if q is None else q;G,T=self.symbols(p,v);w=mul(T,q)
        return tuple(colour(R.from_matrix(a).at((slice(None),0)).at((slice(None),None,None)),2) for a in w),tuple(colour(R.from_matrix(a).at((slice(None),0)).at((slice(None),None,None)),2) for a in q)
    def paired_tadpole(self,k,G,c):
        # x=e_i, y=G e_i, pair columns instead of tensor product.
        zero=(0,)*4;p=zero;v=Q(1);n=4;target=15
        e,f=self.external(p,v);em,fm=self.external(p,-v);v0={1:e,2:em};q0={1:f,2:fm}
        v0[4]=constR(colour(R(np.eye(45,dtype=np.int64)[:,:,None]),c))
        v0[8]=constR(colour(R.from_matrix(G).at((slice(None),slice(None),None)),c))
        mom=motion([(p,v),(p,-v),(k,Q(0)),(k,Q(0))],n);f=self.curvature(self.fine(v0,q0,mom),mom)
        def dotmask(a,b,mask):
            z=None
            for i,x in a.items():
                j=mask^i
                if i&mask!=i or j not in b:continue
                val=jmap(jmul(x,b[j]),lambda a:a.sum(-1));z=val if z is None else jadd(z,val)
            return z
        result=jscale(jmap(dotmask(f,f,target),lambda a:a.sum(0)),Q(1,2))
        f1={k:a for k,a in f.items() if k.bit_count()==1}
        for i in range(1,target):
            if i.bit_count()==2:result=jadd(result,jscale(jmap(jmul(dotmask(f1,f1,i),dotmask(f1,f1,target^i)),lambda a:a.sum(0)),Q(-1,24)))
        # Mixed external coefficient /2, as in Exact.block; then sum paired columns.
        return [Q(sum(map(int,a.n.ravel())),a.d)/2 for a in result]
    def run(self,k):
        G,_=self.symbols(k,Q(0));other,_=self.symbols(k,Q(-1));B=self.block(k);print('exact cubic',k,flush=True)
        r=self.paired_tadpole(k,G[0],0);z=self.paired_tadpole(k,G[0],2);td=[(2*a+b)/2 for a,b in zip(r,z)];print('exact paired quartic',k,flush=True)
        bubble=[-Q(S.trace(x))/2 for x in mul(mul(mul(G,B),other),sharp(B))];haar=self.haar();assert td[1]==bubble[1]==haar[1]==0
        return {'node':list(k),'tadpole':[str(td[0]),'0',str(-td[2])],'bubble':[str(bubble[0]),'0',str(-bubble[2])],'haar':[str(haar[0]),'0',str(-haar[2])],'total':[str(td[0]+bubble[0]+haar[0]),'0',str(-td[2]-bubble[2]-haar[2])]}

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--checkpoint',type=Path,required=True);ap.add_argument('--max-nodes',type=int,default=0);a=ap.parse_args()
    nodes=list(product((0,1),repeat=4));rs={}
    if a.checkpoint.exists():
        for r in json.loads(a.checkpoint.read_text()):
            k=tuple(r['node']);assert k in nodes and k not in rs;rs[k]=r
    h=Paired();count=0
    for k in nodes:
        if k in rs:continue
        r=h.run(k);rs[k]=r;count+=1
        tmp=a.checkpoint.with_suffix('.tmp');tmp.write_text(json.dumps(list(rs.values()),indent=2)+'\n');os.replace(tmp,a.checkpoint)
        print('CHECKPOINT',k,r['total'],flush=True)
        if a.max_nodes and count>=a.max_nodes:break
    if len(rs)==16:
        out={a:[str(sum(Q(r[a][j]) for r in rs.values())/16) for j in range(3)] for a in ('tadpole','bubble','haar','total')}
        assert Q(rs[(0,0,0,0)]['total'][2])==Q(883,3072) and Q(rs[(1,0,0,0)]['total'][2])==Q(581971,592704)
        print('COMPLETE',json.dumps(out),flush=True)
    else:print('PARTIAL',len(rs),'of 16',flush=True)
if __name__=='__main__':main()
