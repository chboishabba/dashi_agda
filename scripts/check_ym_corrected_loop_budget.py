#!/usr/bin/env python3
"""Actual signed loop residual budget for a factorized Laurent correction.
The center is a specified exact constant term, NOT evaluated by this script.
"""
from fractions import Fraction as Q
from pathlib import Path
from math import isqrt, comb
import hashlib,json,argparse

def up(x,d=10**12):
    n=(x.numerator*d*d+x.denominator-1)//x.denominator;a=isqrt(n);return Q(a+(a*a<n),d)

def assemble(data,kind):
    a={};cols=set()
    for label,blocks in data['chunks'].items():
        k,l,h=label.split(':');l,h=int(l),int(h)
        if k!=kind:continue
        assert not cols.intersection(range(l,h));cols.update(range(l,h))
        for key,m in blocks:
            key=tuple(key);v=a.setdefault(key,[[Q(0) for _ in range(45)] for _ in range(45)])
            for i,row in enumerate(m):v[i][l:h]=map(Q,row)
    assert cols==set(range(45));return a

def cap(m):return max(max(sum(map(abs,r)) for r in m),max(sum(map(abs,r)) for r in zip(*m)))

def run(checkpoint,receipt,output):
    raw=Path(checkpoint).read_bytes();data=json.loads(raw);r=json.loads(Path(receipt).read_text());assert hashlib.sha256(raw).hexdigest()==r['checkpoint_sha256']
    eps,r1,r2=map(Q,r['residual_shift_caps']);a1=Q(r['relative_H1_cap']);a2=Q(r['relative_H2_cap']);g=min(Q(48),Q(r['inverse_cap']));assert 0<eps<1
    B=assemble(data,'bubble');T=assemble(data,'transverse');L=assemble(data,'longitudinal')
    bs=[up(sum(x*x for k,m in B.items() if k[0]==j for row in m for x in row)) for j in range(3)]
    cc=Q(0)
    for k in T.keys()|L.keys():
        if k[0]!=2:continue
        zero=[[Q(0)]*45 for _ in range(45)];m=T.get(k,zero);n=L.get(k,zero);cc+=cap([[2*x+y for x,y in zip(a,b)] for a,b in zip(m,n)])
    R2=Q(r['residual_shift_L2_squared'][0]);out=[]
    for q in [1,2,4,8,12,16,20,24,28,32]:
        s=[eps**q,q*eps**(q-1)*r1,q*eps**(q-1)*r2+(comb(q,2)*eps**(q-2)*r1*r1 if q>=2 else 0)]
        t=[(2*s[0]+s[0]**2)*bs[j]+(1+s[0])*sum(bs[i]*s[j-i] for i in range(j)) for j in range(3)]
        # sqrt(E_j)<=g ||r_j||_2 for A0=H(.)H.
        e=[g*x for x in t];bubble=(e[1]+a1*e[0])**2+2*e[0]*e[2]+a2*e[0]**2
        tad=cc*g*eps**(2*q-2)*R2;radius=(bubble+tad)/2
        out.append({'q':q,'signed_radius':str(radius),'signed_radius_float':float(radius),'bubble_bound':str(bubble),'tadpole_bound':str(tad),'residual_cap':str(s[0])})
        print(q,float(s[0]),float(radius),flush=True)
    Path(output).write_text(json.dumps({'checkpoint_sha256':r['checkpoint_sha256'],'B_L2_upper':list(map(str,bs)),'C2_operator_cap':str(cc),'inverse_cap_used':str(g),'budgets':out,'scope':'Exact radius about unevaluated Laurent variational CT; not a signed interval or proof of sign.'},indent=2)+'\n')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('checkpoint');p.add_argument('receipt');p.add_argument('output');a=p.parse_args();run(a.checkpoint,a.receipt,a.output)
