"""Compile once, seed many; actual B3/S23 pattern and bounded evolution.
JMD direction; classical Conway Life/glider logic. Reference, not product runtime.
"""
from dataclasses import dataclass
from collections import defaultdict, Counter
from pathlib import Path
import json
import argparse
from check_ssp15_life_compiler_20261212 import P,F,G,compile_rules,lane,shift,decode,literal,factor

@dataclass(frozen=True)
class Pattern:
    fractions: tuple
    rails: tuple
    ticks: int
    pitch: int
    columns: int=12
    @classmethod
    def compile(cls,fractions):
        rails=compile_rules(fractions)
        width=max(len(t) for t,_ in rails)
        ticks=4*(12*width+20)
        return cls(tuple(fractions),rails,ticks,2*ticks+100)
    def origin(self,j):return (j%self.columns*self.pitch,j//self.columns*self.pitch)
    def initial(self,bits):
        if len(bits)!=15 or any(x not in (0,1) for x in bits):raise ValueError('Boolean SSP15 input required')
        cells=set()
        for j,(t,_) in enumerate(self.rails):cells.update(shift(lane(t,bits),*self.origin(j)))
        return cells
    def output(self,cells):
        target=shift(G,self.ticks//4,self.ticks//4)
        return decode(self.rails,[shift(target,*self.origin(j))<=cells for j in range(len(self.rails))])

def run(cells,ticks,budget):
    """Gas counts exactly 8 neighbor visits per live cell per generation.
    Compilation, allocation, hash operations, IO and readout are separate costs.
    Refuse before a generation if its entire neighbor-visit cost cannot be paid.
    """
    cells=set(cells);gas=0
    for t in range(ticks):
        cost=8*len(cells)
        if cost>budget-gas:return cells,t,gas,False
        counts=Counter((x+i,y+j) for x,y in cells for i in (-1,0,1) for j in (-1,0,1) if i or j)
        cells={p for p,n in counts.items() if n==3 or n==2 and p in cells};gas+=cost
    return cells,ticks,gas,True

def rle(cells):
    rows=defaultdict(list)
    for x,y in cells:
        if x<0 or y<0:raise ValueError('negative export coordinate')
        rows[y].append(x)
    width=max(x for x,y in cells)+1;height=max(rows)+1
    out=[];last_y=0
    def token(n,c):return (str(n) if n!=1 else '')+c if n else ''
    for y,xs in sorted(rows.items()):
        out.append(token(y-last_y,'$'));last_y=y;last_x=0
        xs=sorted(xs);i=0
        while i<len(xs):
            a=xs[i];j=i+1
            while j<len(xs) and xs[j]==xs[j-1]+1:j+=1
            out.append(token(a-last_x,'b'));out.append(token(j-i,'o'));last_x=xs[j-1]+1;i=j
    out.append('!');body=''.join(out)
    return f'x = {width}, y = {height}, rule = B3/S23\n'+'\n'.join(body[i:i+70] for i in range(0,len(body),70))+'\n'

def parse_rle(text):
    cells=set();x=y=n=0
    for c in ''.join(text.splitlines()[1:]):
        if c.isdigit():n=n*10+int(c);continue
        k=n or 1;n=0
        if c=='o':cells.update((x+i,y) for i in range(k));x+=k
        elif c=='b':x+=k
        elif c=='$':y+=k;x=0
        elif c=='!':return cells
        else:raise ValueError('bad RLE')
    raise ValueError('missing end')

def main():
    p=Pattern.compile(F);checks=[]
    for n in (1,6,13,2,7,5,78):
        support=factor(n);bits=tuple(int(i in support) for i in range(15));initial=p.initial(bits)
        wire=rle(initial);assert parse_rle(wire)==initial
        cells,t,gas,ok=run(initial,p.ticks,100_000_000);assert ok and p.output(cells)==literal(bits)
        _,t2,g2,ok2=run(initial,p.ticks,gas-1);assert not ok2 and t2<t and g2<=gas-1
        checks.append(dict(seed=n,rule=p.output(cells)[0],gas=gas,live_initial=len(initial),live_final=len(cells),refused_clock=t2))
    print(json.dumps(dict(rails=len(p.rails),ticks=p.ticks,checks=checks),indent=2))
    parser=argparse.ArgumentParser();parser.add_argument('--export',type=Path);parser.add_argument('--seed',type=int,default=6);a=parser.parse_args()
    if a.export:
        support=factor(a.seed);bits=tuple(int(i in support) for i in range(15));a.export.write_text(rle(p.initial(bits)))
        a.export.with_suffix('.json').write_text(json.dumps(dict(fractions=p.fractions,primes=P,seed=a.seed,ticks=p.ticks,pitch=p.pitch,columns=p.columns,rails=p.rails),indent=2)+'\n')
if __name__=='__main__':main()
