"""Original DPR1/DPJ1 -> literal Lean byte/count proof candidate.
Reference emitter, not a kernel result or native decoder refinement.
Reuses independent original integer replay and the pinned PrimeCert donor.
"""
import argparse
from dataclasses import dataclass
from pathlib import Path
from math import gcd
import sys
from check_grh_ep_wide_handoff import independent_replay, independent_journal_replay

MAX_BYTES = 65536  # concrete proof-source lane, not native format limit
MAX_CELLS = 256
MAX_NODES = 512


def need(ok, why):
    if not ok:
        raise ValueError(why)


@dataclass(frozen=True)
class Snapshot:
    scope: tuple
    graph: tuple
    decisions: tuple


class Reader:
    def __init__(self, raw):
        self.raw, self.pos = raw, 0

    def take(self, n):
        need(0 <= n <= len(self.raw)-self.pos, 'truncated bytes')
        result = self.raw[self.pos:self.pos+n]
        self.pos += n
        return result

    def u32(self):
        return int.from_bytes(self.take(4), 'big')

    def nat(self):
        n = self.u32()
        need(n <= 512, 'integer width')
        raw = self.take(n)
        need(not raw or raw[0] != 0, 'noncanonical natural')
        return int.from_bytes(raw, 'big')

    def frame(self):
        n = self.u32()
        need(0 < n <= 4*1024*1024, 'frame length')
        return self.take(n)

    def done(self):
        return self.pos == len(self.raw)


def snapshot(raw, scope):
    r = Reader(raw)
    need(len(raw) <= 4*1024*1024 and r.take(4) == b'DPR1', 'snapshot magic/size')
    need(tuple(r.nat() for _ in range(4)) == scope, 'independent scope mismatch')
    k = r.u32()
    need(k <= MAX_NODES, 'graph size')
    nodes = []
    for _ in range(k):
        n, nf = r.nat(), r.u32()
        need(nf <= 64, 'factor count')
        nodes.append((n, tuple((r.u32(),r.u32(),r.u32()) for _ in range(nf))))
    nr = r.u32()
    need(nr <= MAX_CELLS, 'concrete proof cell cap')
    decisions = []
    for _ in range(nr):
        k, n = r.u32(), r.nat()
        need(k in (1,2,3), 'record kind')
        decisions.append((k,n,r.u32() if k==1 else r.nat()))
    need(r.done(), 'trailing bytes')
    return Snapshot(scope,tuple(nodes),tuple(decisions))


def decode(raw, scope):
    need(__debug__, 'original independent checker requires assertions enabled')
    need(type(raw) is bytes and len(raw) <= MAX_BYTES, 'concrete proof byte cap')
    need(len(scope)==4 and all(type(x) is int for x in scope), 'scope types')
    q,a,lo,hi = scope
    need(0 < q and 0 <= a < q and 0 <= lo <= hi and max(scope).bit_length() <= 4096, 'canonical scope')
    start = max(2,lo+1); start += (a-start)%q
    if raw[:4] == b'DPR1':
        s = snapshot(raw,scope)
        root = s.graph
        cells = [(s.graph,d) for d in s.decisions]
        oracle = independent_replay(raw,*scope)
    else:
        r = Reader(raw)
        need(r.take(4)==b'DPJ1', 'journal magic')
        header = snapshot(r.frame(),scope)
        need(not header.graph and not header.decisions, 'journal header must be empty')
        root, cells = (), []
        while not r.done():
            n = start+len(cells)*q
            need(n <= hi and len(cells)<MAX_CELLS, 'journal extent')
            s = snapshot(r.frame(),(q,a,n-1,n))
            need(len(s.decisions)==1 and s.decisions[0][1]==n, 'one ordered cell required')
            cells.append((s.graph,s.decisions[0]))
        oracle = independent_journal_replay(raw,*scope)
    need(all(d[1]==start+i*q<=hi for i,(_,d) in enumerate(cells)), 'ordered candidates')
    ps = [d[1] for _,d in cells if d[0]==1]
    complete = start+len(cells)*q>hi
    need(oracle==(len(cells),ps,complete,[d[0] for _,d in cells]), 'independent replay disagreement')
    need(complete, 'incomplete prefix is not an exact interval count')
    return root, cells, len(ps)


def seq(xs): return '['+', '.join(xs)+']'
def tri(xs): return '⟨'+', '.join(map(str,xs))+'⟩'
def node(n): return '⟨'+str(n[0])+', '+seq(map(tri,n[1]))+'⟩'
def graph(g): return seq(map(node,g))


def histogram_bins(cells, q):
    need(type(q) is int and 1<=q<=4096,'histogram modulus')
    bins=[0]*q
    for _,(kind,n,_) in cells:
        if kind==1: bins[n%q]+=1
    return bins


def emit(raw, scope, histogram=None):
    root, cells, count = decode(raw,scope)
    if histogram is not None:
        need(scope[:2]==(1,0),'histogram requires exhausted modulus-one scope')
        bins=histogram_bins(cells,histogram)
    out = ['import GRHWireTraceExact','namespace Dashi.WireReceipt',
           'open Dashi.GRHWireTraceExact Dashi.GRHJournalEuclideanExact Dashi.GRHDirichletWeightedPrimeExact',
           'set_option maxRecDepth 100000','set_option maxHeartbeats 8000000',
           'private def sc : Scope := '+tri(scope), 'private def raw : Bytes := [']
    out.extend('  '+', '.join(map(str,raw[i:i+32]))+(',' if i+32<len(raw) else '') for i in range(0,len(raw),32))
    out.append(']')
    graphs = {}
    reduce_true = 'by exact eagerReduce (Eq.refl true)'
    reduce_false = 'by exact eagerReduce (Eq.refl false)'
    for g in [root,*[g for g,_ in cells]]:
        if g in graphs: continue
        label = f'g{len(graphs)}'; graphs[g] = label
        out.append(f'private def {label} : List Node := {graph(g)}')
        for i,(n,fs) in enumerate(g):
            name = f'{label}_node{i}'
            out.append(f'private theorem {name} : NodeProof {graph(g[:i])} ({node(g[i])} : Node) := by')
            if n==2:
                out.append('  exact ⟨by decide, Or.inl ⟨by decide, by decide⟩⟩')
            else:
                claims = [(g[j][0],e,w) for j,e,w in fs]
                out.append('  refine ⟨by decide, Or.inr ⟨'+seq(map(tri,claims)) + ', by decide, by decide, by decide, by decide, ?_⟩⟩')
                fact = 'True.intro'
                for j,e,w in reversed(fs):
                    fact = f'⟨⟨{label}_prime{j}, by decide, by decide, by decide, {reduce_true}, {reduce_true}⟩, {fact}⟩'
                out.append('  exact '+fact)
            out.append(f'private theorem {label}_prime{i} : ({n}:Nat).Prime := nodePrime {name}')
        out.append(f'private theorem {label}_ok : GraphProof [] {label} := by')
        out.append(f'  unfold {label}')
        for i in range(len(g)):
            out.append(f'  refine GraphProof.cons {label}_node{i} ?_')
        out.append('  exact GraphProof.nil _')
    for i,(g,(k,n,v)) in enumerate(cells):
        label=graphs[g];name=f'c{i}'
        out.append(f'private def {name} : Cell := ⟨{label}, {tri((k,n,v))}⟩')
        out.append(f'private theorem {name}_ok : CellProof {name} := by')
        if k==1:
            out.append(f'  exact ⟨{label}_ok, Or.inl ⟨by decide, ({node(g[v])} : Node), by decide, by decide⟩⟩')
        elif k==2:
            out.append(f'  exact ⟨{label}_ok, Or.inr (Or.inl ⟨by decide, by decide, by decide, by decide⟩)⟩')
        else:
            d=n-1;s=0
            while d%2==0: d//=2;s+=1
            out.append(f'  refine ⟨{label}_ok, Or.inr (Or.inr ⟨by decide, {d}, {s}, by decide, by decide, by decide, by decide, by decide, {reduce_false}, ?_⟩)⟩')
            out.append(f'  intro j hj\n  interval_cases j <;> exact eagerReduce (Eq.refl false)')
    out += ['private def prefix0 : List Cell := []','private theorem trace0 : WireTrace sc prefix0 sc.lo := WireTrace.empty']
    cur=scope[2]
    for i,(_,(_,n,_)) in enumerate(cells):
        out.append(f'private def prefix{i+1} : List Cell := prefix{i}++[c{i}]')
        out.append(f'private theorem trace{i+1} : WireTrace sc prefix{i+1} {n} := by')
        if i==0:
            out.append(f'  exact WireTrace.first c0 (by decide) c0_ok')
        else:
            out.append(f'  exact WireTrace.step c{i} (by decide) trace{i} (by decide) c{i}_ok')
        cur=n
    out += [f'private def packet : Packet := ⟨{graphs[root]}, prefix{len(cells)}⟩',
            'private theorem decoded : decodeWire sc raw=some packet := by decide',
            f'theorem byte_count : decodeWire sc raw=some packet ∧ GraphProof [] packet.rootGraph ∧ publicCount {scope[0]} {scope[1]} {scope[3]}-publicCount {scope[0]} {scope[1]} {scope[2]}={count} := by',
            f'  have h := byte_exhausted_count sc raw packet {cur} decoded (by decide) {graphs[root]}_ok trace{len(cells)} (by decide) (by decide)',
            f'  have hc : hits (bits packet.cells)={count} := by decide',
            '  exact ⟨h.1,h.2.1,h.2.2.trans hc⟩', '#print axioms byte_count']
    if histogram is not None:
        Q=histogram
        out += [f'private def histogramBins : List Nat := {seq(map(str,bins))}',
                f'theorem byte_histogram : decodeWire sc raw=some packet ∧ GraphProof [] packet.rootGraph ∧ ∀ a : Fin {Q}, publicCount {Q} a.val {scope[3]}-publicCount {Q} a.val {scope[2]}=(histogramBins[a.val]?).getD 0 := by',
                f'  have h := byte_exhausted_histogram sc raw packet {cur} {Q} decoded (by decide) {graphs[root]}_ok trace{len(cells)} (by decide) (by decide)',
                f'  have hb : ∀ a : Fin {Q}, wireBin {Q} a.val packet.cells=(histogramBins[a.val]?).getD 0 := by decide',
                '  exact ⟨h.1,h.2.1,fun a => (h.2.2 a).trans (hb a)⟩',
                '#print axioms byte_histogram']
    out += ['end Dashi.WireReceipt','']
    return '\n'.join(out)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('input',type=Path);p.add_argument('output',type=Path)
    for k in ('q','a','lo','hi'):p.add_argument('--'+k,type=int,required=True)
    p.add_argument('--histogram',type=int)
    args=p.parse_args()
    with args.input.open('rb') as f: raw=f.read(MAX_BYTES+1)
    source=emit(raw,(args.q,args.a,args.lo,args.hi),args.histogram)
    with args.output.open('x',encoding='utf-8') as f:f.write(source)
    print('SOURCE ONLY: literal byte/count theorem candidate')

if __name__=='__main__':
    try:main()
    except (ValueError,AssertionError,OSError) as e:sys.exit('REFUSED: '+str(e))
