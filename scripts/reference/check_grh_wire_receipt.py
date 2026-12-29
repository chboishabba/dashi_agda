"""Local original-wire proof-source controls, not Lean kernel acceptance."""
import argparse
import json
import subprocess
from pathlib import Path
from hashlib import sha256, sha1
from grh_wire_receipt_lean import emit, decode, histogram_bins, MAX_BYTES


def u32(n): return n.to_bytes(4,'big')
def nat(n):
    b=n.to_bytes((n.bit_length()+7)//8,'big');return u32(len(b))+b

def snapshot(scope,nodes,ds):
    b=b'DPR1'+b''.join(map(nat,scope))+u32(len(nodes))
    for n,fs in nodes:
        b+=nat(n)+u32(len(fs))+b''.join(u32(j)+u32(e)+u32(w) for j,e,w in fs)
    return b+u32(len(ds))+b''.join(u32(k)+nat(n)+(u32(v) if k==1 else nat(v)) for k,n,v in ds)


def frame(b):return u32(len(b))+b


def fixture():
    scope=(2,1,6,11)
    f7=snapshot((2,1,6,7),[(2,[]),(3,[(0,1,2)]),(7,[(1,1,2)])],[(1,7,2)])
    f9=snapshot((2,1,8,9),[],[(3,9,2)])
    f11=snapshot((2,1,10,11),[(2,[]),(5,[(0,2,2)]),(11,[(1,1,2)])],[(1,11,2)])
    journal=b'DPJ1'+frame(snapshot(scope,[],[]))+frame(f7)+frame(f9)+frame(f11)
    compact=snapshot(scope,[(2,[]),(3,[(0,1,2)]),(5,[(0,2,2)]),(7,[(1,1,2)]),(11,[(2,1,2)])],[(1,7,3),(3,9,2),(1,11,4)])
    n=461168601842738790401
    wide_scope=(1,0,n-1,n)
    wide=snapshot(wide_scope,[(2,[]),(n,[(0,64,3)])],[(1,n,1)])
    # Two DIFFERENT original witnesses for partial factors of 31.
    multi_scope=(1,0,30,31)
    multi=snapshot(multi_scope,[(2,[]),(3,[(0,1,2)]),(31,[(0,1,3),(1,1,5)])],[(1,31,2)])
    empty_scope=(2,1,0,2)
    empty=snapshot(empty_scope,[(2,[])],[])
    dscope=(1,0,3,4)
    divisor=snapshot(dscope,[],[(2,4,2)])
    return [(scope,journal,2),(scope,compact,2),(wide_scope,wide,1),(multi_scope,multi,1),(empty_scope,empty,0),(dscope,divisor,0)]


def refuse(f):
    try:f()
    except (ValueError,AssertionError):return
    raise AssertionError('accepted invalid input')


def check_histograms():
    # All selected integers, not merely the primes; both original formats.
    sc=(1,0,1,11)
    g=[(2,[]),(3,[(0,1,2)]),(5,[(0,2,2)]),(7,[(1,1,2)]),(11,[(2,1,2)])]
    ds=[(1,2,0),(1,3,1),(2,4,2),(1,5,2),(2,6,2),
        (1,7,3),(2,8,2),(3,9,2),(2,10,2),(1,11,4)]
    dpr=snapshot(sc,g,ds)
    dpj=b'DPJ1'+frame(snapshot(sc,[],[]))+b''.join(
        frame(snapshot((1,0,n-1,n),g if k==1 else [],[(k,n,v)])) for k,n,v in ds)
    coords=sources=refusals=0
    for raw in (dpr,dpj):
        _,cs,count=decode(raw,sc);assert count==5
        for q in (1,2,8,9,49,121,343,4096):
            bins=histogram_bins(cs,q)
            # Independent bounded trial census, including nonunits and 0.
            expected=[sum(n%q==a and all(n%d for d in range(2,n))
                          for n in range(2,12)) for a in range(q)]
            assert bins==expected and sum(bins)==5
            src=emit(raw,sc,q);assert src==emit(raw,sc,q)
            assert f'private def histogramBins : List Nat := {bins}' in src
            assert '#print axioms byte_histogram' in src and '#print axioms byte_count' in src
            assert all(x not in src for x in ('sorry','native_decide','admit','axiom '))
            coords+=q;sources+=1
        for q in (0,-1,4097,True):
            refuse(lambda:emit(raw,sc,q));refusals+=1
        refuse(lambda:emit(raw[:-1],sc,8));refusals+=1
        refuse(lambda:emit(raw,(1,0,1,12),8));refusals+=1
    for sc,raw,k in fixture():
        if sc[:2]!=(1,0):
            refuse(lambda:emit(raw,sc,8));refusals+=1
        else:
            _,cs,_=decode(raw,sc)
            for q in (1,8,49):
                bins=histogram_bins(cs,q)
                assert sum(bins)==k and f'private def histogramBins : List Nat := {bins}' in emit(raw,sc,q)
                sources+=1
    empty=(1,0,0,1);raw=snapshot(empty,[(2,[])],[])
    assert 'private def histogramBins : List Nat := [0, 0]' in emit(raw,empty,2)
    sources+=1
    print('PASS literal histogram sources',sources,'bin coordinates',coords,
          'histogram refusals',refusals,'; no kernel acceptance')

def native(output):
    """Native writer qualification; preserved bytes, source, and logs, not a kernel receipt."""
    root=Path(__file__).resolve().parent
    pins={
        'check_grh_wire_native.c':'1f8be29f6bb71abde8979f2147cc7c78009ff7c6',
        'grh_pocklington_journal.c':'772c567973433ddcb282f795d3496fe86d2d8656',
        'grh_pocklington_restart.c':'9143cb9a7520177ab49f6649d21d112ff7c55676',
        'grh_pocklington_gmp.c':'8abd498a94ebb5787baff4238203b76af8e97488',
        'grh_wire_receipt_lean.py':'07f1b5a5da7869b88fc3f1f9e97bbb48a2a7696f',
        'check_grh_ep_wide_handoff.py':'4104eaf6f253a68f56e493cc79d0849c5141b379',
        'grh_ep_interval.py':'3772aca09b47ecf09deab3ccf078a3803a60abdf',
    }
    for name,want in pins.items():
        b=(root/name).read_bytes()
        assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==want, name
    output=output.resolve(); output.mkdir(parents=True)
    binary=output/'wire-native-test'
    def run(cmd,label):
        with (output/(label+'.log')).open('x') as log:
            subprocess.run(cmd,cwd=output,stdout=log,stderr=subprocess.STDOUT,check=True,timeout=90)
    run(['cc','-std=c11','-O2','-Wall','-Wextra','-Werror',str(root/'check_grh_wire_native.c'),'-lgmp','-o',str(binary)],'compile')
    run([str(binary)],'native')
    records=[]
    for filename,sc,expected_k,kinds in (
        ('mixed.dpj1',(2,1,6,15),3,[1,3,1,1,2]),
        ('wide.dpr1',(1,0,461168601842738790400,461168601842738790401),1,[1]),
    ):
        raw=(output/filename).read_bytes()
        _,cells,k=decode(raw,sc)
        assert k==expected_k and [d[0] for _,d in cells]==kinds
        source=emit(raw,sc); assert source==emit(raw,sc)
        target=filename+'.lean'; (output/target).write_text(source,encoding='utf-8')
        records.append({'input':filename,'query':sc,'count':k,'kinds':kinds,
                        'input_sha256':sha256(raw).hexdigest(),'source':target,
                        'source_sha256':sha256(source.encode()).hexdigest()})
    (output/'native-source.json').write_text(json.dumps({'status':'native-replay-and-source-only','kernel_accepted':False,
        'source_blobs':pins,'records':records},indent=2)+'\n')
    print('PASS native original writer -> wire proof source, 2 fixtures; no kernel acceptance',output)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--native-output',type=Path)
    args=p.parse_args()
    total=0
    for sc,raw,k in fixture():
        root,cs,count=decode(raw,sc);assert count==k
        src=emit(raw,sc);assert src==emit(raw,sc)
        assert 'theorem byte_count : decodeWire sc raw=some packet' in src
        assert '#print axioms byte_count' in src and all(x not in src for x in ('sorry','native_decide','admit','axiom '))
        for i in range(len(raw)):
            refuse(lambda:emit(raw[:i],sc));total+=1
        for wrong in (b'X'+raw[1:],raw+b'\0',b'X'* (MAX_BYTES+1)):
            refuse(lambda:emit(wrong,sc));total+=1
        refuse(lambda:emit(raw,(sc[0],sc[1],sc[2],sc[3]+1)));total+=1
        print('PASS source',sc,'count',k,'wire bytes',len(raw),'sha256',sha256(src.encode()).hexdigest(),flush=True)
    sc=(1,0,30,31)
    for fs in ([(0,1,1),(1,1,5)],[(0,1,3),(1,1,1)],[(1,1,3),(0,1,5)],[(0,0,3),(1,1,5)],[(0,1,3)]):
        bad=snapshot(sc,[(2,[]),(3,[(0,1,2)]),(31,fs)],[(1,31,2)])
        refuse(lambda:emit(bad,sc));total+=1
    # Valid mathematical prefix that does not exhaust the requested scope.
    sc=(1,0,1,3);bad=snapshot(sc,[(2,[])],[(1,2,0)])
    refuse(lambda:emit(bad,sc));total+=1
    sc=(1,0,1,2);bad=b'DPJ1'+frame(snapshot(sc,[(2,[])],[]))+frame(snapshot(sc,[(2,[])],[(1,2,0)]))
    refuse(lambda:emit(bad,sc));total+=1
    print('PASS refusals',total,'; no kernel acceptance')
    check_histograms()
    if args.native_output is not None: native(args.native_output)

if __name__=='__main__':main()
