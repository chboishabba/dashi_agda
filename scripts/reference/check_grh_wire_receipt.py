"""Local original-wire proof-source controls, not Lean kernel acceptance."""
import argparse
import json
import subprocess
from pathlib import Path
from hashlib import sha256, sha1
from grh_wire_receipt_lean import emit, decode, MAX_BYTES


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


def native(output):
    """Native writer qualification; preserved bytes, source, and logs, not a kernel receipt."""
    root=Path(__file__).resolve().parent
    pins={
        'check_grh_wire_native.c':'1f8be29f6bb71abde8979f2147cc7c78009ff7c6',
        'grh_pocklington_journal.c':'772c567973433ddcb282f795d3496fe86d2d8656',
        'grh_pocklington_restart.c':'9143cb9a7520177ab49f6649d21d112ff7c55676',
        'grh_pocklington_gmp.c':'8abd498a94ebb5787baff4238203b76af8e97488',
        'grh_wire_receipt_lean.py':'32b46d3ef62ac400c97b7d6e6b0c2aa648393cff',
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
    if args.native_output is not None: native(args.native_output)

if __name__=='__main__':main()
