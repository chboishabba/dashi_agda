"""Local original-wire proof-source controls, not Lean kernel acceptance."""
from hashlib import sha256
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


def main():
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

if __name__=='__main__':main()
