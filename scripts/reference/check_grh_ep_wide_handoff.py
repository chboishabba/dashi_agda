"""Johl Brown / DASHI. Actual EP -> wide durable native acquisition.
Independent Python integer replay of the original DPR1 Pocklington evidence.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
from math import gcd
from dataclasses import replace
import subprocess
import sys
from grh_ep_interval import search, verify


def independent_replay(data, q, a, lo, hi):
    pos = 0
    def take(k):
        nonlocal pos
        assert 0 <= k <= len(data)-pos
        b = data[pos:pos+k]; pos += k
        return b
    def u32():
        return int.from_bytes(take(4), 'big')
    def nat():
        k = u32(); assert k <= 512
        b = take(k); assert not b or b[0]
        return int.from_bytes(b, 'big')
    assert len(data) <= 4*1024*1024 and take(4) == b'DPR1'
    assert [nat() for _ in range(4)] == [q, a % q, lo, hi]
    nodes = []; k = u32(); assert k <= 512
    for i in range(k):
        n, nf = nat(), u32()
        assert 2 <= n and nf <= 64 and (not nodes or nodes[-1] < n)
        if n == 2:
            assert i == nf == 0
        else:
            assert n % 2 and nf
            f, prev = 1, -1
            for _ in range(nf):
                child, exponent, witness = u32(), u32(), u32()
                assert prev < child < i and 0 < exponent <= n.bit_length()
                p = nodes[child]; f *= p**exponent; prev = child
                assert (n-1) % f == 0 and 2 <= witness < n
                assert pow(witness, n-1, n) == 1
                assert gcd(pow(witness, (n-1)//p, n)-1, n) == 1
            assert f*f > n
        nodes.append(n)
    start = max(2, lo+1); start += (a-start) % q
    count = u32(); assert count <= 8192
    primes = []; kinds = []
    for i in range(count):
        k, n = u32(), nat(); assert n == start+i*q <= hi
        kinds.append(k)
        if k == 1:
            j = u32(); assert j < len(nodes) and nodes[j] == n; primes.append(n)
        elif k == 2:
            d = nat(); assert 1 < d < n and n % d == 0
        else:
            assert k == 3
            b = nat(); assert n >= 3 and n % 2 and 1 < b < n
            d = n-1; s = 0
            while d % 2 == 0:
                s += 1; d //= 2
            assert pow(b,d,n) != 1 and all(pow(b,d*2**j,n) != n-1 for j in range(s))
    assert pos == len(data)
    return count, primes, start+count*q > hi, kinds


def independent_journal_replay(data, q, a, lo, hi):
    assert data[:4] == b'DPJ1' and len(data) <= 64*1024*1024
    pos = 4
    def frame():
        nonlocal pos
        assert pos+4 <= len(data)
        n = int.from_bytes(data[pos:pos+4], 'big'); pos += 4
        assert 0 < n <= 4*1024*1024 and pos+n <= len(data)
        b = data[pos:pos+n]; pos += n
        return b
    assert independent_replay(frame(),q,a,lo,hi)[:2] == (0,[])
    start = max(2,lo+1); start += (a-start)%q
    count = 0; primes = []; kinds = []
    while pos < len(data):
        n = start+count*q
        assert n <= hi and count < 8192
        k, ps, complete, ks = independent_replay(frame(),q,a,n-1,n)
        assert k == 1 and complete
        primes.extend(ps); kinds.extend(ks); count += 1
    return count, primes, start+count*q > hi, kinds


def run(binary, mode, path, scope, target, budget, floor, trials=200000, witnesses=64, fail=False):
    p = subprocess.run([binary, mode, str(path), *map(str, (*scope,target,budget,floor,trials,witnesses))], capture_output=True,text=True,timeout=10)
    if fail:
        assert p.returncode == 2 and not p.stdout
        return
    assert p.returncode == 0, p.stderr
    lines = p.stdout.splitlines()
    primes = [int(line.split()[1]) for line in lines[:-1]]
    tag,status,*fields = lines[-1].split(); assert tag == 'RESULT'
    fields = dict(f.split('=') for f in fields)
    replay = independent_journal_replay if mode.startswith('journal-') else independent_replay
    checked, proof_primes, complete, kinds = replay(path.read_bytes(), *scope)
    assert primes == proof_primes and int(fields['checked']) == checked and int(fields['primes']) == len(primes)
    assert int(fields['complete']) == complete and int(fields['new']) <= budget
    assert status == ('FOUND' if len(primes)>=target else 'EXHAUSTED' if complete else 'INCOMPLETE')
    return status, checked, primes, fields['reason'], kinds


def main(binary):
    n = 461168601842738790401
    r = search(3,n%3,n-3,n+10**16,2,64,4)
    assert r and r.count>=2 and r.hi>2**64 and verify(r,3,n%3,n-3,r.hi)
    assert not verify(replace(r,count=r.count+1),r.q,r.a,r.lo,r.hi)
    scope = (r.q,r.a,r.lo,r.hi)
    checks = 0
    with TemporaryDirectory() as d:
        path = Path(d)/'ep.dpr1'
        assert run(binary,'init',path,scope,2,0,0)[:4] == ('INCOMPLETE',0,[],'BUDGET'); checks+=1
        empty = path.read_bytes()
        assert run(binary,'resume',path,scope,2,1,0,witnesses=0)[:4] == ('INCOMPLETE',0,[],'CERTIFICATE'); checks+=1
        assert path.read_bytes() == empty
        assert run(binary,'resume',path,scope,2,1,0)[:4] == ('INCOMPLETE',1,[n],'BUDGET'); checks+=1
        prefix = path.read_bytes()
        assert run(binary,'resume',path,scope,2,1,1)[:4] == ('INCOMPLETE',2,[n],'BUDGET'); checks+=1
        complete_prefix = path.read_bytes()
        assert run(binary,'resume',path,scope,1,0,2)[:4] == ('FOUND',2,[n],'NONE'); checks+=1
        assert path.read_bytes() == complete_prefix
        run(binary,'init',path,scope,2,1,0,fail=True); checks+=1
        run(binary,'resume',path,(r.q,1,r.lo,r.hi),2,1,0,fail=True); checks+=1
        run(binary,'resume',path,(r.q,r.a,r.lo,r.hi-1),2,1,0,fail=True); checks+=1
        path.write_bytes(prefix);run(binary,'resume',path,scope,2,1,2,fail=True); checks+=1
        assert path.read_bytes() == prefix
        path.write_bytes(complete_prefix[:-1]);run(binary,'resume',path,scope,2,1,0,fail=True); checks+=1
        path.write_bytes(complete_prefix); link=Path(d)/'link';link.symlink_to(path)
        run(binary,'resume',link,scope,2,1,0,fail=True);checks+=1
        short=Path(d)/'short'; shortscope=(2,1,n-2,n+2)
        assert run(binary,'init',short,shortscope,2,1,0)[:3] == ('INCOMPLETE',1,[n]);checks+=1
        assert run(binary,'resume',short,shortscope,2,1,1)[:3] == ('EXHAUSTED',2,[n]);checks+=1
        wide=8301034833169298227219;path2=Path(d)/'wide'
        assert run(binary,'init',path2,(1,0,wide-1,wide),1,1,0)[:3] == ('FOUND',1,[wide]);checks+=1
        strong=Path(d)/'strong';c=41*43
        assert run(binary,'init',strong,(1,0,c-1,c),1,1,0) == ('EXHAUSTED',1,[],'NONE',[3]);checks+=1
    with TemporaryDirectory() as d:
        path=Path(d)/'ep.dpj1'
        assert run(binary,'journal-init',path,scope,2,0,0)[:4] == ('INCOMPLETE',0,[],'BUDGET');checks+=1
        empty=path.read_bytes()
        assert run(binary,'journal-resume',path,scope,2,1,0,witnesses=0)[:4] == ('INCOMPLETE',0,[],'CERTIFICATE');checks+=1
        assert path.read_bytes()==empty
        assert run(binary,'journal-resume',path,scope,2,1,0)[:4] == ('INCOMPLETE',1,[n],'BUDGET');checks+=1
        prefix=path.read_bytes();assert prefix.startswith(empty)
        assert run(binary,'journal-resume',path,scope,2,1,1)[:4] == ('INCOMPLETE',2,[n],'BUDGET');checks+=1
        complete_prefix=path.read_bytes();assert complete_prefix.startswith(prefix)
        assert run(binary,'journal-resume',path,scope,1,0,2)[:4] == ('FOUND',2,[n],'NONE');checks+=1
        assert path.read_bytes()==complete_prefix
        run(binary,'journal-init',path,scope,2,1,0,fail=True);checks+=1
        run(binary,'journal-resume',path,(r.q,1,r.lo,r.hi),2,1,0,fail=True);checks+=1
        path.write_bytes(prefix);run(binary,'journal-resume',path,scope,2,1,2,fail=True);checks+=1
        assert path.read_bytes()==prefix
        path.write_bytes(complete_prefix[:-1]);run(binary,'journal-resume',path,scope,2,1,0,fail=True);checks+=1
        path.write_bytes(complete_prefix);link=Path(d)/'link';link.symlink_to(path)
        run(binary,'journal-resume',link,scope,2,1,0,fail=True);checks+=1
        short=Path(d)/'short';shortscope=(2,1,n-2,n+2)
        assert run(binary,'journal-init',short,shortscope,2,1,0)[:3] == ('INCOMPLETE',1,[n]);checks+=1
        assert run(binary,'journal-resume',short,shortscope,2,1,1)[:3] == ('EXHAUSTED',2,[n]);checks+=1
        wide=8301034833169298227219;path2=Path(d)/'wide'
        assert run(binary,'journal-init',path2,(1,0,wide-1,wide),1,1,0)[:3] == ('FOUND',1,[wide]);checks+=1
        strong=Path(d)/'strong';c=41*43
        assert run(binary,'journal-init',strong,(1,0,c-1,c),1,1,0) == ('EXHAUSTED',1,[],'NONE',[3]);checks+=1
    print(f'PASS processes={checks} EP_hi={r.hi} conditional_lower={r.count} certified_wide_bits=69,73 independent_DPR1_and_DPJ1_replay=1')


if __name__ == '__main__':
    main(sys.argv[1])
