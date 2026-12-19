"""Independent small Machin interval check for the fused decimal floor."""
from hashlib import sha256
from pathlib import Path
from subprocess import check_output, check_call
from tempfile import TemporaryDirectory


def atan_bounds(q, scale):
    low = high = 0
    power = q
    sign = 1
    i = 0
    while True:
        den = (2*i+1)*power
        x = scale//den
        if not x:
            return low-1, high+1
        low += sign*x - (sign<0)
        high += sign*x + (sign>0)
        i += 1
        power *= q*q
        sign = -sign


def oracle(d):
    guard = 10**16
    scale = guard*10**d
    a,b = atan_bounds(5,scale)
    c,e = atan_bounds(239,scale)
    lo,hi = (16*a-4*e)//guard, (16*b-4*c)//guard
    if lo != hi:
        raise ArithmeticError('unresolved Machin enclosure')
    return sha256(str(lo).encode()).hexdigest()


if __name__ == '__main__':
    src = Path(__file__).resolve().with_name('pi_fused_floor.cpp')
    with TemporaryDirectory() as tmp:
        exe = Path(tmp)/'fused'
        flags = ['-lgmpxx','-lgmp','-lcrypto','-o',exe]
        check_call(['g++','-O3','-std=c++17',src,*flags])
        cases = list(range(1,101))+[251,500,1000,2000,4000]
        for d in cases:
            result = check_output([exe,str(d)],text=True).strip()
            if result.split('hash=')[-1] != oracle(d):
                raise ArithmeticError(d)
        # A single partial term cannot decide 100 places, even with ample root guard.
        harness = Path(tmp)/'test.cpp'
        harness.write_text('#define main fused_cli\n#include "pi_fused_floor.cpp"\n'
                           '#undef main\nint main(){ Z y; return attempt(100,1,128,y) ? 1 : 0; }\n')
        check_call(['g++','-O3','-std=c++17','-I',src.parent,harness,*flags])
        check_call([exe])
        print(len(cases),'Machin enclosures agreed, under-resolved floor refused')
