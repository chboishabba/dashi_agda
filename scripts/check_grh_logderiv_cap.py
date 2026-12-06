"""Upper bound on sum_p log(p)/(p^2-1), with integer outward rounding.
Not a Lean proof of the Euler product, series regrouping or tail integral.
"""
from math import isqrt

S = 10**24
N = 1 << 20


def ceildiv(a, b):
    return (a+b-1)//b


def log_ratio_upper(a, b):
    assert b <= a <= 2*b
    z = ceildiv((a-b)*S, a+b)
    # 0 <= exact z <= 1/3. Each recurrence rounds outward.
    z2 = ceildiv(z*z, S)
    term = z
    value = 0
    for j in range(16):
        value += ceildiv(2*term, 2*j+1)
        term = ceildiv(term*z2, S)
    # remainder <= 2*z^33/(33*(1-z^2)) <= z^33.
    return value + term


def main():
    log2 = log_ratio_upper(2, 1)
    sieve = bytearray(b'\x01')*(N+1)
    sieve[:2] = b'\x00\x00'
    for p in range(2, isqrt(N)+1):
        if sieve[p]:
            sieve[p*p:N+1:p] = b'\x00'*((N-p*p)//p+1)
    subtotal = 0
    count = 0
    for p in range(2, N+1):
        if not sieve[p]:
            continue
        k = p.bit_length()-1
        lp = k*log2 + log_ratio_upper(p, 1<<k)
        subtotal += ceildiv(lp, p*p-1)
        count += 1
    # For p>N, log(p)/(p^2-1) <= N^2/(N^2-1)*log(p)/p^2.
    # Majorize by all integers and integrate the decreasing function
    # log(t)/t^2 on [N,infinity). N=2^20, log N <=20*log2.
    tail = ceildiv((20*log2+S)*N, N*N-1)
    total = subtotal+tail
    assert total*1000 < 570*S
    print(f'PASS primes={count} scale={S} subtotal_upper={subtotal} tail_upper={tail} total_upper={total}')


if __name__ == '__main__':
    main()
