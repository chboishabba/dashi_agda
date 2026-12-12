from fractions import Fraction as Q
from check_ym_native_complex_strip_20261202 import coefficients


def derivative_row_bound(h, axis, order):
    row=[0]*45; col=[0]*45
    for (i,j,r),v in h.items():
        value=abs(v)*abs(r[axis])**order
        row[i]+=value; col[j]+=value
    return max(max(row),max(col))


def residual_inverse_error(a,b,n):
    # r_n(x) = T_n((a+b-2*x)/(b-a))/T_n((a+b)/(b-a)).
    # P_(n-1)=(1-r_n)/x is a rational polynomial, since r_n(0)=1.
    c=(a+b)/(b-a)
    old,cur=Q(1),c
    for _ in range(1,n): old,cur=cur,2*c*cur-old
    return 1/(a*cur)


def main():
    h=coefficients(); a,b=Q(1,48),Q(24); g=1/a
    h1=max(derivative_row_bound(h,k,1) for k in range(4))
    h2=max(derivative_row_bound(h,k,2) for k in range(4))
    print('H derivative row bounds:',h1,h2)
    for n in (64,128,256,512,768):
        delta=residual_inverse_error(a,b,n); p=g+delta
        # G_1=-G H_1 G; G_2=G H_1 G H_1 G-G H_2 G,
        # H_2 is the second Taylor coefficient, not the second derivative.
        err1=delta*(g+p)*h1
        err2=delta*(g*g+g*p+p*p)*h1*h1+delta*(g+p)*Q(h2,2)
        print(n, 'inverse, first jet, second jet errors:',*(float(x) for x in (delta,err1,err2)))
        if n==768: assert err2<Q(1,10**10)
    print('PASS exact rational inverse-jet majorants; no loop sign computed')

if __name__=='__main__': main()
