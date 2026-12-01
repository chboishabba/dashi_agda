#pragma once
// Exact consumer of the original positive P/Q/T corners. Reuses COMP5j
// power-of-five dyadic quotient and actual factorial binary valuation.
// No approximate quotient or replacement receipt.
#include <cstdint>
#include <limits>
namespace paper9_peeled {
static unsigned popcount(unsigned n){unsigned s=0;while(n){s+=n&1u;n>>=1;}return s;}
static uint64_t expected(unsigned n){
 if(!n)throw std::runtime_error("zero cutoff");
 return 18ull*(n-1)-3ull*popcount(n-1);
}
struct Corner {
 Z q,t;uint64_t e;
 explicit Corner(const Triple& x,unsigned n){
  if(x.q<=0||x.t<=0)throw std::runtime_error("nonpositive peeled corner");
  auto vq=mpz_scan1(x.q.get_mpz_t(),0),vt=mpz_scan1(x.t.get_mpz_t(),0);
  e=expected(n);
  if(vq<vt||vq-vt!=e)throw std::runtime_error("factorial denominator valuation mismatch");
  mpz_fdiv_q_2exp(q.get_mpz_t(),x.q.get_mpz_t(),vq);
  mpz_fdiv_q_2exp(t.get_mpz_t(),x.t.get_mpz_t(),vt);
 }
 Z numerator(const Z& root,const Z& five,unsigned bits,unsigned digits)const{
  Z z=Z(426880)*root*five*q;
  const int64_t shift=int64_t(bits)-int64_t(digits)-int64_t(e);
  if(shift>=0)mpz_fdiv_q_2exp(z.get_mpz_t(),z.get_mpz_t(),static_cast<mp_bitcnt_t>(shift));
  else mpz_mul_2exp(z.get_mpz_t(),z.get_mpz_t(),static_cast<mp_bitcnt_t>(-shift));
  return z;
 }
 Z bucket(const Z& root,const Z& five,unsigned bits,unsigned digits)const{
  return floor_div(numerator(root,five,bits,digits),t);
 }
 bool belowSuccessor(const Z& root,const Z& five,unsigned bits,unsigned digits,const Z& x)const{
  // floor(positive real numerator / 2^shift) < integer bound iff
  // the original unrounded numerator is strictly below that bound.
  return numerator(root,five,bits,digits)<(x+1)*t;
 }
};
struct Pair {
 Corner a,b;bool aHigh;
 Pair(const Triple& x,const Triple& y,unsigned n):a(x,n),b(y,n+1),aHigh((n&1u)!=0){
  if(x.p==0||y.p==0||(x.p>0)!=aHigh||(y.p>0)==aHigh)
   throw std::runtime_error("signed adjacent source cone");
 }
 const Corner& high()const{return aHigh?a:b;}
 const Corner& low()const{return aHigh?b:a;}
};
}
