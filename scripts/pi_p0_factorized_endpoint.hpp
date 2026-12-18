#pragma once
#include <gmpxx.h>
#include <algorithm>
#include <cstdlib>
#include <stdexcept>
#include <string>
#include <utility>
namespace paper9_factorized_endpoint {
using Z=mpz_class;
enum class Mode { legacy, factorized, audit };
inline Mode mode(bool compactReceipt){
 const char* flag=std::getenv("PAPER9_PRODUCER_ENDPOINT_MODE");
 if(!flag)return compactReceipt?Mode::factorized:Mode::legacy;
 const std::string s(flag);
 if(s=="legacy")return Mode::legacy;
 if(s=="factorized")return Mode::factorized;
 if(s=="audit")return Mode::audit;
 throw std::invalid_argument("unknown producer endpoint mode");
}
inline Z basis(const Z& five,const Z& Q){
 if(five<=0||Q<=0)throw std::invalid_argument("nonpositive endpoint basis");
 return 426880*five*Q;
}
struct Result {
 Z floor,lowerGap,upper;
 unsigned removedBits;
 bool upperTimesLeaf;
 bool admitted()const{return upper>0;}
};
// Base=426880*5^d*Q, T'=q*T+delta, delta=P*leaf.T. The caller
// owns the literal source and root witness. No expanded corner is used.
inline Result admit(const Z& base,const Z& T,const Z& q,const Z& delta,
                    const Z& r,unsigned digits,unsigned bits){
 if(base<=0||T<=0||q<=0||r<0)throw std::invalid_argument("factorized endpoint signs");
 Z adjacent=q*T+delta;
 if(adjacent<=0)throw std::invalid_argument("nonpositive adjacent sum");
 unsigned removed=std::min(digits,bits),shift=bits-removed;
 Z H=base<<(digits-removed),numerator=r*H;
 bool parentHigh=delta<0;
 if(!parentHigh)numerator*=q;
 const Z& highT=parentHigh?T:adjacent;
 // Peel every denominator power of two, retaining the exact low bits.
 // If N=(Nhi<<k)+Nlo and Nhi=x*odd+rem, then
 // D*x<=N<D*(x+1), and D*(x+1)-N=((odd-rem)<<k)-Nlo.
 mp_bitcnt_t v=mpz_scan1(highT.get_mpz_t(),0),k=v+shift;
 Z odd,hi,lo,x,rem;
 mpz_fdiv_q_2exp(odd.get_mpz_t(),highT.get_mpz_t(),v);
 mpz_fdiv_q_2exp(hi.get_mpz_t(),numerator.get_mpz_t(),k);
 mpz_fdiv_r_2exp(lo.get_mpz_t(),numerator.get_mpz_t(),k);
 mpz_fdiv_qr(x.get_mpz_t(),rem.get_mpz_t(),hi.get_mpz_t(),odd.get_mpz_t());
 Z gap=((odd-rem)<<k)-lo;
 if(x<0||rem<0||rem>=odd||gap<=0)throw std::logic_error("factorized quotient remainder");
 Z transport=((x+1)*delta)<<shift;
 // For a parent lower endpoint, transport its upper complement to
 // the adjacent series. Otherwise retain q times the parent upper
 // residual: q>0 preserves the strict sign without exact division.
 Z upper;
 if(parentHigh)upper=q*(gap-H)+transport;
 else upper=gap-q*H-transport;
 return {std::move(x),std::move(gap),std::move(upper),removed,!parentHigh};
}
}
