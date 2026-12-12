#pragma once
#include <gmpxx.h>
#include <algorithm>
namespace paper9_replay_residual {
struct Residuals {mpz_class lower,upper,lowerDen;unsigned removedBits;};
// Q,T are the authenticated parent; q,delta give the literal adjacent
// Q'=q*Q, T'=q*T+delta. Caller has checked both positive views,
// root/scale and exact corners. Never assume bits>=digits.
inline Residuals shared(const mpz_class& Q,const mpz_class& T,const mpz_class& q,
 const mpz_class& delta,const mpz_class& r,const mpz_class& x,unsigned digits,unsigned bits){
 using Z=mpz_class;
 unsigned removed=std::min(digits,bits),shift=bits-removed;
 Z A;mpz_ui_pow_ui(A.get_mpz_t(),5,digits);A*=426880;A<<=digits-removed;
 Z H=A*Q,scaledT=T<<shift;
 Z E=H*r-((x*T)<<shift);
 Z U=scaledT-H-E;
 if(delta<0){
  return {std::move(E),q*U+(((x+1)*delta)<<shift),std::move(scaledT),removed};
 }
 return {q*E-((x*delta)<<shift),std::move(U),(q*T+delta)<<shift,removed};
}
inline bool admitted(const Residuals& v){return v.lower>=0&&v.lower<v.lowerDen&&v.upper>0;}
}
