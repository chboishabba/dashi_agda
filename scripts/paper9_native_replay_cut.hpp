#pragma once
// Same literal exact-cut witness as Paper9CompactTraceDecoderExact.
// This header is deliberately independent of the producer and GPU.
#include <gmpxx.h>
#include <cstddef>
#include <stdexcept>
namespace paper9_replay_cut {
using Z=mpz_class;
inline void need(bool ok,const char* what){if(!ok)throw std::runtime_error(what);}
inline void auditFactor(const unsigned char* bytes,size_t count,const Z& g){
 Z v=0;
 for(size_t i=0;i<count;++i){v<<=8;v+=bytes[i];}
 need(count?bytes[0]!=0&&v>1&&v==g:g==1,"literal factor audit");
}
inline void divide(Z& p,Z& q,const Z& g,bool audit){
 need(g>0&&mpz_divisible_p(p.get_mpz_t(),g.get_mpz_t())&&mpz_divisible_p(q.get_mpz_t(),g.get_mpz_t()),"inexact compact factor");
 if(!audit){mpz_divexact(p.get_mpz_t(),p.get_mpz_t(),g.get_mpz_t());mpz_divexact(q.get_mpz_t(),q.get_mpz_t(),g.get_mpz_t());return;}
 Z pp=p,qq=q,pr,qr,px,qx;
 mpz_tdiv_qr(px.get_mpz_t(),pr.get_mpz_t(),pp.get_mpz_t(),g.get_mpz_t());
 mpz_tdiv_qr(qx.get_mpz_t(),qr.get_mpz_t(),qq.get_mpz_t(),g.get_mpz_t());
 mpz_divexact(p.get_mpz_t(),p.get_mpz_t(),g.get_mpz_t());
 mpz_divexact(q.get_mpz_t(),q.get_mpz_t(),g.get_mpz_t());
 need(pr==0&&qr==0&&p==px&&q==qx&&g*p==pp&&g*q==qq,"signed cut reopening audit");
}
}
