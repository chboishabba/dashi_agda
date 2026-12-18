#pragma once
// Original native-coordinate receipt and canonical factor encoding.
// Shared by GMP and GPU candidate producers. Include after the original
// Triple/Z owner. Independent replay and immutable sealing remain external.
#include <ostream>
#include <limits>
#include <cstdint>
#include <cstdlib>
#include <string>
#include <stdexcept>
#include "pi_p0_certified_prefix_batch.hpp"
#include "pi_p0_factorized_endpoint.hpp"
namespace paper9_receipt {
static void require(bool b,const char* msg){if(!b)throw std::runtime_error(msg);}
static void writeU32(std::ostream& out,uint32_t x) {
 unsigned char bytes[4]={static_cast<unsigned char>(x>>24),static_cast<unsigned char>(x>>16),
                         static_cast<unsigned char>(x>>8),static_cast<unsigned char>(x)};
 out.write(reinterpret_cast<const char*>(bytes),4);
}
static void writeFactor(std::ostream& out,const Z& g) {
 require(g>0,"nonpositive compact factor");
 if(g==1){writeU32(out,0);return;}
 size_t bytes=(mpz_sizeinbase(g.get_mpz_t(),2)+7)/8,count=0;
 require(bytes<=std::numeric_limits<uint32_t>::max(),"compact factor too large");
 std::vector<unsigned char> buf(bytes);
 mpz_export(buf.data(),&count,1,1,1,0,g.get_mpz_t());
 require(count==bytes,"compact factor length mismatch");
 writeU32(out,static_cast<uint32_t>(count));
 out.write(reinterpret_cast<const char*>(buf.data()),count);
}
struct Window {
 Z lowN,lowD,highN,highD;
};
static Window window(const Triple& a,const Triple& b,const Z& r,const Z& scale) {
 require(a.q>0&&b.q>0&&a.t>0&&b.t>0&&scale>0,"invalid interval denominators");
 const Triple* lo=&a;const Triple* hi=&b;
 if(a.t*b.q>b.t*a.q)std::swap(lo,hi);
 return {Z(426880)*r*hi->q,scale*hi->t,
         Z(426880)*(r+1)*lo->q,scale*lo->t};
}

// Audit only: exact original unpeeled witnesses, including the sign and
// magnitude of both residuals (not merely a matching acceptance bit).
inline void auditEndpoint(const paper9_factorized_endpoint::Result& z,const Window& w,const Z& decimal,const Z& q){
 require(w.lowD>0&&w.highD>0&&w.lowN*w.highD<=w.highN*w.lowD,"audit corner order");
 Z x,lower=w.lowN*decimal;
 mpz_fdiv_q(x.get_mpz_t(),lower.get_mpz_t(),w.lowD.get_mpz_t());
 Z gap=(x+1)*w.lowD-lower,upper=(x+1)*w.highD-w.highN*decimal;
 if(z.upperTimesLeaf)upper*=q;
 require(x==z.floor&&gap==(z.lowerGap<<z.removedBits)&&upper==(z.upper<<z.removedBits),"factorized producer audit");
}

// Explicit representation selection; no implicit compression or downgrade.
static bool factorizedFormat(){
 const char* flag=std::getenv("PAPER9_RECEIPT_FORMAT");
 if(!flag||std::string(flag)=="expanded")return false;
 require(std::string(flag)=="factorized","unknown receipt format");
 return true;
}
static void writeReceipt(std::ostream& o,unsigned digits,unsigned n,unsigned bits,
                         const Triple& a,const Triple& b,const Z& r,const Z& scale,
                         const Window& w,const std::string& x) {
 if(factorizedFormat()){
  o<<"schema paper9-gmp-factorized-coordinate-v1\n";
  o<<"formal_status source_written_unaccepted\n";
  o<<"digits "<<digits<<"\ncutoff "<<n<<"\nroot_bits "<<bits<<"\n";
  o<<"sqrt "<<r<<"\nfloor "<<x<<"\nsha "<<paper9_prefix_batch::digest(x)<<"\n";
  return;
 }
 o<<"schema paper9-gmp-native-coordinate-v1\n";
 o<<"formal_status source_written_unaccepted\n";
 o<<"digits "<<digits<<"\ncutoff "<<n<<"\nroot_bits "<<bits<<"\n";
 o<<"prefix "<<a.p<<" "<<a.q<<" "<<a.t<<"\n";
 o<<"next_prefix "<<b.p<<" "<<b.q<<" "<<b.t<<"\n";
 o<<"sqrt "<<r<<" "<<scale<<"\n";
 o<<"low "<<w.lowN<<" "<<w.lowD<<"\n";
 o<<"high "<<w.highN<<" "<<w.highD<<"\n";
 o<<"floor "<<x<<"\nsha "<<paper9_prefix_batch::digest(x)<<"\n";
}

}
