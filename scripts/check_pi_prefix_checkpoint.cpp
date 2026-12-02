// Exact native checkpoint controls; original GMP source, not mock arithmetic.
#define main original_pi_main
#include "check_pi_gmp_quotient_residual.cpp"
#undef main
#include "pi_p0_prefix_checkpoint.hpp"
#include <cstring>
namespace V=paper9_valuation;
using CP=V::PrefixCheckpoint;
static void need(bool x){if(!x)throw runtime_error("checkpoint referee");}
static std::string encode(const V::StableForest& f){std::ostringstream out(std::ios::binary);CP::write(out,f);return out.str();}
static void restore(const std::string& bytes,V::StableForest& f,unsigned limit=1000000){std::istringstream in(bytes,std::ios::binary);CP::restore(in,f,bytes.size(),limit);}
int main(){try{
 static constexpr size_t budget=16*1024*1024;
 size_t exact=0,reused=0,refusals=0;double replayMs=0,coldMs=0;
 for(unsigned n:{257u,513u,7144u,71430u}){
  V::StableForest old(budget);old.request(n/2,true,4);auto x=old.request(n,true,4);auto bytes=encode(old);
  V::StableForest reopened(budget);auto t=Clock::now();restore(bytes,reopened);replayMs+=elapsed(t);
  need(encode(reopened)==bytes&&CP::same(x.value->x,reopened.last.value->x));++exact;
  for(unsigned d:{n,n+17,n/2,2*n}){
   auto r=reopened.request(d,true,4);reused+=reopened.stats.reused;t=Clock::now();auto oracle=split(0,d,2);coldMs+=elapsed(t);need(CP::same(r.value->x,oracle));++exact;
  }
  auto refuse=[&](std::string b,size_t cap=16*1024*1024,unsigned limit=1000000){
   V::StableForest f(cap);bool fail=false;try{restore(b,f,limit);}catch(const std::runtime_error&){fail=true;}
   need(fail&&!f.last.value&&f.cache.empty());++refusals;
  };
  refuse(bytes.substr(0,bytes.size()-1));refuse(bytes+"x");auto bad=bytes;bad[4]^=1;refuse(bad);
  bad=bytes;bad.back()=bad.back()=='1'?'2':'1';refuse(bad);refuse(bytes,0);refuse(bytes,budget,n-1);
  // Corrupt root plan interval without changing schema or lengths.
  bad=bytes;bad[4+std::strlen(CP::schema)+4+3]^=1;refuse(bad);
  std::cout<<"CHECKPOINT stage="<<n<<" bytes="<<bytes.size()<<" exact="<<exact<<" refusals="<<refusals<<"\n"<<std::flush;
 }
 std::cout<<"PASS exact="<<exact<<" refusals="<<refusals<<" reused="<<reused<<" restore_ms="<<replayMs<<" oracle_ms="<<coldMs<<"\n";return 0;
}catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}}
