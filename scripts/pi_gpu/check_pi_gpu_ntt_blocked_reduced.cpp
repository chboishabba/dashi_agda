#include <gmpxx.h>
#include <array>
#include <cstdint>
#include <iostream>
#include <random>
#include <stdexcept>
#include <vector>
#include <algorithm>
using U=uint32_t;using Z=mpz_class;
static void need(bool b){if(!b)throw std::runtime_error("integer fibre mismatch");}
static U add(U a,U b,U& c){U r=a+b;c=r<a;return r;}
static Z readWords(const U* p,size_t n){Z z;mpz_import(z.get_mpz_t(),n,-1,sizeof(U),0,0,p);return z;}
#include "pi_gpu_ntt_blocked.hpp"
int main(){using namespace paper9_ntt;std::mt19937 rng(369);size_t blockedCount=0,blockedTiles=0,refused=0;
 for(U cap:{4u,16u,64u,256u})for(size_t n:{1,7,31,65})for(size_t m:{1,9,33,67}){
  std::vector<BlockOperand> inputs;
  for(unsigned mode=0;mode<3;++mode){
   W a(n),b(m);for(auto& v:a)v=mode==0?0u:mode==1?UINT32_MAX:U(rng());
   for(auto& v:b)v=mode==0?0u:mode==1?UINT32_MAX:U(rng());
   inputs.emplace_back(std::move(a),std::move(b));
  }
  BlockStats stats;auto out=blockedProducts(inputs,cap,7,[&](const auto& pairs){
   std::vector<W> res;for(const auto& p:pairs){need(shape(p.first,p.second).n<=cap);res.push_back(product(p.first,p.second));}
   return res;},stats);
  for(size_t i=0;i<out.size();++i){
   need(readWords(out[i].data(),out[i].size())==readWords(inputs[i].first.data(),n)*readWords(inputs[i].second.data(),m));++blockedCount;
  }
  blockedTiles+=stats.partials;
 }
 auto refuse=[&](auto f){try{f();}catch(const std::runtime_error&){++refused;return;}throw std::runtime_error("missing refusal");};
 size_t calls=0;BlockStats stats;
 refuse([&]{(void)blockedProducts({{{1},{2}},{{},{3}}},16,7,[&](const auto&){++calls;return std::vector<W>{};},stats);});need(!calls);
 refuse([&]{(void)blockedProducts({{{1},{2}}},16,7,[](const auto&){return std::vector<W>{};},stats);});
 refuse([&]{(void)blockedProducts({{{1},{2}}},16,7,[](const auto&){return std::vector<W>{{1}};},stats);});
 refuse([&]{W d{UINT32_MAX};addShifted(d,W{1},0);});
 std::cout<<"NTT_BLOCKED_CPU_PASS products="<<blockedCount<<" partials="<<blockedTiles<<" refusal="<<refused<<"\n";
}
