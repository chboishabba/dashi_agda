#pragma once
// Exact overlap-add on radix-2^32 limb blocks. Each partial product is
// dispatched through the existing bounded NTT; no CPU multiply fallback.
// Prior art: blocked polynomial/integer multiplication, overlap-add.
#include "pi_gpu_ntt_exact.hpp"
#include <utility>
namespace paper9_ntt {
using BlockOperand=std::pair<W,W>;
struct BlockShape {size_t a,b,na,nb,tiles;};
static BlockShape blockShape(size_t a,size_t b,U cap){
 need(cap>=4&&cap<=maxN&&(cap&(cap-1))==0&&a&&b);
 // Explicit host output / task bound. Not a device allocation claim.
 need(a<=size_t(1)<<24&&b<=size_t(1)<<24);
 size_t limit=cap/2;
 size_t x=a,y=b;
 if(a+b>limit){
  x=std::min(a,size_t(cap/4));y=std::min(b,limit-x);
  x=std::min(a,limit-y);
 }
 size_t na=1+(a-1)/x,nb=1+(b-1)/y;
 need(na<=size_t(1<<20)/nb);
 return {x,y,na,nb,na*nb};
}
static void addShifted(W& dst,const W& src,size_t off){
 need(off<=dst.size()&&src.size()<=dst.size()-off);
 uint64_t carry=0;size_t k=0;
 for(;k<src.size();++k){
  uint64_t v=uint64_t(dst[off+k])+src[k]+carry;
  dst[off+k]=U(v);carry=v>>32;
 }
 for(size_t i=off+k;carry&&i<dst.size();++i){
  uint64_t v=uint64_t(dst[i])+carry;dst[i]=U(v);carry=v>>32;
 }
 need(!carry);
}
struct BlockStats {size_t partials=0,batches=0;};
template<class Execute>
static std::vector<W> blockedProducts(const std::vector<BlockOperand>& in,U cap,size_t batchCap,
                                     Execute&& execute,BlockStats& stats){
 need(!in.empty()&&batchCap&&in.size()<=batchCap);
 std::vector<BlockShape> plans;size_t total=0,outputWords=0;
 for(const auto& xy:in){
  auto s=blockShape(xy.first.size(),xy.second.size(),cap);
  need(s.tiles<=size_t(1<<20)-total);total+=s.tiles;
  size_t words=xy.first.size()+xy.second.size();
  need(words<=size_t(1<<25)-outputWords);outputWords+=words;
  plans.push_back(s);
 }
 // Validate every input before any backend dispatch.
 std::vector<W> out;for(const auto& xy:in)out.emplace_back(xy.first.size()+xy.second.size(),0);
 struct Address{size_t product,offset,words;};
 std::vector<BlockOperand> pending;std::vector<Address> addresses;
 BlockStats local;
 auto flush=[&]{
  if(pending.empty())return;
  auto partial=execute(pending);need(partial.size()==pending.size());
  for(size_t i=0;i<partial.size();++i){
   auto q=addresses[i];need(partial[i].size()==q.words);
   addShifted(out[q.product],partial[i],q.offset);
  }
  local.partials+=pending.size();++local.batches;pending.clear();addresses.clear();
 };
 for(size_t i=0;i<in.size();++i){
  const auto& xy=in[i];const auto& s=plans[i];
  for(size_t a=0;a<xy.first.size();a+=s.a)for(size_t b=0;b<xy.second.size();b+=s.b){
   size_t ea=std::min(a+s.a,xy.first.size()),eb=std::min(b+s.b,xy.second.size());
   pending.emplace_back(W(xy.first.begin()+a,xy.first.begin()+ea),
                        W(xy.second.begin()+b,xy.second.begin()+eb));
   addresses.push_back({i,a+b,ea-a+eb-b});
   if(pending.size()==batchCap)flush();
  }
 }
 flush();need(local.partials==total);
 stats=local;return out;
}
}
