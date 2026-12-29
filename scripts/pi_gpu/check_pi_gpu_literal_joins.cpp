// Actual signed Chudnovsky source join referee, no software fallback.
// Reuse original GPU stage checks and original GMP source, not a new
// series or multiplication representation. Not a resident backend benchmark.
#define main paper9_vulkan_fibre_main
#include "vulkan_integer_fibre_referee.cpp"
#undef main
#define main paper9_original_gmp_main
#include "../check_pi_gmp_quotient_residual.cpp"
#undef main
#include "../pi_p0_valuation_midpoint.hpp"
#include "pi_resident_product.hpp"
#include <map>

namespace P9=paper9_valuation;
static Words magnitude(const Z& x){
 Z a=abs(x);Words result(std::max<size_t>(1,(mpz_sizeinbase(a.get_mpz_t(),2)+31)/32));
 size_t written=0;mpz_export(result.data(),&written,-1,sizeof(U),0,0,a.get_mpz_t());
 need(written<=result.size());return result;
}
static Z signedProduct(Host& h,const std::array<const char*,6>& spv,ResidentProduct& resident,const Z& a,const Z& b,size_t& partials){
 Z result=deviceProductWords(h,spv,magnitude(a),magnitude(b),partials);
 auto gpu=resident.run(magnitude(a),magnitude(b));need(gpu.value==result);
 if((a<0)!=(b<0))result=-result;
 need(result==a*b);return result;
}
static P9::LedgerCut deviceCut(Host& h,const char* shader,const P9::Node& l,const P9::Node& r){
 std::map<U,V> support;
 auto fill=[&](const P9::Factors& f,unsigned j){for(auto v:f){need(v.p>1&&v.e>0&&support[v.p][j]==0);support[v.p][j]=v.e;}};
 fill(l.p,0);fill(l.q,1);fill(r.p,2);fill(r.q,3);
 if(support.empty())return {};
 need(support.size()<=UINT32_MAX/4);Words words;words.reserve(support.size()*4);
 for(auto& e:support)words.insert(words.end(),e.second.begin(),e.second.end());
 U n=static_cast<U>(support.size());
 auto out=Job(h).run(shader,{words},words.size(),{n},(n+255)/256,1,256);
 P9::LedgerCut cut;size_t i=0;
 for(auto& e:support){
  auto expect=valuation(e.second);need(expect[3]==0&&std::equal(expect.begin(),expect.end(),out.begin()+4*i));
  P9::addFactor(cut.g,e.first,out[4*i]);P9::addFactor(cut.p,e.first,out[4*i+1]);P9::addFactor(cut.q,e.first,out[4*i+2]);++i;
 }
 auto ref=P9::ledgerJoin(l.p,l.q,r.p,r.q);
 auto same=[](const P9::Factors& a,const P9::Factors& b){return a.size()==b.size()&&std::equal(a.begin(),a.end(),b.begin(),[](auto x,auto y){return x.p==y.p&&x.e==y.e;});};
 need(same(cut.g,ref.g)&&same(cut.p,ref.p)&&same(cut.q,ref.q));return cut;
}
// Each join keeps its own prime-key chart, even where adjacent joins
// share a prime. Concatenate rows for one hardware dispatch and recover
// cuts by the ordered per-join boundaries. The original deviceCut above
// remains the independent single-join device referee.
template<class Dispatch>
static std::vector<P9::LedgerCut> batchDeviceCuts(Host&,const char*,
 const std::vector<std::pair<const P9::Node*,const P9::Node*>>& joins,size_t& submissions,Dispatch&& dispatch){
 need(!joins.empty());
 struct KeyRow {U prime;V exponents;};
 std::vector<KeyRow> rows;std::vector<size_t> ends;Words input;
 for(const auto& lr:joins){
  need(lr.first&&lr.second);
  std::map<U,V> support;
  auto fill=[&](const P9::Factors& f,unsigned j){
   for(auto v:f){need(v.p>1&&v.e>0&&support[v.p][j]==0);support[v.p][j]=v.e;}
  };
  fill(lr.first->p,0);fill(lr.first->q,1);fill(lr.second->p,2);fill(lr.second->q,3);
  for(const auto& e:support){rows.push_back({e.first,e.second});input.insert(input.end(),e.second.begin(),e.second.end());}
  ends.push_back(rows.size());
 }
 std::vector<P9::LedgerCut> cuts(joins.size());Words output;
 if(!rows.empty()){
  need(rows.size()<=UINT32_MAX/4);
  output=dispatch(input);++submissions;
  need(output.size()==input.size());
 }
 size_t first=0;
 auto same=[](const P9::Factors& a,const P9::Factors& b){return a.size()==b.size()&&std::equal(a.begin(),a.end(),b.begin(),[](auto x,auto y){return x.p==y.p&&x.e==y.e;});};
 for(size_t j=0;j<joins.size();++j){
  auto& cut=cuts[j];
  for(size_t i=first;i<ends[j];++i){
   auto expect=valuation(rows[i].exponents);
   need(expect[3]==0&&std::equal(expect.begin(),expect.end(),output.begin()+4*i));
   P9::addFactor(cut.g,rows[i].prime,output[4*i]);
   P9::addFactor(cut.p,rows[i].prime,output[4*i+1]);
   P9::addFactor(cut.q,rows[i].prime,output[4*i+2]);
  }
  const auto& l=*joins[j].first;const auto& r=*joins[j].second;
  auto ref=P9::ledgerJoin(l.p,l.q,r.p,r.q);
  need(same(cut.g,ref.g)&&same(cut.p,ref.p)&&same(cut.q,ref.q));first=ends[j];
 }
 need(first==rows.size());return cuts;
}
static std::vector<P9::LedgerCut> batchDeviceCuts(Host& h,const char* shader,
 const std::vector<std::pair<const P9::Node*,const P9::Node*>>& joins,size_t& submissions){
 return batchDeviceCuts(h,shader,joins,submissions,[&](const Words& input){
  U n=static_cast<U>(input.size()/4);
  return Job(h).run(shader,{input},input.size(),{n},(n+255)/256,1,256);
 });
}
#ifndef PAPER9_LITERAL_NO_MAIN
int main(int argc,char** argv){try{
 if(argc!=8){std::cerr<<"usage: literal_join valuation.spv limb.spv reduce.spv init.spv scan.spv emit.spv device_index\n";return 2;}
 std::array<const char*,6> spv{argv[1],argv[2],argv[3],argv[4],argv[5],argv[6]};
 Host h(std::stoul(argv[7]));ResidentProduct resident(h,spv);P9::Atlas atlas(6*65);size_t partials=0,joins=0;
 // Distinct signs, odd splits, literal nonzero and zero-origin intervals.
 for(auto span:std::array<std::pair<unsigned,unsigned>,4>{{{0,2},{0,17},{3,19},{0,65}}}){
  unsigned a=span.first,b=span.second,m=a+(b-a)/2;
  auto l=P9::walk(a,m,&atlas,1,true),r=P9::walk(m,b,&atlas,1,true);
  auto cut=deviceCut(h,spv[0],l,r);
  Z g=P9::product(cut.g,0,cut.g.size()),lp=l.x.p,rq=r.x.q;
  P9::divide(lp,g);P9::divide(rq,g);
  // All four actual ordered merge multiplications are device-produced.
  // Exact division, sign and final signed addition stay on the host.
  Z p=signedProduct(h,spv,resident,lp,r.x.p,partials),q=signedProduct(h,spv,resident,l.x.q,rq,partials);
  Z t=signedProduct(h,spv,resident,l.x.t,rq,partials)+signedProduct(h,spv,resident,lp,r.x.t,partials);
  auto ref=split(a,b,2);
  need(p==ref.p&&q==ref.q&&t==ref.t);
  need(abs(p)==P9::product(cut.p,0,cut.p.size())&&q==P9::product(cut.q,0,cut.q.size()));
  ++joins;std::cout<<"GPU_LITERAL_JOIN index="<<joins<<" interval="<<a<<":"<<b<<" factor_bits="<<mpz_sizeinbase(g.get_mpz_t(),2)<<" exact=1\n"<<std::flush;
 }
 std::cout<<"GPU_LITERAL_RESIDENT_PASS joins="<<joins<<" products="<<4*joins<<" partial_checks="<<partials<<"\n";
 return 0;
}catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}}

#endif
