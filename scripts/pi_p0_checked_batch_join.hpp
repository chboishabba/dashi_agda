#pragma once
// Exact ordered signed join, independent GMP admission; no fallback.
#include "pi_p0_stable_prefix_forest.hpp"
#include <array>
namespace paper9_valuation {
using WordVector=std::vector<uint32_t>;
using WordProduct=std::pair<WordVector,WordVector>;
static WordVector magnitudeWords(const Z& x){
 Z a=abs(x);WordVector out(std::max<size_t>(1,(mpz_sizeinbase(a.get_mpz_t(),2)+31)/32));
 size_t written=0;mpz_export(out.data(),&written,-1,sizeof(uint32_t),0,0,a.get_mpz_t());
 if(written>out.size())throw std::logic_error("word export");
 return out;
}
static Z importWords(const WordVector& w){
 if(w.empty())throw std::logic_error("empty product words");
 Z z;mpz_import(z.get_mpz_t(),w.size(),-1,sizeof(uint32_t),0,0,w.data());return z;
}
struct CheckedJoinResult {std::vector<Node> nodes;std::vector<Z> factors;};
template<class Multiply>
static CheckedJoinResult checkedJoinBatch(const std::vector<StableForest::JoinOperands>& children,
 std::vector<LedgerCut> cuts,Multiply&& multiply,bool exhaustive=true){
 if(children.empty()||cuts.size()!=children.size())throw std::logic_error("join batch arity");
 using Pair=std::pair<Z,Z>;
 std::vector<std::array<Pair,4>> signedOps;std::vector<WordProduct> words;
 CheckedJoinResult result;
 for(size_t j=0;j<children.size();++j){
  const auto& l=*children[j].first;const auto& r=*children[j].second;
  auto& cut=cuts[j];Z g=product(cut.g,0,cut.g.size()),lp=l.x.p,rq=r.x.q,oracle;
  mpz_gcd(oracle.get_mpz_t(),lp.get_mpz_t(),rq.get_mpz_t());
  if(g!=oracle)throw std::logic_error("batch cut mismatch");
  divide(lp,g);divide(rq,g);result.factors.push_back(g);
  signedOps.push_back({{{lp,r.x.p},{l.x.q,rq},{l.x.t,rq},{lp,r.x.t}}});
  for(const auto& xy:signedOps.back())words.emplace_back(magnitudeWords(xy.first),magnitudeWords(xy.second));
 }
 auto out=multiply(words);
 if(out.size()!=words.size())throw std::logic_error("product batch arity");
 for(size_t j=0;j<children.size();++j){
  std::array<Z,4> z;
  for(size_t i=0;i<4;++i){
   const auto& xy=signedOps[j][i];z[i]=importWords(out[4*j+i]);
   if((xy.first<0)!=(xy.second<0))z[i]=-z[i];
   if(exhaustive&&z[i]!=xy.first*xy.second)throw std::logic_error("batch signed product mismatch");
  }
  auto& cut=cuts[j];
  if(z[1]<=0)throw std::logic_error("batch nonpositive denominator");
  if(exhaustive&&(abs(z[0])!=product(cut.p,0,cut.p.size())||z[1]!=product(cut.q,0,cut.q.size())))
   throw std::logic_error("batch residual ledger mismatch");
  result.nodes.push_back({{std::move(z[0]),std::move(z[1]),z[2]+z[3]},std::move(cut.p),std::move(cut.q)});
 }
 return result;
}
static std::vector<LedgerCut> hostCuts(const std::vector<StableForest::JoinOperands>& children){
 std::vector<LedgerCut> cuts;cuts.reserve(children.size());
 for(const auto& xy:children)cuts.push_back(ledgerJoin(xy.first->p,xy.first->q,xy.second->p,xy.second->q));
 return cuts;
}
}
