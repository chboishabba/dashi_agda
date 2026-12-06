#pragma once
// Width-unbounded count extension of graph_fractran_affine.hpp.
// The actual rule engine is supplied by the caller (native graph::scan).
// Exact integer arithmetic on valuations/counts, NOT on the FRACTRAN integer.
// Conway, original FRACDASH leap/cycles, DASHI affine transport.
#include <boost/multiprecision/cpp_int.hpp>
#include <array>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <stdexcept>
#include <utility>
#include <vector>
namespace dashi::fractran::wide {
using Nat=boost::multiprecision::cpp_int;
inline Nat value(const auto& c){
    Nat n=0;for(auto i=c.digits().rbegin();i!=c.digits().rend();++i)n=3*n+*i;
    return n;
}
template<class Counter> Counter counter(Nat n){
    if(n<0)throw std::invalid_argument("negative valuation");
    std::vector<std::int8_t> d;
    while(n!=0){
        auto t=(n%3).convert_to<int>();n/=3;
        if(t==2){t=-1;++n;}d.push_back(static_cast<std::int8_t>(t));
    }
    return Counter(std::move(d));
}
struct Segment {
    std::array<std::size_t,2> word{};
    Nat repeats=1;
    bool operator==(const Segment&)const=default;
};
// No earlier same-control rule. Exactly one consumed lane, arbitrary
// positive small multiplicity; distinct produced lanes. Unique empty
// return edge. These restrictions make the selected guard monotone.
template<class P,class S>
bool cycleShape(const P& p,const S& s,const Segment& w){
    if(w.word[0]>=p.rules.size()||w.word[1]>=p.rules.size())return false;
    const auto& a=p.rules[w.word[0]];const auto& b=p.rules[w.word[1]];
    if(a.source!=s.pc||a.target==a.source||b.source!=a.target||
       b.target!=a.source||!b.delta.empty())return false;
    std::vector<bool> seen(s.lanes.size());std::size_t consumes=0;
    for(auto d:a.delta){
        if(!d.count||d.lane>=seen.size()||seen[d.lane])return false;
        seen[d.lane]=true;if(d.consume)++consumes;
    }
    if(consumes!=1)return false;
    for(std::size_t i=0;i<p.rules.size();++i){
        if(i<w.word[0]&&p.rules[i].source==a.source)return false;
        if(i!=w.word[1]&&p.rules[i].source==b.source)return false;
    }
    return true;
}
template<class P,class S>
std::optional<S> translate(const P& p,const S& s,const Segment& w,const Nat& n){
    if(n<0||!cycleShape(p,s,w))return std::nullopt;
    S out=s;
    for(auto d:p.rules[w.word[0]].delta){
        Nat x=value(s.lanes[d.lane]),amount=n*d.count;
        if(d.consume)x-=amount;else x+=amount;
        if(x<0)return std::nullopt;
        using Counter=typename decltype(out.lanes)::value_type;
        out.lanes[d.lane]=counter<Counter>(std::move(x));
    }
    return out;
}
template<class P,class S,class Scan>
std::optional<S> play(const P& p,S s,const Segment& w,std::size_t k,Scan scan){
    if(k>2)return std::nullopt;
    for(std::size_t j=0;j<k;++j){
        auto e=scan(p,s);
        if(!e.second||e.first!=w.word[j])return std::nullopt;
        s=std::move(*e.second);
    }
    return s;
}
template<class P,class S,class Scan>
std::optional<S> certify(const P& p,const S& s,const Segment& w,Scan scan){
    if(w.repeats<=0)return std::nullopt;
    auto first=play(p,s,w,2,scan);if(!first)return std::nullopt;
    if(w.repeats==1)return first;
    if(!cycleShape(p,s,w))return std::nullopt;
    auto last=translate(p,s,w,w.repeats-1),end=translate(p,s,w,w.repeats);
    if(!last||!end)return std::nullopt;
    auto observed=play(p,*last,w,2,scan);
    if(!observed||*observed!=*end)return std::nullopt;
    return end;
}
template<class P,class S,class Scan>
std::optional<S> reopen(const P& p,const S& s,const Segment& w,const Nat& k,Scan scan){
    if(k<0||k>2*w.repeats||!certify(p,s,w,scan))return std::nullopt;
    if(w.repeats==1)return play(p,s,w,k.convert_to<std::size_t>(),scan);
    auto base=translate(p,s,w,k/2);
    return base?play(p,*base,w,(k%2).convert_to<std::size_t>(),scan):std::nullopt;
}
// Maximal productive repetitions of an admitted two-rule transfer.
template<class P,class S>
std::optional<Nat> count(const P& p,const S& s,const Segment& w){
    if(!cycleShape(p,s,w))return std::nullopt;
    for(auto d:p.rules[w.word[0]].delta)
        if(d.consume)return Nat(value(s.lanes[d.lane])/d.count);
    return std::nullopt;
}
} // namespace dashi::fractran::wide
