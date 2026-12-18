#pragma once
// Fixed finite two-valuation stack primitives using the EXISTING graph rule
// schema and first-applicable scan. Fresh staged tags prevent cancellation.
// S=1 is empty, S->3S+d pushes ordinary ternary digit d (trit+1).
// No dynamic prime atlas, no materialization of p^S on the accelerated path.
// Conway FRACTRAN; classical radix stacks; DASHI/FRACDASH affine weld.
#include "wide_affine_transfer.hpp"
#include <algorithm>
namespace dashi::fractran::finite_stack {
using wide::Nat;
inline constexpr std::size_t push0=0,push1=1,push2=2,pop=3,done=4,
    digit0=5,digit1=6,digit2=7,underflow=8;
inline bool terminal(std::size_t q){return q>=done&&q<=underflow;}
inline bool canonical(Nat n){while(n>=3)n/=3;return n==1;}
template<class Compiled> Compiled compile(){
    Compiled p;p.controls=9;p.scratch=1;p.halt=done;
    using Delta=typename decltype(p.rules)::value_type;
    using D=typename decltype(Delta::delta)::value_type;
    auto fresh=[&](){return p.controls++;};
    auto pair=[&](std::size_t q,std::size_t t,std::vector<D> d={},std::vector<D> e={}){
        auto mid=fresh();p.rules.push_back({q,mid,std::move(d)});
        p.rules.push_back({mid,t,std::move(e)});
    };
    auto transfer=[&](std::size_t q,std::size_t t,std::size_t from,unsigned take,
                      std::size_t to,unsigned give){
        pair(q,q,{{from,take,true},{to,give,false}});
        pair(q,t);
    };
    for(unsigned d=0;d<3;++d){
        auto restore=fresh(),finish=fresh();
        transfer(d,restore,0,1,1,3);
        transfer(restore,finish,1,1,0,1);
        if(d)pair(finish,done,{{0,d,false}});else pair(finish,done);
    }
    auto divide=fresh(),residue=fresh();
    // Empty stack refuses without consuming the sentinel. All leading-two
    // ordinary ternary words are rejected at the source boundary.
    pair(pop,divide,{{0,3,true}},{{0,3,false}});
    pair(pop,underflow);
    transfer(divide,residue,0,3,1,1);
    for(unsigned d=3;d-->0;){
        auto restore=fresh();
        if(d)pair(residue,restore,{{0,d,true}});else pair(residue,restore);
        transfer(restore,digit0+d,1,1,0,1);
    }
    p.index.resize(p.controls);
    for(std::size_t i=0;i<p.rules.size();++i)p.index[p.rules[i].source].push_back(i);
    return p;
}
template<class State> State seed(std::size_t op,const Nat& n){
    if(op>pop||!canonical(n))throw std::invalid_argument("noncanonical stack entry");
    State s;s.pc=op;s.lanes.resize(2);
    using Counter=typename decltype(s.lanes)::value_type;
    s.lanes[0]=wide::counter<Counter>(n);return s;
}
template<class State> struct History{
    State initial,endpoint;
    std::vector<wide::Segment> segments;
    Nat clock=0;
};
template<class P,class S,class Scan>
History<S> run(const P& p,const S& initial,Scan scan){
    if(initial.lanes.size()!=2||initial.pc>pop||
       !canonical(wide::value(initial.lanes[0]))||
       !initial.lanes[1].empty())throw std::invalid_argument("stack boundary");
    History<S> h{initial,initial,{},0};
    while(!terminal(h.endpoint.pc)){
        if(h.segments.size()>=16)throw std::logic_error("stack macro shape");
        auto e=scan(p,h.endpoint);
        if(!e.second||e.first+1>=p.rules.size())throw std::logic_error("stack selection");
        wide::Segment w{{e.first,e.first+1},1};
        if(auto n=wide::count(p,h.endpoint,w);n&&*n>0)w.repeats=*n;
        auto end=wide::certify(p,h.endpoint,w,scan);
        if(!end)throw std::logic_error("stack affine certificate");
        h.clock+=2*w.repeats;h.segments.push_back(std::move(w));h.endpoint=std::move(*end);
    }
    if(scan(p,h.endpoint).second||!h.endpoint.lanes[1].empty())
        throw std::logic_error("stack terminal");
    return h;
}
template<class P,class S,class Scan>
bool verify(const P& p,const History<S>& h,Scan scan){
    if(h.segments.size()>16||h.clock<0)return false;
    try{
        const auto expected=run(p,h.initial,scan);
        return expected.endpoint==h.endpoint&&expected.clock==h.clock&&expected.segments==h.segments;
    }catch(const std::exception&){return false;}
}
template<class P,class S,class Scan>
std::optional<S> point(const P& p,const History<S>& h,Nat k,Scan scan){
    if(k<0||k>h.clock||!verify(p,h,scan))return std::nullopt;
    auto s=h.initial;
    for(const auto& w:h.segments){
        if(k<=2*w.repeats)return wide::reopen(p,s,w,k,scan);
        k-=2*w.repeats;auto end=wide::certify(p,s,w,scan);
        if(!end)return std::nullopt;
        s=std::move(*end);
    }
    return k==0?std::optional<S>(s):std::nullopt;
}
} // namespace dashi::fractran::finite_stack
