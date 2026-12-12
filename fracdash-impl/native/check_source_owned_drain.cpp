#include "source_owned_drain.hpp"
#include <iostream>
#include <chrono>
namespace G=dashi::fractran::graph;
namespace W=dashi::fractran::wide;
namespace D=dashi::fractran::source_drain;
using W::Nat;
using dashi::fractran::Counter;
static void need(bool b){if(!b)throw std::runtime_error("source drain mismatch");}
static G::State replay(const G::Compiled& p,G::State s,const D::Result& r){
    for(const auto& seg:r.segments){auto q=W::certify(p,s,seg,G::scan);need(bool(q));s=*q;}return s;
}
int main(){
    using K=G::Kind;auto p=G::compile({{K::input,0},{K::input,1},{K::add,0,1},{K::add,2,2}},2);
    auto inventory=G::extractPrivateDrains(p,0);D::Atlas atlas(p,inventory,0);need(atlas.size()==8);
    std::size_t cases=0,points=0,refused=0,transitions=0;
    for(const auto& d:inventory)for(unsigned n:{0u,1u,2u,7u,31u,255u}){
        G::State s{d.source,std::vector<Counter>(p.scratch+1)};
        for(std::size_t j=0;j<s.lanes.size();++j)s.lanes[j]=G::word(static_cast<unsigned>(j+3));
        s.lanes[d.effects.front().lane]=G::word(n);auto r=atlas.run(s,2*n+2);need(r&&r->repeats==n&&r->endpoint==replay(p,s,*r));
        need(!atlas.run(s,2*n+1)&&!atlas.point(s,2*n+3));refused+=2;
        G::State t=s;
        for(unsigned k=0;k<=2*n+2;++k){need(atlas.point(s,k)==t);++points;if(k==2*n+2)break;auto e=G::scan(p,t);need(e.second&&e.first==d.ordinal+(k<2*n?k%2:2+k%2));t=*e.second;++transitions;}
        need(t==r->endpoint);++cases;
    }
    // Original compiled emitter has two produced lanes on its first drain.
    // Width-unbounded counts and nonzero background lanes survive exactly.
    const auto& d=inventory.front();std::size_t huge=0;
    for(unsigned bits:{64u,256u,1024u,4096u}){
        Nat n=(Nat(1)<<bits)+7;G::State s{d.source,std::vector<Counter>(p.scratch+1)};s.lanes[d.effects.front().lane]=W::counter<Counter>(n);
        auto r=atlas.run(s,2*n+2);need(r&&r->endpoint==replay(p,s,*r));
        for(const Nat& k:std::vector<Nat>{0,1,n,n+1,2*n,2*n+1,2*n+2}){
            auto q=atlas.point(s,k);need(bool(q));if(k<=2*n)need(q==W::reopen(p,s,r->segments.front(),k,G::scan));
            if(k<2*n+2)need(G::scan(p,*q).second==atlas.point(s,k+1));
            ++huge;}
    }
    auto bad=inventory;bad.front().target=p.halt;
    try{D::Atlas x(p,bad,0);need(false);}catch(const std::invalid_argument&){++refused;}
    bad=inventory;bad.pop_back();try{D::Atlas x(p,bad,0);need(false);}catch(const std::invalid_argument&){++refused;}
    auto broken=p;broken.rules[0].delta.front().count=2;try{D::Atlas x(broken,inventory,0);need(false);}catch(const std::invalid_argument&){++refused;}
    // Non-unit threshold: retain remainder, including fallback exactly once.
    auto q=p;q.rules[d.ordinal].delta.front().count=3;auto inv=G::extractPrivateDrains(q,0);D::Atlas multi(q,inv,0);
    for(unsigned n=0;n<33;++n){G::State s{d.source,std::vector<Counter>(p.scratch+1)};s.lanes[d.effects.front().lane]=G::word(n);auto r=multi.run(s,100);need(r&&r->repeats==n/3&&W::value(r->endpoint.lanes[d.effects.front().lane])==n%3&&r->endpoint==replay(q,s,*r));}
    // Matched query cost, including original verifier for baseline and
    // cache construction measured separately; no full runtime claim.
    using Clock=std::chrono::steady_clock;std::vector<G::State> seeds;
    for(unsigned n=0;n<256;++n){G::State s{d.source,std::vector<Counter>(p.scratch+1)};s.lanes[d.effects.front().lane]=G::word(n);seeds.push_back(s);}
    auto start=Clock::now();D::Atlas built(p,inventory,0);auto build=Clock::now()-start;
    auto bench=[&](bool cached){std::array<long long,5> times{};for(auto& t:times){auto a=Clock::now();for(const auto& s:seeds){if(cached){auto r=built.run(s,514);need(bool(r));}else{W::Segment w{{d.ordinal,d.ordinal+1},1};auto n=W::count(p,s,w);need(bool(n));G::State end=s;if(*n){w.repeats=*n;auto x=W::certify(p,s,w,G::scan);need(bool(x));end=*x;}auto x=W::certify(p,end,{{d.ordinal+2,d.ordinal+3},1},G::scan);need(bool(x));}}t=std::chrono::duration_cast<std::chrono::nanoseconds>(Clock::now()-a).count();}std::sort(times.begin(),times.end());return times[2];};
    std::cout<<"drains="<<atlas.size()<<" seeds="<<cases<<" points="<<points<<" transitions="<<transitions<<" huge_points="<<huge<<" threshold_cases=33 refused="<<refused<<" build_ns="<<std::chrono::duration_cast<std::chrono::nanoseconds>(build).count()<<" baseline_ns="<<bench(false)<<" cached_ns="<<bench(true)<<'\n';
}
