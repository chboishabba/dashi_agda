#include "source_owned_cfg_drain.hpp"
#include <iostream>
#include <chrono>
namespace F=dashi::fractran;
namespace G=F::graph;namespace T=F::typed;namespace C=F::cfg;namespace D=F::source_drain;namespace W=F::wide;
using W::Nat;
static void need(bool b){if(!b)throw std::runtime_error("source CFG consumer mismatch");}
static T::Row row(T::Op op,std::size_t dst=0,std::size_t a=0,std::size_t b=0,unsigned literal=0,T::Edge yes={},T::Edge no={}){
    return {op,dst,a,b,literal,std::move(yes),std::move(no)};
}
static D::Macro oldWide(const C::CompiledCFG& c,G::State s,bool indexed=false){
    D::Macro m{s,s.pc,0,{},false};const auto& p=c.rules;
    auto scan=indexed?G::indexed:G::scan;auto e=scan(p,s);if(!e.second){m.halted=true;return m;}
    do{W::Segment w{{e.first,e.first+1},1};if(auto n=W::count(p,m.endpoint,w);n&&*n>0)w.repeats=*n;
        auto end=W::certify(p,m.endpoint,w,scan);need(bool(end));m.clock+=2*w.repeats;m.segments.push_back(w);m.endpoint=*end;
        if(m.endpoint.pc<c.source.size())break;
        e=scan(p,m.endpoint);need(bool(e.second));
    }while(true);return m;
}
static bool eq(const D::Macro& a,const D::Macro& b){return a.endpoint==b.endpoint&&a.from==b.from&&a.clock==b.clock&&a.segments==b.segments&&a.halted==b.halted;}
int main(){
    using enum T::Op;
    // Representative original typed CFG fixtures; not a captured Blaze BodyRef.
    T::Program loop{row(branchZero,0,0,0,0,{2,{}},{1,{}}),row(constant,0,0,0,0,{0,{}}),row(halt)};
    T::Program mix{row(add,2,0,1,0,{1,{}}),row(store,0,2,0,0,{2,{}}),row(load,1,0,0,0,{3,{}}),row(jump,0,0,0,0,{4,{{0,1},{1,0}}}),row(emit,0,0,0,0,{5,{}}),row(halt)};
    std::size_t runs=0,macros=0,refused=0,segments=0,literal=0,tampered=0;
    for(const auto& p:{loop,mix}){D::CompiledConsumer consumer(p,3,1);const auto& c=consumer.compiled();
        for(unsigned a:{0u,1u,7u,127u,255u})for(unsigned b:{0u,1u,42u,255u}){
            T::State t;t.regs={T::Word(a),T::Word(b),T::Word(9)};t.memory={T::Word(11)};auto s=C::seed(c,t);
            while(t.status==T::Status::live){auto r=consumer.step(s,100000);need(bool(r));auto orig=C::step(c,s,100000,true);need(bool(orig));
                auto [end,receipt]=*orig;need(r->endpoint==end&&r->clock==receipt.ordinals.size()&&r->halted==receipt.halted);
                need(eq(*r,oldWide(c,s))&&eq(*r,oldWide(c,s,true)));
                auto bad=*r;++bad.clock;need(!consumer.verify(s,bad));++tampered;
                if(!r->segments.empty()){bad=*r;++bad.segments.front().word[0];need(!consumer.verify(s,bad));++tampered;}std::vector<std::size_t> ord;
                for(const auto& w:r->segments)for(Nat n=0;n<w.repeats;++n)ord.insert(ord.end(),w.word.begin(),w.word.end());
                need(ord==receipt.ordinals);literal+=ord.size();segments+=r->segments.size();
                if(r->clock>0){need(!consumer.step(s,r->clock-1));++refused;}
                auto next=consumer.observe(s,*r,t);need(next==T::step(p,t)&&next==C::observe(c,end,t,receipt));
                s=end;t=next;++macros;
            }need(t.status==T::Status::halted);++runs;
        }
    }
    D::CompiledConsumer c(mix,3,1);std::vector<G::State> seeds;
    for(unsigned i=0;i<256;++i){T::State t;t.regs={T::Word(i),T::Word(255-i),T::Word(9)};t.memory={T::Word(11)};seeds.push_back(C::seed(c.compiled(),t));}
    for(const auto& s:seeds)need(eq(*c.step(s,100000),oldWide(c.compiled(),s)));
    using Clock=std::chrono::steady_clock;
    auto bench=[&](unsigned mode){std::array<long long,5> times{};for(auto& x:times){auto begin=Clock::now();for(const auto& s:seeds){if(mode==2)need(bool(c.step(s,100000)));else if(mode==3){auto r=c.step(s,100000);need(r&&c.verify(s,*r));}else need(oldWide(c.compiled(),s,mode==1).clock>0);}x=std::chrono::duration_cast<std::chrono::nanoseconds>(Clock::now()-begin).count();}std::sort(times.begin(),times.end());return times[2];};
    std::cout<<"runs="<<runs<<" macros="<<macros<<" literal="<<literal<<" segments="<<segments<<" refusals="<<refused<<" add_query_parity="<<seeds.size()<<" tampered="<<tampered<<" original_wide_ns="<<bench(0)<<" indexed_wide_ns="<<bench(1)<<" cached_ns="<<bench(2)<<" cached_verify_ns="<<bench(3)<<'\n';
}
