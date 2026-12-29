#pragma once
// Optional consumer of the original typed CFG builder and source boundary.
// No new source lowering; use existing indexed rule selection elsewhere.
#include "typed_cfg_fractran.hpp"
#include "source_owned_drain.hpp"
namespace dashi::fractran::source_drain {
struct Macro {
    G::State endpoint;
    std::size_t from;
    Nat clock=0;
    std::vector<wide::Segment> segments;
    bool halted=false;
    bool operator==(const Macro&)const=default;
};
class CompiledConsumer {
    const cfg::CompiledCFG c_;
    const Atlas atlas_;
public:
    CompiledConsumer(typed::Program p,std::size_t regs,std::size_t mem):
        c_(cfg::compile(std::move(p),regs,mem)),atlas_(fromCFG(c_)){}
    const cfg::CompiledCFG& compiled()const{return c_;}
    std::optional<Macro> step(const G::State& start,const Nat& cap)const{
        cfg::boundary(c_,start);if(cap<0)return std::nullopt;
        Macro m{start,start.pc,0,{},false};const auto& p=c_.rules;
        const auto range=c_.sourceRows.at(start.pc);
        if(c_.source[start.pc].op==typed::Op::halt){
            if(G::indexed(p,start).second)throw std::logic_error("source halt");
            m.halted=true;return m;
        }
        auto append=[&](const wide::Segment& w){
            if(w.word[0]<range.first||w.word[1]>=range.last)throw std::logic_error("source ordinal range");
            m.segments.push_back(w);
        };
        do{
            if(atlas_.contains(m.endpoint)){
                auto d=atlas_.run(m.endpoint,cap-m.clock);if(!d)return std::nullopt;
                for(const auto& w:d->segments)append(w);
                m.clock+=d->clock;m.endpoint=std::move(d->endpoint);
            }else{
                if(cap-m.clock<2)return std::nullopt;
                auto a=G::indexed(p,m.endpoint);if(!a.second)throw std::logic_error("private edge blocked");
                auto b=G::indexed(p,*a.second);
                if(!b.second||a.first%2||b.first!=a.first+1)throw std::logic_error("private pair mismatch");
                append({{a.first,b.first},1});m.clock+=2;m.endpoint=std::move(*b.second);
            }
        }while(m.endpoint.pc>=c_.source.size());
        cfg::boundary(c_,m.endpoint);return m;
    }
    bool verify(const G::State& start,const Macro& m)const{
        try{auto r=step(start,m.clock);return r&&*r==m;}
        catch(const std::exception&){return false;}
    }
    // Boundary readout uses the existing cfg observer. This is not a
    // literal Receipt/verification claim; the original ordinals live in segments.
    typed::State observe(const G::State& start,const Macro& m,const typed::State& previous)const{
        if(!verify(start,m)||previous.pc!=m.from||previous.status!=typed::Status::live||
           previous.fault!=typed::Fault::none||!previous.stack.empty()||
           previous.regs.size()!=c_.registers||previous.memory.size()!=c_.memory)
            throw std::invalid_argument("source boundary identity");
        for(std::size_t i=0;i<c_.registers;++i)if(previous.regs[i].digits()!=start.lanes[i])
            throw std::invalid_argument("source register mismatch");
        for(std::size_t i=0;i<c_.memory;++i)if(previous.memory[i].digits()!=start.lanes[c_.registers+i])
            throw std::invalid_argument("source memory mismatch");
        cfg::Receipt r;r.from=m.from;r.to=m.endpoint.pc;r.halted=m.halted;
        if(c_.source[m.from].op==typed::Op::add)r.wrap=cfg::readWord(m.endpoint.lanes[c_.wrap])!=0;
        if(c_.source[m.from].op==typed::Op::emit)r.effect=cfg::readWord(m.endpoint.lanes[c_.effect]);
        return cfg::observe(c_,m.endpoint,previous,r);
    }
};
} // namespace dashi::fractran::source_drain
