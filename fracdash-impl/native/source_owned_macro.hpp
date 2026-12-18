#pragma once
// Retain the source-owned drain certificate across compatible macro scopes.
// Conway FRACTRAN; DASHI original wide::Segment and uniform drain owners.
#include "source_owned_drain.hpp"
namespace dashi::fractran::source_drain {
struct Produced {
    std::size_t from;
    G::State endpoint;
    std::vector<wide::Segment> segments;
    Nat clock=0;
    bool halted=false;
    std::optional<G::State> point;
};
class MacroPlan {
    const Atlas atlas_;
    const std::size_t sourceCount_;
    const std::vector<bool> stops_,safe_;
    static auto stops(const G::Compiled& p,std::size_t sources,const std::vector<std::size_t>& traps){
        if(sources>p.controls)throw std::invalid_argument("source extent");
        std::vector<bool> v(p.controls);for(std::size_t i=0;i<sources;++i)v[i]=true;
        for(auto q:traps){if(q==std::numeric_limits<std::size_t>::max())continue;
            if(q>=p.controls)throw std::invalid_argument("trap extent");
            v[q]=true;}
        return v;
    }
    static auto safe(const G::Compiled& p,const std::vector<G::DrainSpec>& ds,const std::vector<bool>& stop){
        std::vector<bool> v(p.controls);
        for(const auto& d:ds){
            // Never contract across a source/trap boundary. Even a valid
            // local drain need not be a valid whole-macro contraction.
            v[d.source]=!stop[d.source]&&!stop[p.rules[d.ordinal].target]&&!stop[p.rules[d.ordinal+2].target];
        }return v;
    }
public:
    MacroPlan(const G::Compiled& p,const std::vector<G::DrainSpec>& ds,std::size_t reserved,
              std::size_t sources,const std::vector<std::size_t>& traps={}):
        atlas_(p,ds,reserved),sourceCount_(sources),stops_(stops(atlas_.program(),sources,traps)),
        safe_(safe(atlas_.program(),ds,stops_)){}
    // The actual Layout is immutable for the lifetime of the Session. Its
    // source/trap boundary checks and independent source oracle stay there.
    template<class Layout> explicit MacroPlan(const Layout& l):
        MacroPlan(l.base.rules,l.drainRequests,l.base.source.size(),l.source.size(),l.trapPc){}
    std::optional<Produced> run(const G::State& start,const Nat& cap,bool haltOp,
                                const std::optional<Nat>& query=std::nullopt,
                                std::size_t limit=1000000)const{
        const auto& p=atlas_.program();
        if(start.pc>=sourceCount_||start.lanes.size()!=p.scratch+1||cap<0||(query&&(*query<0||*query>cap)))
            throw std::invalid_argument("macro ingress");
        Produced m{start.pc,start,{},0,false,std::nullopt};
        if(query&&*query==0)m.point=start;
        do{
            if(safe_.at(m.endpoint.pc)){
                auto d=atlas_.run(m.endpoint,cap-m.clock);if(!d)return std::nullopt;
                if(d->segments.size()>limit-m.segments.size())throw std::length_error("macro segments");
                if(query&&!m.point&&*query<=m.clock+d->clock){
                    m.point=atlas_.point(m.endpoint,*query-m.clock);
                    if(!m.point)throw std::logic_error("drain point");}
                m.segments.insert(m.segments.end(),d->segments.begin(),d->segments.end());
                m.clock+=d->clock;m.endpoint=std::move(d->endpoint);
            }else{
                auto e=G::scan(p,m.endpoint);
                if(!e.second){if(m.segments.empty()&&haltOp){m.halted=true;return m;}
                    throw std::logic_error("unexpected source dead end");}
                if(m.segments.size()>=limit||e.first+1>=p.rules.size())throw std::length_error("macro rule");
                wide::Segment w{{e.first,e.first+1},1};
                // Preserve the original fallback even for any productive
                // pair not covered by this atlas. No new selection policy.
                if(auto n=wide::count(p,m.endpoint,w);n&&*n>0)w.repeats=*n;
                Nat cost=2*w.repeats;if(cost>cap-m.clock)return std::nullopt;
                auto end=wide::certify(p,m.endpoint,w,G::scan);
                if(!end)throw std::logic_error("macro certificate");
                if(query&&!m.point&&*query<=m.clock+cost){
                    m.point=wide::reopen(p,m.endpoint,w,*query-m.clock,G::scan);
                    if(!m.point)throw std::logic_error("fallback point");}
                m.clock+=cost;m.segments.push_back(std::move(w));m.endpoint=std::move(*end);
            }
        }while(!stops_.at(m.endpoint.pc));
        return m;
    }
};
} // namespace dashi::fractran::source_drain
