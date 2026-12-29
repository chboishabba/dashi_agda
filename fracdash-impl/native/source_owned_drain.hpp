#pragma once
// Consumer of PR #1593's original emitter-owned complete drain inventory.
// Conway FRACTRAN; DASHI uniform drain and wide affine transfer owners.
#include "graph_fractran.hpp"
#include "wide_affine_transfer.hpp"
namespace dashi::fractran::source_drain {
namespace G=graph;
using wide::Nat;
struct Result {
    G::State endpoint;
    Nat repeats,clock;
    std::vector<wide::Segment> segments;
};
// Own immutable source rules and emitter requests. The original validator
// is paid once, before any seed can use this observer. No rule rescans in
// the admitted drain; all other control states are explicitly outside it.
class Atlas {
    const G::Compiled p_;
    const std::vector<G::DrainSpec> inventory_;
    const std::map<std::size_t,std::size_t> bySource_;
    static auto index(const G::Compiled& p,const std::vector<G::DrainSpec>& ds,std::size_t reserved){
        G::validateDrainInventory(p,ds,reserved);
        std::map<std::size_t,std::size_t> out;
        for(std::size_t i=0;i<ds.size();++i)
            if(!out.emplace(ds[i].source,i).second)throw std::invalid_argument("duplicate drain source");
        return out;
    }
    const G::DrainSpec* find(const G::State& s)const{
        if(s.lanes.size()!=p_.scratch+1||s.pc>=p_.controls)throw std::invalid_argument("drain seed shape");
        const auto i=bySource_.find(s.pc);
        return i==bySource_.end()?nullptr:&inventory_[i->second];
    }
    static Nat repeats(const G::DrainSpec& d,const G::State& s){return wide::value(s.lanes[d.effects.front().lane])/d.effects.front().count;}
    G::State at(const G::DrainSpec& d,const G::State& s,const Nat& n,const Nat& k)const{
        G::State out=s;
        // The first rule of each pair changes lanes, the second only tags.
        const Nat steps=k<2*n?k:Nat(2*n),r=(steps+1)/2;
        for(auto a:d.effects){Nat v=wide::value(s.lanes[a.lane]),change=r*a.count;
            if(a.consume)v-=change;else v+=change;
            out.lanes[a.lane]=wide::counter<Counter>(std::move(v));}
        if(k<2*n)out.pc=k%2?p_.rules[d.ordinal].target:d.source;
        else if(k==2*n)out.pc=d.source;
        else if(k==2*n+1)out.pc=p_.rules[d.ordinal+2].target;
        else out.pc=d.target;
        return out;
    }
public:
    Atlas(G::Compiled p,std::vector<G::DrainSpec> ds,std::size_t reserved):
        p_(std::move(p)),inventory_(std::move(ds)),bySource_(index(p_,inventory_,reserved)){}
    const G::Compiled& program()const{return p_;}
    std::size_t size()const{return inventory_.size();}
    bool contains(const G::State& s)const{return find(s)!=nullptr;}
    std::optional<Result> run(const G::State& s,const Nat& cap)const{
        auto d=find(s);if(!d||cap<0)return std::nullopt;
        Nat n=repeats(*d,s),clock=2*n+2;if(clock>cap)return std::nullopt;
        Result r{at(*d,s,n,clock),n,clock,{}};
        if(n>0)r.segments.push_back({{d->ordinal,d->ordinal+1},n});
        r.segments.push_back({{d->ordinal+2,d->ordinal+3},1});return r;
    }
    std::optional<G::State> point(const G::State& s,const Nat& k)const{
        auto d=find(s);if(!d||k<0)return std::nullopt;
        Nat n=repeats(*d,s);if(k>2*n+2)return std::nullopt;
        return at(*d,s,n,k);
    }
};
// Works for current Blaze CompiledCFG or literal_cfg::Layout::base plus
// the complete Layout's inventory. Source range is from original owner.
template<class CFG> Atlas fromCFG(const CFG& c){return Atlas(c.rules,c.drainRequests,c.source.size());}
template<class Layout> Atlas fromLayout(const Layout& l){return Atlas(l.base.rules,l.drainRequests,l.base.source.size());}
} // namespace dashi::fractran::source_drain
