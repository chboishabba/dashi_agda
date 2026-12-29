#pragma once
// Graph -> sparse valuation FRACTRAN, restricted pure u8 add DAG.
// Conway ordered fractions, prior FRACDASH valuation semantics, existing
// signed Counter and staged control compiler. JMD/SFM direction; DASHI weld.
// Donor #1559 ModularHyperfabricMemoizedConsumerExact at 0a398f92:
// compute a stored node once, preserve each ordered reference occurrence.
// Not a general typed-state/CM2 compiler, not Agda extraction.
#include "signed_fractran.hpp"
#include "typed_state.hpp"
#include <map>
namespace dashi::fractran::graph {
enum class Kind { input, constant, add };
struct Cell { Kind kind; std::size_t a=0,b=0; };
using Graph=std::vector<Cell>;
struct Delta { std::size_t lane; unsigned count; bool consume; bool operator==(const Delta&)const=default; };
struct Rule { std::size_t source,target; std::vector<Delta> delta; };
struct State {
    std::size_t pc=0;
    std::vector<Counter> lanes;
    bool operator==(const State&) const=default;
};
struct Compiled {
    Graph graph;
    std::size_t inputs=0,halt=0,controls=0,scratch=0;
    std::vector<Rule> rules;
    std::vector<std::size_t> addNodes;
    std::vector<std::vector<std::size_t>> index;
};
// Literal FRACTRAN cancellation must not erase a native control or lane
// guard. The index is the stable original ordinal projection, not a sort.
// Applies to arbitrary finite lane count, not merely the CM2 carrier.
inline void validateLiteralTable(const Compiled& c){
    if(!c.controls||c.scratch==std::numeric_limits<std::size_t>::max()||
       c.controls>std::numeric_limits<std::size_t>::max()-c.scratch-1||
       c.index.size()!=c.controls)
        throw std::invalid_argument("literal table shape");
    std::vector<std::size_t> cursor(c.controls);
    for(std::size_t i=0;i<c.rules.size();++i){
        const auto& r=c.rules[i];
        if(r.source>=c.controls||r.target>=c.controls||r.source==r.target)
            throw std::invalid_argument("literal control cancellation");
        std::map<std::size_t,bool> polarity;
        for(auto d:r.delta){
            if(d.lane>c.scratch||!d.count)
                throw std::invalid_argument("literal lane shape");
            const auto [it,inserted]=polarity.emplace(d.lane,d.consume);
            if(!inserted&&it->second!=d.consume)
                throw std::invalid_argument("literal lane cancellation");
        }
        auto& k=cursor[r.source];
        const auto& fibre=c.index[r.source];
        if(k>=fibre.size()||fibre[k++]!=i)
            throw std::invalid_argument("literal ordinal projection");
    }
    for(std::size_t q=0;q<c.controls;++q)
        if(cursor[q]!=c.index[q].size())
            throw std::invalid_argument("literal extra ordinal");
}
// Every emitter pair has a private intermediate control: exactly one
// incoming edge (the preceding ordinal) and one outgoing edge (the
// following ordinal). This is stronger than generic literal validity.
// Do not apply it to arbitrary FRACTRAN tables supplied by callers.
inline void validateGeneratedPairs(const Compiled& c,std::size_t reservedControls=0){
    validateLiteralTable(c);
    if(reservedControls>c.controls||c.rules.size()%2)throw std::invalid_argument("generated pair count or reserved controls");
    std::vector<std::size_t> incoming(c.controls);
    for(const auto& r:c.rules)++incoming[r.target];
    for(std::size_t i=0;i<c.rules.size();i+=2){
        const auto& first=c.rules[i];const auto& second=c.rules[i+1];
        const auto mid=first.target;
        if(mid<reservedControls||second.source!=mid||incoming[mid]!=1||
           c.index[mid].size()!=1||c.index[mid][0]!=i+1)
            throw std::invalid_argument("generated private intermediate");
    }
}
// Validate exactly the local theorem's four original ordinals after the
// complete table/index is built. No other rule may compete at loop q.
// The global private-stage gate above has already been checked.
inline void validateGeneratedDrain(const Compiled& c,std::size_t i){
    if(i%2||i>c.rules.size()||c.rules.size()-i<4)
        throw std::invalid_argument("generated drain range");
    const auto& take=c.rules[i];const auto& back=c.rules[i+1];
    const auto& fallback=c.rules[i+2];const auto& leave=c.rules[i+3];
    const auto q=take.source;
    if(back.source!=take.target||back.target!=q||fallback.source!=q||
       leave.source!=fallback.target||leave.target==q||
       !back.delta.empty()||!fallback.delta.empty()||!leave.delta.empty()||
       c.index.at(q)!=std::vector<std::size_t>{i,i+2}||
       c.index.at(back.source)!=std::vector<std::size_t>{i+1}||
       c.index.at(leave.source)!=std::vector<std::size_t>{i+3}||
       take.delta.empty()||take.delta.size()>3||!take.delta.front().count||!take.delta.front().consume)
        throw std::invalid_argument("generated drain priority or shape");
    for(std::size_t j=1;j<take.delta.size();++j){
        if(take.delta[j].consume)throw std::invalid_argument("generated drain multiple consumed lanes");
        for(std::size_t k=0;k<j;++k)if(take.delta[j].lane==take.delta[k].lane)
            throw std::invalid_argument("generated drain aliased lane");
    }
}
// Bind the drain's concrete lane renaming and target to its emitter
// request, not merely to an arbitrary well-shaped four-rule block.
struct DrainSpec {
    std::size_t ordinal,source,target;
    std::vector<Delta> effects;
    bool operator==(const DrainSpec&)const=default;
};
inline void validateGeneratedDrain(const Compiled& c,const DrainSpec& d){
    validateGeneratedDrain(c,d.ordinal);
    if(c.rules[d.ordinal].source!=d.source||
       c.rules[d.ordinal+3].target!=d.target||
       c.rules[d.ordinal].delta!=d.effects)
        throw std::invalid_argument("generated drain lane or target correspondence");
}
// Same three complete fibres and private control conditions as the
// uniform numeric drain theorem. Done may be an original boundary.
inline void validatePrivateDrain(const Compiled& c,const DrainSpec& d,std::size_t reserved){
    validateGeneratedDrain(c,d);
    const auto& take=c.rules[d.ordinal];
    const auto& fallback=c.rules[d.ordinal+2];
    if(take.source<reserved||take.target<reserved||fallback.target<reserved)
        throw std::invalid_argument("generated drain crosses original boundary");
}
// Recover the drain inventory from the actual ordered rows, not from
// a second compiler. Only a productive pair returning to its loop
// is classified; ordinary source self-jumps are outside this contract
// (their admission pair goes to a private stage, not back to source).
inline std::vector<DrainSpec> extractPrivateDrains(const Compiled& c,std::size_t reserved){
    validateGeneratedPairs(c,reserved);
    std::vector<DrainSpec> result;
    for(std::size_t i=0;i<c.rules.size();i+=2){
        const auto& a=c.rules[i];const auto& b=c.rules[i+1];
        if(b.target!=a.source||a.delta.empty()||!a.delta.front().consume)continue;
        if(a.source<reserved)throw std::invalid_argument("productive drain at source");
        validateGeneratedDrain(c,i);
        DrainSpec d{i,a.source,c.rules[i+3].target,a.delta};
        validatePrivateDrain(c,d,reserved);
        result.push_back(std::move(d));
    }
    return result;
}
inline void validateDrainInventory(const Compiled& c,const std::vector<DrainSpec>& expected,
                                   std::size_t reserved){
    if(extractPrivateDrains(c,reserved)!=expected)
        throw std::invalid_argument("generated drain inventory mismatch");
}
// A transient emitter contract, not an additional serialized rule table.
// Guard arms retain original ordinal, tested lane, threshold, successor,
// and exact first/second fraction effects. Zero is the default arm.
struct GuardArm {
    std::size_t ordinal,target,lane;
    unsigned threshold;
    bool restore;
    std::vector<Delta> extra;
    std::vector<Delta> first()const{
        std::vector<Delta> d;
        if(threshold)d.push_back({lane,threshold,true});
        d.insert(d.end(),extra.begin(),extra.end());return d;
    }
    std::vector<Delta> second()const{
        return restore&&threshold?std::vector<Delta>{{lane,threshold,false}}:std::vector<Delta>{};
    }
};
using GuardFibres=std::map<std::size_t,std::vector<GuardArm>>;
inline void validateGeneratedGuards(const Compiled& c,const GuardFibres& guards){
    for(const auto& [q,arms]:guards){
        if(arms.empty()||q>=c.controls||c.index[q].size()!=arms.size())
            throw std::invalid_argument("generated guard fibre extent");
        for(std::size_t k=0;k<arms.size();++k){
            const auto& a=arms[k];
            if(a.lane>c.scratch||a.ordinal%2||a.ordinal>=c.rules.size()||
               c.rules.size()-a.ordinal<2||c.index[q][k]!=a.ordinal||
               (k&&(arms[k-1].lane!=a.lane||arms[k-1].threshold<=a.threshold)))
                throw std::invalid_argument("generated guard priority");
            for(const auto& d:a.extra)
                if(d.consume)throw std::invalid_argument("generated threshold has additional guard");
            const auto& first=c.rules[a.ordinal];const auto& second=c.rules[a.ordinal+1];
            if(first.source!=q||first.target!=second.source||second.target!=a.target||
               first.delta!=a.first()||second.delta!=a.second())
                throw std::invalid_argument("generated guard effect");
        }
    }
}
// A descending complete dispatch (memory address or static site code)
// has every threshold from upper through zero, not merely a sorted
// subset. The emitter supplies the bound from the original descriptor.
inline void validateDescendingGuard(const GuardFibres& guards,std::size_t q,unsigned upper){
    const auto it=guards.find(q);
    if(it==guards.end()||it->second.size()!=static_cast<std::size_t>(upper)+1)
        throw std::invalid_argument("generated descending guard coverage");
    for(std::size_t i=0;i<it->second.size();++i)
        if(it->second[i].threshold!=upper-i)
            throw std::invalid_argument("generated descending guard gap");
}
inline Counter word(unsigned n) {Counter c;while(n--)c.increment();return c;}
inline Compiled compile(const Graph& g,std::size_t inputs) {
    if(g.empty()||g.size()>(std::numeric_limits<std::size_t>::max()-1)/24)
        throw std::invalid_argument("graph size");
    Compiled c;c.graph=g;c.inputs=inputs;c.scratch=2*g.size();
    for(std::size_t i=0;i<g.size();++i){
        auto x=g[i];
        switch(x.kind){
        case Kind::input:if(x.a>=inputs)throw std::invalid_argument("input");break;
        case Kind::constant:if(x.a>255)throw std::invalid_argument("u8");break;
        case Kind::add:
            if(x.a>=i||x.b>=i)throw std::invalid_argument("non-prior reference");
            c.addNodes.push_back(i);break;
        default:throw std::invalid_argument("kind");
        }
    }
    c.halt=5*c.addNodes.size();c.controls=c.halt+1;
    // Distinct intermediate tag even for a self-loop. The first fraction
    // consumes the active tag plus required valuations. The second restores
    // the destination tag. No cancellation can erase a decrement guard.
    auto pair=[&](std::size_t q,std::size_t target,std::vector<Delta> d){
        auto stage=c.controls++;
        c.rules.push_back({q,stage,std::move(d)});
        c.rules.push_back({stage,target,{}});
    };
    GuardFibres guards;
    auto guard=[&](std::size_t q,std::size_t target,std::size_t lane,unsigned threshold,std::vector<Delta> extra={}){
        GuardArm a{c.rules.size(),target,lane,threshold,false,std::move(extra)};
        pair(q,target,a.first());guards[q].push_back(std::move(a));
    };
    std::vector<DrainSpec> drains;
    auto loop=[&](std::size_t q,std::size_t lane,std::vector<Delta> products){
        std::vector<Delta> d{{lane,1,true}};
        d.insert(d.end(),products.begin(),products.end());
        drains.push_back({c.rules.size(),q,q+1,d});
        pair(q,q,std::move(d)); // positive branch precedes fallback
        pair(q,q+1,{});
    };
    for(std::size_t k=0;k<c.addNodes.size();++k){
        auto i=c.addNodes[k];auto x=g[i];auto q=5*k;
        loop(q,x.a,{{c.scratch,1,false},{i,1,false}});
        loop(q+1,c.scratch,{{x.a,1,false}});
        loop(q+2,x.b,{{c.scratch,1,false},{i,1,false}});
        loop(q+3,c.scratch,{{x.b,1,false}});
        // Exact exponent guard >=256, not a separate integer-mod operation.
        guard(q+4,q+5,i,256,{{g.size()+i,1,false}});
        guard(q+4,q+5,i,0);
    }
    c.index.resize(c.controls);
    for(std::size_t i=0;i<c.rules.size();++i)c.index[c.rules[i].source].push_back(i);
    validateGeneratedPairs(c,c.halt+1);
    for(const auto& d:drains)validateGeneratedDrain(c,d);
    validateGeneratedGuards(c,guards);
    return c;
}
inline State seed(const Compiled& c,const std::vector<unsigned>& input) {
    if(input.size()!=c.inputs)throw std::invalid_argument("input arity");
    for(auto x:input)if(x>255)throw std::invalid_argument("u8 input");
    State s;s.lanes.resize(c.scratch+1);
    for(std::size_t i=0;i<c.graph.size();++i){
        auto x=c.graph[i];
        if(x.kind==Kind::input)s.lanes[i]=word(input[x.a]);
        if(x.kind==Kind::constant)s.lanes[i]=word(static_cast<unsigned>(x.a));
    }
    return s;
}
inline std::optional<State> apply(const Rule& r,const State& s){
    if(r.source!=s.pc)return std::nullopt;
    State t=s;
    for(auto d:r.delta)if(d.consume){
        auto& v=t.lanes.at(d.lane);
        for(unsigned j=0;j<d.count;++j){
            if(v.empty())return std::nullopt;
            v.decrement();
        }
    }
    for(auto d:r.delta)if(!d.consume)
        for(unsigned j=0;j<d.count;++j)t.lanes.at(d.lane).increment();
    t.pc=r.target;return t;
}
using Event=std::pair<std::size_t,std::optional<State>>;
inline Event scan(const Compiled& c,const State& s){
    for(std::size_t i=0;i<c.rules.size();++i)
        if(auto t=apply(c.rules[i],s))return {i,std::move(t)};
    return {c.rules.size(),std::nullopt};
}
inline Event indexed(const Compiled& c,const State& s){
    for(auto i:c.index.at(s.pc))
        if(auto t=apply(c.rules[i],s))return {i,std::move(t)};
    return {c.rules.size(),std::nullopt};
}
// A compiler-facing program for the existing typed interpreter. Inputs and
// constants are seeded, each stored add receives one native instruction,
// and shared children appear in both operand positions even if identical.
inline typed::Program typedProgram(const Compiled& c){
    typed::Program p;
    for(auto i:c.addNodes){
        auto x=c.graph[i];typed::Row r{};r.op=typed::Op::add;
        r.dst=i;r.a=x.a;r.b=x.b;r.yes.target=p.size()+1;p.push_back(r);
    }
    typed::Row halt{};halt.op=typed::Op::halt;p.push_back(halt);return p;
}
inline typed::State typedSeed(const Compiled& c,const std::vector<unsigned>& input){
    (void)seed(c,input);typed::State s;s.regs.resize(c.graph.size());
    for(std::size_t i=0;i<c.graph.size();++i){
        auto x=c.graph[i];
        if(x.kind==Kind::input)s.regs[i]=typed::Word(input[x.a]);
        if(x.kind==Kind::constant)s.regs[i]=typed::Word(static_cast<unsigned>(x.a));
    }
    return s;
}
} // namespace dashi::fractran::graph
