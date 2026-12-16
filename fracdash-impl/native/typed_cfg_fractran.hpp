#pragma once
// Typed, finite-address CFG -> the existing sparse valuation FRACTRAN engine.
// Reuses graph::Rule/scan/indexed and typed::Program. Conway FRACTRAN and
// standard CFG/parallel-copy compilation are prior art; DASHI integration.
// Every physical fraction edge has a fresh intermediate control tag.
#include "graph_fractran.hpp"
#include <limits>
namespace dashi::fractran::cfg {
namespace G=graph;
namespace T=typed;
// Retain the original emission requests and half-open ordinal ranges.
// These are derived compiler metadata, not checkpoint wire fields.
struct EmissionRange {std::size_t first=0,last=0;};
struct EdgeEmission {
    std::size_t start=0;
    T::Edge edge;
    EmissionRange rows;
};
struct CompiledCFG {
    T::Program source;
    G::Compiled rules;
    std::vector<G::DrainSpec> drainRequests;
    G::GuardFibres guardRequests;
    std::vector<EmissionRange> sourceRows;
    std::vector<EdgeEmission> edges;
    std::size_t registers=0,memory=0,wrap=0,effect=0,temp=0,copyScratch=0,phiBase=0;
};
// Check actual two-pass phi emission against the retained original edge.
// Full private drain fibres are checked by the shared numeric owner.
// The ordinal range is consumed once, with no inferred RHS snapshot.
inline void validateEdgeEmission(const CompiledCFG& c,const EdgeEmission& e){
    const auto& p=c.rules;
    auto i=e.rows.first;const auto end=e.rows.last;
    if(i>end||end>p.rules.size()||i%2||end%2||
       e.edge.target>=c.source.size()||e.edge.phi.size()>c.registers)
        throw std::invalid_argument("edge emission range");
    auto q=e.start;
    auto drain=[&](std::size_t src,std::vector<G::Delta> gains){
        if(end-i<4)throw std::invalid_argument("edge drain range");
        gains.insert(gains.begin(),{src,1,true});
        const auto next=p.rules[i+3].target;
        G::validatePrivateDrain(p,{i,q,next,std::move(gains)},c.source.size());
        q=next;i+=4;
    };
    std::vector<bool> seen(c.registers);
    for(std::size_t j=0;j<e.edge.phi.size();++j){
        const auto& copy=e.edge.phi[j];
        if(copy.src>=c.registers||copy.dst>=c.registers||seen[copy.dst])
            throw std::invalid_argument("edge source phi admission");
        seen[copy.dst]=true;
        const auto slot=c.phiBase+j;
        drain(copy.src,{{c.copyScratch,1,false},{slot,1,false}});
        drain(c.copyScratch,{{copy.src,1,false}});
    }
    for(std::size_t j=0;j<e.edge.phi.size();++j){
        const auto dst=e.edge.phi[j].dst;
        drain(dst,{});drain(c.phiBase+j,{{dst,1,false}});
    }
    if(end-i!=2||p.rules[i].source!=q||!p.rules[i].delta.empty()||
       p.rules[i+1].source!=p.rules[i].target||
       p.rules[i+1].target!=e.edge.target||!p.rules[i+1].delta.empty())
        throw std::invalid_argument("edge publication correspondence");
}
inline void validateEdgeInventory(const CompiledCFG& c){
    if(c.sourceRows.size()!=c.source.size())throw std::invalid_argument("source ordinal range inventory");
    std::size_t j=0,prior=0;
    for(std::size_t pc=0;pc<c.source.size();++pc){
        const auto range=c.sourceRows[pc];const auto& row=c.source[pc];
        if(range.first!=prior||range.last<range.first||range.last>c.rules.rules.size())
            throw std::invalid_argument("source ordinal ranges");
        prior=range.last;
        auto edge=[&](const T::Edge& expected){
            if(j>=c.edges.size())throw std::invalid_argument("missing source edge emission");
            const auto& e=c.edges[j++];
            if(e.edge!=expected||e.rows.first<range.first||e.rows.last>range.last)
                throw std::invalid_argument("original source edge descriptor");
            validateEdgeEmission(c,e);
        };
        if(row.op==T::Op::halt){
            if(range.first!=range.last)throw std::invalid_argument("skeleton halt rows");
        }else{
            edge(row.yes);
            if(row.op==T::Op::branchZero)edge(row.no);
        }
    }
    // The wide layout appends additional rows after the skeleton.
    if(j!=c.edges.size())throw std::invalid_argument("extraneous source edges");
}
inline void validateJumpEmission(const CompiledCFG& c,std::size_t pc){
    if(pc>=c.source.size()||c.source[pc].op!=T::Op::jump)
        throw std::invalid_argument("auxiliary jump source");
    const auto range=c.sourceRows.at(pc);
    const auto& p=c.rules;
    if(range.last<range.first||range.last-range.first<4||range.last>p.rules.size())
        throw std::invalid_argument("auxiliary jump range");
    const auto i=range.first;
    if(p.index.at(pc)!=std::vector<std::size_t>{i}||p.rules[i].source!=pc||
       !p.rules[i].delta.empty()||p.rules[i+1].source!=p.rules[i].target||
       !p.rules[i+1].delta.empty())throw std::invalid_argument("auxiliary admission");
    const auto it=std::find_if(c.edges.begin(),c.edges.end(),[&](const auto& e){
        return e.rows.first==i+2&&e.rows.last==range.last;
    });
    if(it==c.edges.end()||it->start!=p.rules[i+1].target||it->edge!=c.source[pc].yes)
        throw std::invalid_argument("auxiliary edge descriptor");
    validateEdgeEmission(c,*it);
}
inline unsigned readWord(const Counter& c){
    long n=0;
    for(auto i=c.digits().rbegin();i!=c.digits().rend();++i){
        n=3*n+*i;
        if(n<0||n>255)throw std::logic_error("non-u8 boundary");
    }
    return static_cast<unsigned>(n);
}
class Builder {
    CompiledCFG c_;
    std::vector<G::DrainSpec> drains_;
    G::GuardFibres guards_;
    void guard(std::size_t q,std::size_t target,std::size_t lane,unsigned threshold,bool restore=false,std::vector<G::Delta> extra={}){
        G::GuardArm a{c_.rules.rules.size(),target,lane,threshold,restore,std::move(extra)};
        pair(q,target,a.first(),a.second());guards_[q].push_back(std::move(a));
    }

    std::size_t fresh(){
        if(c_.rules.controls>=1000000)throw std::length_error("CFG control budget");
        return c_.rules.controls++;
    }
    void pair(std::size_t q,std::size_t t,std::vector<G::Delta> d={},std::vector<G::Delta> e={}){
        auto stage=fresh();
        c_.rules.rules.push_back({q,stage,std::move(d)});
        c_.rules.rules.push_back({stage,t,std::move(e)});
    }
    // Positive alternative before the unconditional fallback. Decreasing
    // counter makes every loop finite on the admitted boundary domain.
    void drain(std::size_t q,std::size_t next,std::size_t src,std::vector<G::Delta> dst={}){
        std::vector<G::Delta> d{{src,1,true}};
        d.insert(d.end(),dst.begin(),dst.end());
        drains_.push_back({c_.rules.rules.size(),q,next,d});
        pair(q,q,std::move(d));pair(q,next);
    }
    std::size_t clear(std::size_t q,std::size_t lane){
        auto next=fresh();drain(q,next,lane);return next;
    }
    // Accumulate into a DISTINCT destination, then restore source.
    // copyScratch is zero both before and after this region.
    std::size_t copyAdd(std::size_t q,std::size_t src,std::size_t dst){
        if(src==dst||src==c_.copyScratch||dst==c_.copyScratch)
            throw std::logic_error("copy alias");
        auto restore=fresh(),next=fresh();
        drain(q,restore,src,{{c_.copyScratch,1,false},{dst,1,false}});
        drain(restore,next,c_.copyScratch,{{src,1,false}});
        return next;
    }
    std::size_t assign(std::size_t q,std::size_t src,std::size_t dst){
        if(src==dst)return q;
        return copyAdd(clear(q,dst),src,dst);
    }
    std::size_t reg(std::size_t i)const{
        if(i>=c_.registers)throw std::invalid_argument("register index");
        return i;
    }
    std::size_t mem(std::size_t i)const{
        if(i>=c_.memory)throw std::invalid_argument("memory index");
        return c_.registers+i;
    }
    void edge(std::size_t q,const T::Edge& e){
        if(e.target>=c_.source.size())throw std::invalid_argument("edge target");
        const auto start=q,first=c_.rules.rules.size();
        std::vector<bool> seen(c_.registers);
        // Capture all RHS values before ANY destination assignment.
        for(std::size_t i=0;i<e.phi.size();++i){
            const auto& p=e.phi[i];reg(p.dst);reg(p.src);
            if(seen[p.dst])throw std::invalid_argument("duplicate phi destination");
            seen[p.dst]=true;
            q=copyAdd(q,p.src,c_.phiBase+i);
        }
        for(std::size_t i=0;i<e.phi.size();++i){
            q=clear(q,e.phi[i].dst);
            auto next=fresh();
            drain(q,next,c_.phiBase+i,{{e.phi[i].dst,1,false}});
            q=next;
        }
        pair(q,e.target);
        c_.edges.push_back({start,e,{first,c_.rules.rules.size()}});
    }
    void lower(std::size_t pc,const T::Row& r){
        // Never return to a source boundary during a copy/clear cycle.
        // Halt is the only source PC without an initial admission pair.
        if(r.op==T::Op::halt)return;
        auto q=fresh();pair(pc,q);
        switch(r.op){
        case T::Op::constant:{
            auto d=reg(r.dst);
            if(r.literal>255)throw std::invalid_argument("u8 literal");
            q=clear(q,d);auto n=fresh();
            if(r.literal)pair(q,n,{{d,r.literal,false}});else pair(q,n);
            edge(n,r.yes);break;}
        case T::Op::add:{
            auto a=reg(r.a),b=reg(r.b),d=reg(r.dst);
            // Sum into temp before clearing dst, preserving aliasing.
            q=copyAdd(q,a,c_.temp);q=copyAdd(q,b,c_.temp);
            q=clear(q,c_.wrap);
            auto n=fresh();
            guard(q,n,c_.temp,256,false,{{c_.wrap,1,false}});
            guard(q,n,c_.temp,0);
            q=clear(n,d);n=fresh();
            drain(q,n,c_.temp,{{d,1,false}});
            edge(n,r.yes);break;}
        case T::Op::load:edge(assign(q,mem(r.a),reg(r.dst)),r.yes);break;
        case T::Op::store:edge(assign(q,reg(r.a),mem(r.dst)),r.yes);break;
        case T::Op::jump:edge(q,r.yes);break;
        case T::Op::branchZero:{
            auto a=reg(r.a),yes=fresh(),no=fresh();
            // Consume and restore one unit in separate fractions, so
            // reduction of a literal fraction cannot erase the test.
            guard(q,no,a,1,true);
            guard(q,yes,a,0);
            edge(yes,r.yes);edge(no,r.no);break;}
        case T::Op::emit:edge(assign(q,reg(r.a),c_.effect),r.yes);break;
        case T::Op::halt:break; // no applicable fraction at this source PC
        case T::Op::call:case T::Op::ret:
            throw std::invalid_argument("call stack requires tape weld");
        default:throw std::invalid_argument("unsupported typed operation");
        }
    }
public:
    Builder(T::Program p,std::size_t regs,std::size_t mems){
        if(p.empty()||p.size()>10000||regs>4096||mems>4096)
            throw std::invalid_argument("CFG size");
        c_.source=std::move(p);c_.registers=regs;c_.memory=mems;
        std::size_t phis=0;
        for(const auto& r:c_.source){
            phis=std::max({phis,r.yes.phi.size(),r.no.phi.size()});
        }
        if(phis>regs)throw std::invalid_argument("phi count");
        c_.wrap=regs+mems;c_.effect=c_.wrap+1;c_.temp=c_.effect+1;
        c_.copyScratch=c_.temp+1;c_.phiBase=c_.copyScratch+1;
        // Keep one scratch lane even when the CFG has no phi assignments.
        c_.rules.scratch=c_.phiBase+(phis?phis:1)-1; // last valuation lane, incl. scratch
        c_.rules.controls=c_.source.size();
        c_.rules.halt=c_.source.size(); // sentinel; actual halts are source PCs
        for(std::size_t i=0;i<c_.source.size();++i){
            const auto first=c_.rules.rules.size();lower(i,c_.source[i]);
            c_.sourceRows.push_back({first,c_.rules.rules.size()});
        }
        c_.rules.index.resize(c_.rules.controls);
        for(std::size_t i=0;i<c_.rules.rules.size();++i)
            c_.rules.index[c_.rules.rules[i].source].push_back(i);
        G::validateGeneratedPairs(c_.rules,c_.source.size());
        G::validateDrainInventory(c_.rules,drains_,c_.source.size());
        G::validateGeneratedGuards(c_.rules,guards_);
    }
    CompiledCFG finish(){c_.drainRequests=std::move(drains_);c_.guardRequests=std::move(guards_);validateEdgeInventory(c_);return std::move(c_);}
};
inline CompiledCFG compile(T::Program p,std::size_t regs,std::size_t mems){
    return Builder(std::move(p),regs,mems).finish();
}
inline void boundary(const CompiledCFG& c,const G::State& s){
    if(s.pc>=c.source.size()||s.lanes.size()!=c.rules.scratch+1)
        throw std::invalid_argument("CFG boundary");
    for(std::size_t i=0;i<c.temp;++i)(void)readWord(s.lanes[i]);
    if(readWord(s.lanes[c.wrap])>1)throw std::invalid_argument("wrap witness");
    for(std::size_t i=c.temp;i<s.lanes.size();++i)
        if(!s.lanes[i].empty())throw std::invalid_argument("nonempty scratch");
}
inline G::State seed(const CompiledCFG& c,const T::State& s){
    if(s.status!=T::Status::live||s.fault!=T::Fault::none||!s.stack.empty()||
       !s.effects.empty()||!s.wraps.empty()||s.regs.size()!=c.registers||s.memory.size()!=c.memory)
        throw std::invalid_argument("CFG seed");
    G::State g;g.pc=s.pc;g.lanes.resize(c.rules.scratch+1);
    for(std::size_t i=0;i<c.registers;++i)g.lanes[i]=s.regs[i].digits();
    for(std::size_t i=0;i<c.memory;++i)g.lanes[c.registers+i]=s.memory[i].digits();
    boundary(c,g);return g;
}
struct Receipt {
    std::size_t from=0,to=0;
    std::vector<std::size_t> ordinals;
    bool halted=false;
    std::optional<bool> wrap;
    std::optional<unsigned> effect;
};
// Atomic macro: budget exhaustion exposes no completed source transition.
// Optional reference full scan makes priority parity directly checkable.
inline std::optional<std::pair<G::State,Receipt>> step(const CompiledCFG& c,const G::State& start,
                                                        std::size_t budget,bool checkFull=false){
    boundary(c,start);G::State s=start;Receipt receipt;receipt.from=s.pc;
    const auto op=c.source[s.pc].op;
    if(op==T::Op::halt){
        if(G::scan(c.rules,s).second)throw std::logic_error("halt has rule");
        receipt.to=s.pc;receipt.halted=true;return std::pair{std::move(s),std::move(receipt)};
    }
    while(budget--){
        auto e=G::indexed(c.rules,s);
        if(checkFull&&e!=G::scan(c.rules,s))throw std::logic_error("priority");
        if(!e.second)throw std::logic_error("unexpected internal dead end");
        receipt.ordinals.push_back(e.first);s=std::move(*e.second);
        if(s.pc<c.source.size()){
            boundary(c,s);receipt.to=s.pc;
            if(op==T::Op::add)receipt.wrap=readWord(s.lanes[c.wrap])!=0;
            if(op==T::Op::emit)receipt.effect=readWord(s.lanes[c.effect]);
            return std::pair{std::move(s),std::move(receipt)};
        }
    }
    return std::nullopt;
}
inline T::State observe(const CompiledCFG& c,const G::State& s,const T::State& previous,const Receipt& r){
    boundary(c,s);T::State t=previous;t.pc=s.pc;
    for(std::size_t i=0;i<c.registers;++i)t.regs[i]=T::Word(readWord(s.lanes[i]));
    for(std::size_t i=0;i<c.memory;++i)t.memory[i]=T::Word(readWord(s.lanes[c.registers+i]));
    if(r.wrap)t.wraps.push_back(*r.wrap);
    if(r.effect)t.effects.emplace_back(*r.effect);
    if(r.halted)t.status=T::Status::halted;
    return t;
}
inline bool verify(const CompiledCFG& c,const G::State& before,const G::State& after,const Receipt& r){
    if(r.from!=before.pc||r.to!=after.pc)return false;
    auto replay=step(c,before,r.ordinals.size(),true);
    if(!replay)return false;
    const auto& [s,p]=*replay;
    return s==after&&p.from==r.from&&p.to==r.to&&p.ordinals==r.ordinals&&
        p.halted==r.halted&&p.wrap==r.wrap&&p.effect==r.effect;
}
} // namespace dashi::fractran::cfg
