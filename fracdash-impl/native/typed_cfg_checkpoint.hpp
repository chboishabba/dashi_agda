#pragma once
// DASHI extension of typed_cfg_fractran, graph_fractran_affine and the
// #1559 signed wire. Conway FRACTRAN / classical CFG and parallel copies;
// JMD/SFM executable-vector direction. No general compiler or kernel claim.
#include "typed_cfg_fractran.hpp"
#include "compiler_graph_checkpoint.hpp"
namespace dashi::native::typed_cfg {
namespace C=fractran::cfg;
namespace G=fractran::graph;
namespace T=fractran::typed;
namespace A=G::affine_graph;
namespace W=wire;
struct Input { T::Program program; T::State seed; };
inline W::Bytes encode(const Input& x){
    W::Limits lim; W::Word w{-1,1};
    auto n=[&](std::size_t v){ W::putNat(w,v,lim); require(w.size()<=lim.trits,"CFG wire budget"); };
    require(x.program.size()<=10000&&x.seed.regs.size()<=4096&&x.seed.memory.size()<=4096,"CFG input size");
    require(x.seed.status==T::Status::live&&x.seed.fault==T::Fault::none&&
        x.seed.stack.empty()&&x.seed.effects.empty()&&x.seed.wraps.empty(),"CFG seed history");
    n(x.program.size());n(x.seed.regs.size());n(x.seed.memory.size());n(x.seed.pc);
    for(const auto& v:x.seed.regs)n(C::readWord(v.digits()));
    for(const auto& v:x.seed.memory)n(C::readWord(v.digits()));
    auto edge=[&](const T::Edge& e){
        require(e.phi.size()<=x.seed.regs.size(),"phi count");
        n(e.target);n(e.phi.size());for(auto p:e.phi){n(p.dst);n(p.src);}
    };
    for(const auto& row:x.program){
        n(static_cast<unsigned>(row.op));n(row.dst);n(row.a);n(row.b);n(row.literal);
        edge(row.yes);edge(row.no);
    }
    return W::pack(w,lim);
}
inline Input decode(const W::Bytes& bytes){
    W::Limits lim;auto w=W::unpack(bytes,lim);W::Cursor c{w,lim};
    require(c.take()==-1&&c.take()==1,"CFG wire schema");
    auto n=[&](std::size_t cap){auto v=c.nat();require(v<=cap,"CFG wire coordinate");return v.convert_to<std::size_t>();};
    auto len=n(10000),regs=n(4096),mem=n(4096);Input x;
    require(len>0,"empty CFG");x.seed.pc=n(len-1);
    for(std::size_t i=0;i<regs;++i)x.seed.regs.emplace_back(static_cast<unsigned>(n(255)));
    for(std::size_t i=0;i<mem;++i)x.seed.memory.emplace_back(static_cast<unsigned>(n(255)));
    auto edge=[&](){
        T::Edge e;e.target=n(1000000);auto count=n(regs);
        for(std::size_t i=0;i<count;++i)e.phi.push_back({n(1000000),n(1000000)});
        return e;
    };
    for(std::size_t i=0;i<len;++i){
        T::Row row{};row.op=static_cast<T::Op>(n(static_cast<unsigned>(T::Op::halt)));
        row.dst=n(1000000);row.a=n(1000000);row.b=n(1000000);row.literal=static_cast<unsigned>(n(255));
        row.yes=edge();row.no=edge();x.program.push_back(std::move(row));
    }
    require(c.p==w.size()&&encode(x)==bytes,"noncanonical CFG wire");
    return x;
}
struct Macro {
    std::vector<A::Segment> segments;
    std::size_t clock=0;
    bool halted=false;
};
inline bool same(const Macro& a,const Macro& b){
    if(a.clock!=b.clock||a.halted!=b.halted||a.segments.size()!=b.segments.size())return false;
    for(std::size_t i=0;i<a.segments.size();++i)
        if(a.segments[i].word!=b.segments[i].word||a.segments[i].repeats!=b.segments[i].repeats)return false;
    return true;
}
struct Transition { G::State endpoint; Macro trace; T::State observation; };
inline std::optional<Transition> advance(const C::CompiledCFG& c,const G::State& start,
                                         const T::State& source,std::size_t microBudget){
    C::boundary(c,start);require(source.pc==start.pc&&source.status==T::Status::live,"CFG source boundary");
    G::State s=start;Macro m;
    const auto op=c.source.at(s.pc).op;
    if(op==T::Op::halt){
        require(!G::scan(c.rules,s).second,"halt rule");m.halted=true;
    }else{
        do{
            auto e=G::indexed(c.rules,s);
            require(bool(e.second)&&e.first+1<c.rules.rules.size(),"internal rule");
            require(e.second->pc>=c.source.size(),"first edge crossed source boundary");
            A::Segment seg{{e.first,e.first+1},1};
            if(s.pc>=c.source.size()&&A::cycleShape(c.rules,s,seg)){
                for(auto d:c.rules.rules[e.first].delta)
                    if(d.consume)seg.repeats=A::u8Clock(s.lanes.at(d.lane));
            }
            require(seg.repeats>0&&seg.repeats<=255,"CFG repeat");
            const auto cost=2*seg.repeats;
            if(cost>microBudget-m.clock)return std::nullopt;
            auto next=A::certify(c.rules,s,seg);
            require(bool(next),"CFG segment certificate");
            require(m.segments.size()<100000,"CFG macro segment cap");
            m.clock+=cost;m.segments.push_back(std::move(seg));s=std::move(*next);
        }while(s.pc>=c.source.size());
    }
    C::boundary(c,s);
    C::Receipt receipt;receipt.from=start.pc;receipt.to=s.pc;receipt.halted=m.halted;
    if(op==T::Op::add)receipt.wrap=C::readWord(s.lanes[c.wrap])!=0;
    if(op==T::Op::emit)receipt.effect=C::readWord(s.lanes[c.effect]);
    auto observed=C::observe(c,s,source,receipt);
    require(observed==T::step(c.source,source),"typed/valuation commuting failure");
    return Transition{std::move(s),std::move(m),std::move(observed)};
}
class Session {
    W::Bytes bytes_; Input input_; C::CompiledCFG compiled_; G::State state_;
    T::State observed_;std::vector<Macro> path_;std::size_t clock_=0,segments_=0;
    void accept(Transition t){
        require(path_.size()<100000&&t.trace.segments.size()<=1000000-segments_,"CFG checkpoint budget");
        require(t.trace.clock<=std::numeric_limits<std::size_t>::max()-clock_,"CFG clock");
        auto count=t.trace.segments.size(),clock=t.trace.clock;
        path_.push_back(std::move(t.trace));
        state_=std::move(t.endpoint);observed_=std::move(t.observation);clock_+=clock;segments_+=count;
    }
public:
    explicit Session(W::Bytes bytes):bytes_(std::move(bytes)),input_(decode(bytes_)),
       compiled_(C::compile(input_.program,input_.seed.regs.size(),input_.seed.memory.size())),
       state_(C::seed(compiled_,input_.seed)),observed_(input_.seed){}
    const auto& state()const{return state_;}
    const auto& observed()const{return observed_;}
    const auto& path()const{return path_;}
    std::size_t clock()const{return clock_;}
    std::size_t segments()const{return segments_;}
    bool stopped()const{return observed_.status==T::Status::halted;}
    // Budget is in complete source instructions plus a separate per-macro
    // original microclock cap. No partially executed source operation published.
    bool observe(std::size_t budget,std::size_t microCap=200000){
        while(budget--&&!stopped()){
            auto t=advance(compiled_,state_,observed_,microCap);
            if(!t)return false;
            accept(std::move(*t));
        }
        return true;
    }
    std::optional<G::State> point(std::size_t k)const{
        if(k>clock_)return std::nullopt;
        G::State s=C::seed(compiled_,input_.seed);
        for(const auto& m:path_)for(const auto& seg:m.segments){
            auto cost=2*seg.repeats;
            if(k<=cost)return A::reopen(compiled_.rules,s,seg,k);
            auto next=A::certify(compiled_.rules,s,seg);if(!next)return std::nullopt;
            s=std::move(*next);k-=cost;
        }
        return k==0?std::optional<G::State>(s):std::nullopt;
    }
    void write(std::ostream& out)const{
        put(out,36904);put(out,4);put(out,bytes_.size());for(auto b:bytes_)put(out,b);
        put(out,path_.size());for(const auto& m:path_){
            put(out,m.halted);put(out,m.clock);put(out,m.segments.size());
            for(const auto& seg:m.segments){put(out,seg.repeats);put(out,seg.word.at(0));put(out,seg.word.at(1));}
        }
        put(out,clock_);compiler::writeState(out,state_);put(out,stopped());out<<'\n';
        require(bool(out),"CFG checkpoint write");
    }
    static Session read(std::istream& in){
        Reader r{in};require(r.number()==36904&&r.number()==4,"CFG checkpoint version");
        auto n=r.size();require(n<=250004,"CFG wire size");W::Bytes bytes;bytes.reserve(n);
        while(n--){auto v=r.number();require(v<=255,"CFG wire byte");bytes.push_back(static_cast<std::uint8_t>(v));}
        Session h(std::move(bytes));n=r.size();require(n<=100000,"CFG macro count");
        while(n--){
            require(!h.stopped(),"path after halt");Macro m;m.halted=r.flag();m.clock=r.number();
            require(m.clock<=200000,"CFG macro clock");
            auto count=r.size();require(count<=100000&&count<=1000000-h.segments_,"CFG segment count");
            while(count--){
                auto repeats=r.number(),a=r.number(),b=r.number();
                require(repeats>0&&repeats<=255,"CFG repeat");m.segments.push_back({{a,b},repeats});
            }
            auto t=advance(h.compiled_,h.state_,h.observed_,m.clock);
            require(bool(t)&&same(m,t->trace),"CFG macro replay mismatch");h.accept(std::move(*t));
        }
        require(r.number()==h.clock_,"CFG clock mismatch");
        auto endpoint=compiler::readState(r,h.compiled_.rules.scratch+1,h.compiled_.rules.controls);
        require(endpoint==h.state_&&r.flag()==h.stopped(),"CFG endpoint mismatch");r.end();return h;
    }
    void publish(const std::filesystem::path& path,const std::filesystem::path& temp)const{
        std::ostringstream out;write(out);publishBytes(path,temp,out.str());
    }
};
} // namespace dashi::native::typed_cfg
