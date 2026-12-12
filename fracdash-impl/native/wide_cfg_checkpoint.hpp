#pragma once
// Wide recursive valuation history. Shared typed CFG source wire, existing
// signed prefix/bit wire and atomic publication. No narrowed clock, no
// expanded trace, no per-macro saved endpoint. Local integrity/replay only.
#include "literal_continuation_cfg.hpp"
#include "typed_cfg_wire.hpp"
#include "tape_checkpoint.hpp"
#include <string>
#include <memory>
#include "source_owned_macro.hpp"
namespace dashi::native::wide_cfg {
namespace L=fractran::literal_continuation;
namespace G=fractran::graph;
namespace T=fractran::typed;
namespace W=wire;
using L::Nat;
using Record=std::pair<std::vector<fractran::wide::Segment>,bool>;
inline constexpr std::size_t maxMacros=100000,maxSegments=1000000,maxDigits=8192;
inline W::Limits limits(){W::Limits l;l.trits=16000000;l.digits=maxDigits;return l;}
inline constexpr std::size_t maxBytes=4250020;
inline void nat(W::Word& w,const Nat& n,const W::Limits& l){
    W::putNat(w,n,l);require(w.size()<=l.trits,"wide history wire budget");
}
inline std::size_t small(W::Cursor& c,std::size_t bound){
    auto n=c.nat();require(n<=bound,"wide history coordinate");return n.convert_to<std::size_t>();
}
inline bool width(const Nat& n){
    return n>=0&&W::digits(n).size()<=maxDigits;
}
// Execution policy is derived runtime state, never a serialized wire field.
enum class Execution { original, cached };
class Session{
    W::Bytes source_;
    typed_cfg::Input input_;
    L::Layout layout_;
    std::shared_ptr<const fractran::source_drain::MacroPlan> plan_;
    G::State state_;
    T::State observed_;
    L::EpochHistory epochs_;
    L::SiteHistory sites_;
    std::vector<Record> records_;
    Nat clock_=0;
    std::size_t segments_=0;
    // Check the independent source interpreter and all resource limits
    // before publication. Do not serialize an unverified endpoint.
    void accept(L::Macro m){
        require(records_.size()<maxMacros&&m.segments.size()<=maxSegments-segments_,"wide path limit");
        Nat nextClock=clock_+m.clock;
        require(width(nextClock),"wide clock limit");
        for(const auto& w:m.segments)require(w.repeats>0&&width(w.repeats),"wide repeat limit");
        for(const auto& v:m.endpoint.lanes)require(v.digits().size()<=maxDigits,"wide valuation limit");
        auto next=L::observe(layout_,m,observed_);
        require(next==T::step(input_.program,observed_),"wide source correspondence");
        require(m.clock==L::sourceClock(layout_,observed_,sites_,epochs_),"wide independent source clock");
        auto nextSites=L::siteStep(layout_,sites_,observed_,next);
        require(L::sourceMatches(layout_,m.endpoint,next,nextSites),"wide full source valuation correspondence");
        auto nextEpoch=epochs_;
        if(layout_.epochs){
            nextEpoch=L::epochStep(epochs_,input_.program.at(observed_.pc).op,next.status);
            require(nextEpoch.suspended.size()==next.stack.size()&&L::epochMatches(layout_,m.endpoint,nextEpoch),"wide generation correspondence");
        }
        const auto count=m.segments.size();
        records_.emplace_back(std::move(m.segments),m.halted);
        state_=std::move(m.endpoint);observed_=std::move(next);
        clock_=std::move(nextClock);segments_+=count;epochs_=std::move(nextEpoch);sites_=std::move(nextSites);
    }
    static Nat recordClock(const Record& r){
        Nat cost=0;for(const auto& w:r.first)cost+=2*w.repeats;return cost;
    }
    std::optional<L::Macro> produce(const G::State& s,const Nat& cap,
                                    const std::optional<Nat>& query=std::nullopt,
                                    std::optional<G::State>* point=nullptr)const{
        if(!plan_){
            auto m=L::step(layout_,s,cap);
            if(m&&query&&point)*point=L::point(layout_,s,*m,*query);
            return m;
        }
        L::need(L::boundary(layout_,s)&&s.pc<layout_.source.size()&&cap>=0,"literal source boundary");
        auto m=plan_->run(s,cap,layout_.source[s.pc].op==T::Op::halt,query);
        if(!m)return std::nullopt;
        L::need(L::boundary(layout_,m->endpoint),"macro endpoint");
        if(query&&point)*point=std::move(m->point);
        return L::Macro{m->from,std::move(m->endpoint),std::move(m->segments),std::move(m->clock),m->halted};
    }
    L::Macro replay(const G::State& s,const Record& r,
                    const std::optional<Nat>& query=std::nullopt,
                    std::optional<G::State>* point=nullptr)const{
        const Nat cost=recordClock(r);
        auto m=produce(s,cost,query,point);
        require(m&&m->clock==cost&&m->segments==r.first&&m->halted==r.second,"wide canonical macro mismatch");
        return std::move(*m);
    }
public:
    explicit Session(W::Bytes source,L::Packing packing=L::Packing::dense,bool epochs=false,
                     Execution execution=Execution::original)
      :source_(std::move(source)),input_(typed_cfg::decode(source_)),
       layout_(L::compile(input_.program,input_.seed.regs.size(),input_.seed.memory.size(),packing,epochs)),
       state_(L::seed(layout_,input_.seed)),observed_(input_.seed){
        require(L::sourceMatches(layout_,state_,observed_,sites_),"wide seed source relation");
        if(execution==Execution::cached)plan_=std::make_shared<const fractran::source_drain::MacroPlan>(layout_);
    }
    const auto& state()const{return state_;}
    const auto& observed()const{return observed_;}
    const auto& records()const{return records_;}
    const auto& epochs()const{return epochs_;}
    const auto& sites()const{return sites_;}
    const auto& layout()const{return layout_;}
    const auto& clock()const{return clock_;}
    std::size_t segments()const{return segments_;}
    bool stopped()const{return observed_.status!=T::Status::live;}
    bool advance(const Nat& cap){
        require(cap>=0&&width(cap),"wide macro budget");
        if(stopped())return false;
        require(records_.size()<maxMacros,"wide macro count");
        auto m=produce(state_,cap);if(!m)return false;
        accept(std::move(*m));return true;
    }
    bool observe(std::size_t count,const Nat& cap){
        while(count--&&!stopped())if(!advance(cap))return false;
        return true;
    }
    struct SourceBoundary {
        T::State source;
        std::optional<L::EpochHistory> epochs;
        // Source occurrence and literal clock are different coordinates.
        // A zero-clock halt changes the former without changing the latter.
        std::size_t occurrence;
        Nat literalClock;
        G::State valuation;
        L::SiteHistory sites;
    };
    // Reopen source state and identity on ONE checked prefix. Neither
    // is accepted independently of the actual generated valuation.
    std::optional<SourceBoundary> sourceBoundary(std::size_t k)const{
        if(k>records_.size())return std::nullopt;
        auto s=L::seed(layout_,input_.seed);auto t=input_.seed;L::EpochHistory e;L::SiteHistory sites;Nat elapsed=0;
        require(L::sourceMatches(layout_,s,t,sites),"source seed relation");
        if(layout_.epochs)require(L::epochMatches(layout_,s,e),"epoch seed");
        for(std::size_t i=0;i<k;++i){
            require(t.status==T::Status::live,"source prefix after terminal");
            auto m=replay(s,records_[i]);auto next=L::observe(layout_,m,t);
            require(next==T::step(input_.program,t),"source prefix mismatch");
            require(m.clock==L::sourceClock(layout_,t,sites,e),"source prefix independent clock");
            sites=L::siteStep(layout_,std::move(sites),t,next);
            require(L::sourceMatches(layout_,m.endpoint,next,sites),"source prefix full valuation");
            if(layout_.epochs){
                e=L::epochStep(std::move(e),input_.program.at(t.pc).op,next.status);
                require(e.suspended.size()==next.stack.size()&&L::epochMatches(layout_,m.endpoint,e),"epoch prefix");
            }
            elapsed+=m.clock;
            s=std::move(m.endpoint);t=std::move(next);
        }
        return SourceBoundary{std::move(t),layout_.epochs?std::optional<L::EpochHistory>(std::move(e)):std::nullopt,
                              k,std::move(elapsed),std::move(s),std::move(sites)};
    }
    std::optional<T::State> sourcePoint(std::size_t k)const{
        auto p=sourceBoundary(k);
        if(!p)return std::nullopt;
        return std::move(p->source);
    }
    std::optional<L::EpochHistory> epochPoint(std::size_t k)const{
        if(!layout_.epochs)return std::nullopt;
        auto p=sourceBoundary(k);
        return p?std::move(p->epochs):std::nullopt;
    }
    // Valuation point at original successful fraction clock. A zero-step
    // source halt shares the same valuation point; sourcePoint keeps status.
    std::optional<G::State> point(Nat k)const{
        if(k<0||k>clock_)return std::nullopt;
        auto s=L::seed(layout_,input_.seed);
        for(const auto& r:records_){
            const Nat cost=recordClock(r);
            if(k<=cost){
                std::optional<G::State> q;
                (void)replay(s,r,k,&q);
                require(bool(q),"wide point missing");return q;
            }
            auto m=replay(s,r);
            k-=m.clock;s=std::move(m.endpoint);
        }
        return k==0?std::optional<G::State>(s):std::nullopt;
    }
    W::Bytes encode()const{
        auto lim=limits();W::Word w{0,1,-1};auto n=[&](const Nat& x){nat(w,x,lim);};
        // Retain the literal ordered rule table, not just a compiler label.
        // A changed unused rule must also invalidate this checkpoint.
        const auto& table=layout_.base.rules;
        n(table.controls);n(table.scratch+1);n(table.rules.size());
        for(const auto& rule:table.rules){
            n(rule.source);n(rule.target);n(rule.delta.size());
            for(const auto& d:rule.delta){n(d.lane);n(d.count);n(d.consume?1:0);}
        }
        n(records_.size());
        for(const auto& r:records_){
            w.push_back(r.second?1:0);n(r.first.size());
            for(const auto& z:r.first){n(z.word[0]);n(z.word[1]);n(z.repeats);}
        }
        n(clock_);n(state_.pc);n(state_.lanes.size());
        for(const auto& x:state_.lanes)n(fractran::wide::value(x));
        n(static_cast<unsigned>(observed_.status));n(static_cast<unsigned>(observed_.fault));
        auto payload=W::pack(w,lim);
        // Fixed outer schema, exact raw source bytes, one canonical signed
        // trace frame; no duplicate source recoding. Version binds the rule
        // generator and dense/padded chart. Change version on rule changes.
        require(source_.size()<=250004,"source bytes");
        W::Bytes out{'H','F','L','C',static_cast<std::uint8_t>(layout_.epochs?2:1),static_cast<std::uint8_t>(layout_.packing==L::Packing::padded)};
        auto size=static_cast<std::uint32_t>(source_.size());
        for(int i=3;i>=0;--i)out.push_back(static_cast<std::uint8_t>(size>>(8*i)));
        out.insert(out.end(),source_.begin(),source_.end());
        out.insert(out.end(),payload.begin(),payload.end());
        require(out.size()<=maxBytes,"wide checkpoint bytes");
        return out;
    }
    static Session decode(const W::Bytes& bytes,Execution execution=Execution::original){
        require(bytes.size()>=14&&bytes.size()<=maxBytes,"wide checkpoint size");
        require(bytes[0]=='H'&&bytes[1]=='F'&&bytes[2]=='L'&&bytes[3]=='C'&&(bytes[4]==1||bytes[4]==2)&&bytes[5]<=1,"wide checkpoint schema");
        std::size_t len=0;for(std::size_t i=6;i<10;++i)len=(len<<8)|bytes[i];
        require(len<=250004&&len<=bytes.size()-14,"source length");
        Session h(W::Bytes(bytes.begin()+10,bytes.begin()+10+len),
                  bytes[5]?L::Packing::padded:L::Packing::dense,bytes[4]==2,execution);
        auto lim=limits();auto w=W::unpack(W::Bytes(bytes.begin()+10+len,bytes.end()),lim);
        W::Cursor c{w,lim};require(c.take()==0&&c.take()==1&&c.take()==-1,"wide trace schema");
        const auto& table=h.layout_.base.rules;
        require(c.nat()==table.controls&&c.nat()==table.scratch+1&&c.nat()==table.rules.size(),"wide rule table shape");
        for(const auto& rule:table.rules){
            require(c.nat()==rule.source&&c.nat()==rule.target&&c.nat()==rule.delta.size(),"wide rule identity");
            for(const auto& d:rule.delta)
                require(c.nat()==d.lane&&c.nat()==d.count&&c.nat()==(d.consume?1:0),"wide delta identity");
        }
        auto count=small(c,maxMacros);
        while(count--){
            require(!h.stopped(),"trace after terminal");
            auto tag=c.take();require(tag==0||tag==1,"halt tag");
            auto k=small(c,maxSegments-h.segments_);Record r{{},tag==1};r.first.reserve(k);
            while(k--){
                const auto bound=h.layout_.base.rules.rules.size();
                require(bound>0,"empty rule table");
                auto a=small(c,bound-1),b=small(c,bound-1);auto repeat=c.nat();
                require(repeat>0,"nonpositive repetition");r.first.push_back({{a,b},std::move(repeat)});
            }
            h.accept(h.replay(h.state_,r));
        }
        require(c.nat()==h.clock_,"wide clock mismatch");
        require(small(c,h.layout_.base.rules.controls)==h.state_.pc,"wide endpoint control");
        require(small(c,h.state_.lanes.size())==h.state_.lanes.size(),"wide endpoint arity");
        for(const auto& x:h.state_.lanes)require(c.nat()==fractran::wide::value(x),"wide endpoint lane");
        require(c.nat()==static_cast<unsigned>(h.observed_.status)&&
                c.nat()==static_cast<unsigned>(h.observed_.fault),"wide terminal mismatch");
        require(c.p==w.size()&&h.encode()==bytes,"noncanonical wide checkpoint");
        return h;
    }
    void publish(const std::filesystem::path& path,const std::filesystem::path& temp)const{
        const auto bytes=encode();publishBytes(path,temp,std::string(bytes.begin(),bytes.end()));
    }
    static Session read(const std::filesystem::path& path,Execution execution=Execution::original){
        std::ifstream in(path,std::ios::binary);require(bool(in),"wide checkpoint open");
        W::Bytes bytes;char b;while(in.get(b)){require(bytes.size()<maxBytes,"wide checkpoint read bound");bytes.push_back(static_cast<std::uint8_t>(b));}
        require(in.eof()&&!in.bad(),"wide checkpoint read");return decode(bytes,execution);
    }
};
} // namespace dashi::native::wide_cfg
