#pragma once
// Specialized lift of existing affine_history.hpp to graph copy loops.
// Each repeated word consumes exactly one source valuation and restores
// its control tag. Ordered guard evidence and the original clock survive.
// No expansion of shared graph occurrences or repeated microsteps.
#include "graph_fractran.hpp"
#include "affine_history.hpp"
namespace dashi::fractran::graph::affine_graph {
using Segment=affine::Segment;
inline std::optional<State> play(const Compiled& c,State s,const Segment& w,std::size_t length){
    if(length>w.word.size())return std::nullopt;
    for(std::size_t i=0;i<length;++i){
        auto e=scan(c,s);
        if(!e.second||e.first!=w.word[i])return std::nullopt;
        s=std::move(*e.second);
    }
    return s;
}
// Admission only for the emitted two-rule copy/restore cycle. There is
// exactly one positive guard, no preceding same-control rule, and the
// intermediate tag has exactly one unguarded exit. No claim about
// arbitrary multi-counter guards or arbitrary repeating words.
inline bool cycleShape(const Compiled& c,const State& seed,const Segment& w){
    if(w.word.size()!=2||w.word[0]>=c.rules.size()||w.word[1]>=c.rules.size())return false;
    const auto& a=c.rules[w.word[0]];const auto& b=c.rules[w.word[1]];
    if(a.source!=seed.pc||a.target==a.source||b.source!=a.target||b.target!=a.source||!b.delta.empty())return false;
    std::size_t consumes=0;
    std::vector<bool> seen(seed.lanes.size());
    for(auto d:a.delta){
        if(d.count!=1||d.lane>=seen.size()||seen[d.lane])return false;
        seen[d.lane]=true;if(d.consume)++consumes;
    }
    if(consumes!=1)return false;
    // Reference original global ordinals, not an untrusted index.
    for(std::size_t i=0;i<c.rules.size();++i){
        if(i<w.word[0]&&c.rules[i].source==a.source)return false;
        if(i!=w.word[1]&&c.rules[i].source==b.source)return false;
    }
    return true;
}
inline std::optional<State> translate(const Compiled& c,const State& s,const Segment& w,std::size_t n){
    State out=s;
    for(auto d:c.rules[w.word[0]].delta){
        auto v=affine::shift(s.lanes[d.lane],d.consume?-1:1,n);
        if(!v)return std::nullopt;
        out.lanes[d.lane]=std::move(*v);
    }
    return out;
}
inline std::optional<State> certify(const Compiled& c,const State& s,const Segment& w){
    if(!w.repeats||w.word.size()!=2)return std::nullopt;
    auto first=play(c,s,w,2);if(!first)return std::nullopt;
    if(w.repeats==1)return first;
    if(!cycleShape(c,s,w))return std::nullopt;
    auto last=translate(c,s,w,w.repeats-1);if(!last)return std::nullopt;
    auto end=play(c,*last,w,2);auto expected=translate(c,s,w,w.repeats);
    // The decreasing valuation is positive on the whole interval iff
    // positive at its last start. Other lanes grow, and control is fixed.
    if(!end||!expected||*end!=*expected)return std::nullopt;
    return end;
}
inline std::optional<State> reopen(const Compiled& c,const State& s,const Segment& w,std::size_t k){
    if(!certify(c,s,w)||k/2>w.repeats||(k/2==w.repeats&&k%2))return std::nullopt;
    if(w.repeats==1)return play(c,s,w,k);
    auto t=translate(c,s,w,k/2);
    return t?play(c,*t,w,k%2):std::nullopt;
}
struct History {
    State seed,endpoint;
    std::vector<Segment> segments;
    std::size_t clock=0; // successful original fraction steps; halt separately
    bool stopped=false;
    explicit History(State s):seed(s),endpoint(std::move(s)){}
    void append(const Compiled& c,Segment w){
        if(stopped||w.repeats>(std::numeric_limits<std::size_t>::max()-clock)/2)
            throw std::length_error("graph segment clock");
        auto end=certify(c,endpoint,w);if(!end)throw std::logic_error("graph segment refused");
        auto n=2*w.repeats;segments.push_back(std::move(w));endpoint=std::move(*end);clock+=n;
    }
    bool verify(const Compiled& c)const{
        State s=seed;std::size_t n=0;
        for(const auto& w:segments){
            if(w.repeats>(std::numeric_limits<std::size_t>::max()-n)/2)return false;
            auto t=certify(c,s,w);if(!t)return false;
            s=std::move(*t);n+=2*w.repeats;
        }
        return n==clock&&s==endpoint&&(!stopped||(s.pc==c.halt&&!scan(c,s).second));
    }
    std::optional<State> point(const Compiled& c,std::size_t k)const{
        if(k>clock)return std::nullopt;
        State s=seed;
        for(const auto& w:segments){
            if(w.repeats>std::numeric_limits<std::size_t>::max()/2)return std::nullopt;
            auto n=2*w.repeats;
            if(k<=n)return reopen(c,s,w,k);
            auto t=certify(c,s,w);if(!t)return std::nullopt;s=std::move(*t);k-=n;
        }
        return k==0?std::optional<State>(s):std::nullopt;
    }
};
// Only the physical repetition clock is read as a bounded size_t. All
// value transport uses the native affine signed digit addition donor.
inline std::size_t u8Clock(const Counter& c){
    if(c.digits().size()>6)throw std::logic_error("not an admitted u8 copy count");
    int n=0;
    for(auto i=c.digits().rbegin();i!=c.digits().rend();++i)n=3*n+*i;
    if(n<0||n>255)throw std::logic_error("not an admitted u8 copy count");
    return static_cast<std::size_t>(n);
}
// One complete source add, with all original fraction clocks retained.
// The caller owns the previously verified graph prefix.
inline void advanceOne(const Compiled& c,History& h,std::size_t k){
    if(k>=c.addNodes.size()||h.stopped||h.endpoint.pc!=5*k)
        throw std::logic_error("wrong graph boundary");
    for(std::size_t j=0;j<4;++j){
        auto q=5*k+j,i=20*k+4*j;
        if(h.endpoint.pc!=q)throw std::logic_error("wrong loop boundary");
        auto n=u8Clock(h.endpoint.lanes.at(c.rules.at(i).delta.at(0).lane));
        if(n)h.append(c,{{i,i+1},n});
        h.append(c,{{i+2,i+3},1});
    }
    auto e=indexed(c,h.endpoint);
    if(!e.second||e.first+1>=c.rules.size())throw std::logic_error("wrap selection");
    h.append(c,{{e.first,e.first+1},1});
}
inline History run(const Compiled& c,const std::vector<unsigned>& input){
    History h(seed(c,input));
    for(std::size_t k=0;k<c.addNodes.size();++k)advanceOne(c,h,k);
    if(h.endpoint.pc!=c.halt||scan(c,h.endpoint).second)throw std::logic_error("graph halt");
    h.stopped=true;return h;
}
} // namespace dashi::fractran::graph::affine_graph
