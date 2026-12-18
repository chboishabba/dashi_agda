#pragma once
// Width-unbounded count extension of graph_fractran_affine.hpp.
// The actual rule engine is supplied by the caller (native graph::scan).
// Exact integer arithmetic on valuations/counts, NOT on the FRACTRAN integer.
// Conway, original FRACDASH leap/cycles, DASHI affine transport.
#include <boost/multiprecision/cpp_int.hpp>
#include <array>
#include <algorithm>
#include <iterator>
#include <map>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <stdexcept>
#include <utility>
#include <vector>
namespace dashi::fractran::wide {
using Nat=boost::multiprecision::cpp_int;
inline Nat value(const auto& c){
    Nat n=0;for(auto i=c.digits().rbegin();i!=c.digits().rend();++i)n=3*n+*i;
    return n;
}
template<class Counter> Counter counter(Nat n){
    if(n<0)throw std::invalid_argument("negative valuation");
    std::vector<std::int8_t> d;
    while(n!=0){
        auto t=(n%3).convert_to<int>();n/=3;
        if(t==2){t=-1;++n;}d.push_back(static_cast<std::int8_t>(t));
    }
    return Counter(std::move(d));
}
struct Segment {
    std::array<std::size_t,2> word{};
    Nat repeats=1;
    bool operator==(const Segment&)const=default;
};
// No earlier same-control rule. One consumed lane by default, or an
// opt-in conjunction of distinct consumed lanes. Arbitrary
// positive small multiplicity; distinct produced lanes. Unique empty
// return edge. These restrictions make the selected guard monotone.
template<class P,class S>
bool cycleShape(const P& p,const S& s,const Segment& w,bool allowMulti=false){
    if(w.word[0]>=p.rules.size()||w.word[1]>=p.rules.size())return false;
    const auto& a=p.rules[w.word[0]];const auto& b=p.rules[w.word[1]];
    if(a.source!=s.pc||a.target==a.source||b.source!=a.target||
       b.target!=a.source||!b.delta.empty())return false;
    std::vector<bool> seen(s.lanes.size());std::size_t consumes=0;
    for(auto d:a.delta){
        if(!d.count||d.lane>=seen.size()||seen[d.lane])return false;
        seen[d.lane]=true;if(d.consume)++consumes;
    }
    if(!consumes||(!allowMulti&&consumes!=1))return false;
    for(std::size_t i=0;i<p.rules.size();++i){
        if(i<w.word[0]&&p.rules[i].source==a.source)return false;
        if(i!=w.word[1]&&p.rules[i].source==b.source)return false;
    }
    return true;
}
template<class P,class S>
std::optional<S> translate(const P& p,const S& s,const Segment& w,const Nat& n,bool allowMulti=false){
    if(n<0||!cycleShape(p,s,w,allowMulti))return std::nullopt;
    S out=s;
    for(auto d:p.rules[w.word[0]].delta){
        Nat x=value(s.lanes[d.lane]),amount=n*d.count;
        if(d.consume)x-=amount;else x+=amount;
        if(x<0)return std::nullopt;
        using Counter=typename decltype(out.lanes)::value_type;
        out.lanes[d.lane]=counter<Counter>(std::move(x));
    }
    return out;
}
template<class P,class S,class Scan>
std::optional<S> play(const P& p,S s,const Segment& w,std::size_t k,Scan scan){
    if(k>2)return std::nullopt;
    for(std::size_t j=0;j<k;++j){
        auto e=scan(p,s);
        if(!e.second||e.first!=w.word[j])return std::nullopt;
        s=std::move(*e.second);
    }
    return s;
}
template<class P,class S,class Scan>
std::optional<S> certify(const P& p,const S& s,const Segment& w,Scan scan,bool allowMulti=false){
    if(w.repeats<=0)return std::nullopt;
    auto first=play(p,s,w,2,scan);if(!first)return std::nullopt;
    if(w.repeats==1)return first;
    if(!cycleShape(p,s,w,allowMulti))return std::nullopt;
    auto last=translate(p,s,w,w.repeats-1,allowMulti),end=translate(p,s,w,w.repeats,allowMulti);
    if(!last||!end)return std::nullopt;
    auto observed=play(p,*last,w,2,scan);
    if(!observed||*observed!=*end)return std::nullopt;
    return end;
}
template<class P,class S,class Scan>
std::optional<S> reopen(const P& p,const S& s,const Segment& w,const Nat& k,Scan scan,bool allowMulti=false){
    if(k<0||k>2*w.repeats||!certify(p,s,w,scan,allowMulti))return std::nullopt;
    if(w.repeats==1)return play(p,s,w,k.convert_to<std::size_t>(),scan);
    auto base=translate(p,s,w,k/2,allowMulti);
    return base?play(p,*base,w,(k%2).convert_to<std::size_t>(),scan):std::nullopt;
}
// Maximal productive repetitions of an admitted two-rule transfer.
template<class P,class S>
std::optional<Nat> count(const P& p,const S& s,const Segment& w,bool allowMulti=false){
    if(!cycleShape(p,s,w,allowMulti))return std::nullopt;
    std::optional<Nat> bound;
    for(auto d:p.rules[w.word[0]].delta)if(d.consume){
        const Nat n=value(s.lanes[d.lane])/d.count;
        if(!bound||n<*bound)bound=n;
    }
    return bound;
}

 // PNP Section 85 original ordinal guard envelope, generalized from unit
 // guards to actual generated multiplicities. Keep legacy Segment and
 // checkpoint policy unchanged. An ordinal word is a hypothesis, not a
 // proof of execution. The footprint constrains boundary valuations;
 // history and original clock remain separate from this consumer quotient.
namespace periodic {
using Threshold=std::pair<std::size_t,Nat>;
using Clause=std::vector<Threshold>;
struct Footprint {
    Clause selected;                  // conjunction of lower bounds
    std::vector<Clause> blocked;      // each conjunction must be false
    bool operator==(const Footprint&)const=default;
};
inline void addBound(Clause& c,std::size_t lane,const Nat& lower){
    auto i=std::lower_bound(c.begin(),c.end(),lane,
        [](const Threshold& a,std::size_t b){return a.first<b;});
    if(i==c.end()||i->first!=lane)c.insert(i,{lane,lower});
    else if(i->second<lower)i->second=lower;
}
inline void canonical(Footprint& f){
    std::sort(f.blocked.begin(),f.blocked.end());
    f.blocked.erase(std::unique(f.blocked.begin(),f.blocked.end()),f.blocked.end());
}
struct Plan {
    std::size_t start=0;
    std::vector<std::size_t> word;
    std::vector<Nat> delta;
    Footprint guard;
};
template<class P>
Plan compile(const P& p,std::size_t start,std::size_t lanes,
             const std::vector<std::size_t>& word){
    if(word.empty()||start>=p.controls||!lanes||lanes-1!=p.scratch)
        throw std::invalid_argument("periodic word shape");
    Plan plan{start,word,std::vector<Nat>(lanes),{}};
    auto pc=start;
    // Only canonical literal tables: repeated same-polarity coordinates
    // aggregate; numerator/denominator cancellation is refused.
    for(std::size_t i=0;i<p.rules.size();++i){
        const auto& r=p.rules[i];
        if(r.source>=p.controls||r.target>=p.controls||r.source==r.target)
            throw std::invalid_argument("periodic control shape");
        std::vector<int> polarity(lanes);
        for(const auto& d:r.delta){
            if(d.lane>=lanes||!d.count)throw std::invalid_argument("periodic lane shape");
            const int sign=d.consume?-1:1;
            if(polarity[d.lane]&&polarity[d.lane]!=sign)
                throw std::invalid_argument("periodic cancellation");
            polarity[d.lane]=sign;
        }
    }
    auto clause=[&](const auto& r){
        std::map<std::size_t,Nat> counts;
        for(const auto& d:r.delta)if(d.consume)counts[d.lane]+=d.count;
        Clause result;
        for(const auto& [lane,n]:counts)result.emplace_back(lane,n-plan.delta[lane]);
        return result;
    };
    for(auto i:word){
        if(i>=p.rules.size()||p.rules[i].source!=pc)
            throw std::invalid_argument("periodic ordinal path");
        const auto& r=p.rules[i];
        for(const auto& [lane,h]:clause(r))addBound(plan.guard.selected,lane,h);
        for(std::size_t j=0;j<i;++j)
            if(p.rules[j].source==pc)plan.guard.blocked.push_back(clause(p.rules[j]));
        for(const auto& d:r.delta)
            if(d.consume)plan.delta[d.lane]-=d.count;else plan.delta[d.lane]+=d.count;
        pc=r.target;
    }
    if(pc!=start)throw std::invalid_argument("periodic open word");
    canonical(plan.guard);return plan;
}
// Separate common obligations from distinct histories. The selected
// lower-bound meet is common; identical blocked conjunctions are common.
// This is partial sharing, not endpoint equality or a history quotient.
struct Split {Footprint common,left,right;};
inline Split factor(const Footprint& a,const Footprint& b){
    Split s;
    for(const auto& x:a.selected){
        auto i=std::lower_bound(b.selected.begin(),b.selected.end(),x.first,
            [](const Threshold& t,std::size_t lane){return t.first<lane;});
        if(i==b.selected.end()||i->first!=x.first)s.left.selected.push_back(x);
        else{
            const Nat h=x.second<i->second?x.second:i->second;
            s.common.selected.emplace_back(x.first,h);
            if(x.second>h)s.left.selected.push_back(x);
            if(i->second>h)s.right.selected.push_back(*i);
        }
    }
    for(const auto& x:b.selected)
        if(std::none_of(a.selected.begin(),a.selected.end(),
            [&](const Threshold& t){return t.first==x.first;}))s.right.selected.push_back(x);
    std::sort(s.right.selected.begin(),s.right.selected.end());
    std::set_intersection(a.blocked.begin(),a.blocked.end(),b.blocked.begin(),b.blocked.end(),
        std::back_inserter(s.common.blocked));
    std::set_difference(a.blocked.begin(),a.blocked.end(),b.blocked.begin(),b.blocked.end(),
        std::back_inserter(s.left.blocked));
    std::set_difference(b.blocked.begin(),b.blocked.end(),a.blocked.begin(),a.blocked.end(),
        std::back_inserter(s.right.blocked));
    return s;
}
struct Interval {Nat lo=0;std::optional<Nat> hi;bool empty=false;};
// Intersect the repeat-number half-lines for a whole conjunction.
// Negative slope uses floor; positive slope uses ceil; k>=0.
inline Interval enabled(const Clause& c,const std::vector<Nat>& e,const std::vector<Nat>& d){
    Interval z;
    for(const auto& [lane,h]:c){
        const Nat gap=h-e.at(lane),v=d.at(lane);
        if(v==0){if(gap>0){z.empty=true;return z;}}
        else if(v>0){
            if(gap>0){const Nat q=(gap+v-1)/v;if(q>z.lo)z.lo=q;}
        }else{
            if(gap>0){z.empty=true;return z;}
            const Nat q=(-gap)/(-v);if(!z.hi||q<*z.hi)z.hi=q;
        }
    }
    if(z.hi&&z.lo>*z.hi)z.empty=true;
    return z;
}
// nullopt means no finite obstruction for THIS word. All guard checks
// use the exact starting valuation and common signed displacement.
inline std::optional<Nat> limit(const Footprint& f,const std::vector<Nat>& e,
                                const std::vector<Nat>& d){
    if(e.size()!=d.size())throw std::invalid_argument("periodic valuation shape");
    for(const auto& x:e)if(x<0)throw std::invalid_argument("negative periodic seed");
    const auto positive=enabled(f.selected,e,d);
    if(positive.empty||positive.lo!=0)return Nat(0);
    std::optional<Nat> n;
    if(positive.hi)n=*positive.hi+1;
    for(const auto& c:f.blocked){
        const auto z=enabled(c,e,d);
        if(!z.empty&&(!n||z.lo<*n))n=z.lo;
    }
    return n;
}
inline std::optional<Nat> meetLimit(const std::optional<Nat>& a,const std::optional<Nat>& b){
    if(!a)return b;
    if(!b)return a;
    return *a<*b?a:b;
}
// Projected drift sufficiency: a guard reads only its own lanes.
// Keep each blocked conjunction whole. If one of its slopes differs,
// move the whole conjunction back to both residual consumers.
inline Split factorProjected(const Plan& a,const Plan& b){
    auto s=factor(a.guard,b.guard);
    if(a.delta.size()!=b.delta.size())throw std::invalid_argument("periodic drift shape");
    auto same=[&](const Threshold& t){return a.delta.at(t.first)==b.delta.at(t.first);};
    Clause keep;
    for(const auto& x:s.common.selected){
        if(same(x))keep.push_back(x);
        else{addBound(s.left.selected,x.first,x.second);addBound(s.right.selected,x.first,x.second);}
    }
    s.common.selected=std::move(keep);
    std::vector<Clause> shared;
    for(const auto& c:s.common.blocked){
        if(std::all_of(c.begin(),c.end(),same))shared.push_back(c);
        else{s.left.blocked.push_back(c);s.right.blocked.push_back(c);}
    }
    s.common.blocked=std::move(shared);
    canonical(s.left);canonical(s.right);
    return s;
}
// Same seed and projected drift on shared clauses suffice. Different
// endpoints, word lengths and original clocks are NEVER identified.
inline std::pair<std::optional<Nat>,std::optional<Nat>> sharedLimits(
    const Plan& a,const Plan& b,const std::vector<Nat>& e){
    if(a.start!=b.start)
        return {limit(a.guard,e,a.delta),limit(b.guard,e,b.delta)};
    const auto s=factorProjected(a,b);
    const auto n=limit(s.common,e,a.delta);
    return {meetLimit(n,limit(s.left,e,a.delta)),meetLimit(n,limit(s.right,e,b.delta))};
}
template<class P,class S>
std::optional<S> reopen(const P& p,const S& seed,const Plan& proposed,
                        const Nat& clock){
    if(clock<0||seed.pc!=proposed.start)return std::nullopt;
    // Recompile from original rule table, not trusted footprint data.
    const auto plan=compile(p,seed.pc,seed.lanes.size(),proposed.word);
    std::vector<Nat> e;for(const auto& x:seed.lanes)e.push_back(value(x));
    const auto n=limit(plan.guard,e,plan.delta);
    const Nat width=plan.word.size(),k=clock/width;
    const Nat rem=clock%width;
    const auto j=rem.convert_to<std::size_t>();
    if(n&&(k>*n||(k==*n&&j)))return std::nullopt;
    S out=seed;
    for(std::size_t i=0;i<e.size();++i)e[i]+=k*plan.delta[i];
    for(std::size_t t=0;t<j;++t){
        const auto& r=p.rules[plan.word[t]];
        for(const auto& d:r.delta)
            if(d.consume)e[d.lane]-=d.count;else e[d.lane]+=d.count;
        out.pc=r.target;
    }
    for(std::size_t i=0;i<e.size();++i){
        if(e[i]<0)return std::nullopt;
        using C=typename decltype(out.lanes)::value_type;
        out.lanes[i]=counter<C>(e[i]);
    }
    return out;
}
} // namespace periodic
} // namespace dashi::fractran::wide
