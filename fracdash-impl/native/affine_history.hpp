#pragma once
// Conway FRACTRAN; prior fast-forward owner: fractran/src/Fractran.hs
// at 6ccc7ccf2acef5a7215b9c0ecaa31ec48d573018 (leap/cycles).
// DASHI application: exact affine fibre guard certificate and clock reopening.
// No integer FRACTRAN product, no counter decode, no oracle.
#include "cfg_network.hpp"
#include <algorithm>
#include <optional>
namespace dashi::fractran::affine {
using Digits=std::vector<std::int8_t>;
inline Digits add(const Digits& a,const Digits& b,int sign=1){
    Digits out;out.reserve(std::max(a.size(),b.size())+1);int carry=0;
    for(std::size_t i=0;i<std::max(a.size(),b.size())||carry;++i){
        int s=carry+(i<a.size()?a[i]:0)+sign*(i<b.size()?b[i]:0);
        int t=s%3;if(t==2)t=-1;if(t==-2)t=1;carry=(s-t)/3;
        out.push_back(static_cast<std::int8_t>(t));
    }
    while(!out.empty()&&out.back()==0)out.pop_back();
    return out;
}
inline Digits countDigits(std::size_t n){
    Digits out;while(n){auto r=n%3;n/=3;if(r==2){out.push_back(-1);++n;}else out.push_back(static_cast<std::int8_t>(r));}return out;
}
inline std::optional<Counter> shift(const Counter& c,int d,std::size_t n){
    // d is bounded by the admitted word size, not by the counter value.
    if(d < -128 || d > 128)return std::nullopt;
    auto mag=countDigits(n);Digits total;unsigned k=static_cast<unsigned>(d<0?-d:d);
    while(k){if(k&1U)total=add(total,mag);k>>=1U;if(k)mag=add(mag,mag);}
    auto out=add(c.digits(),total,d<0?-1:1);
    if(!out.empty()&&out.back()<0)return std::nullopt;
    return Counter(std::move(out));
}
inline bool sameFibre(const State& x,const State& y){return x.pc==y.pc&&x.phase==y.phase;}
struct Segment {std::vector<std::size_t> word;std::size_t repeats=1;};
inline constexpr std::size_t maxWord=128;
inline std::optional<std::pair<int,int>> displacement(const Program& p,const Segment& s){
    if(s.word.empty()||s.word.size()>maxWord||!s.repeats)return std::nullopt;
    int a=0,b=0;for(auto i:s.word){if(i>=p.size())return std::nullopt;switch(p[i].effect){case Effect::growA:++a;break;case Effect::takeA:--a;break;case Effect::growB:++b;break;case Effect::takeB:--b;break;case Effect::keep:break;default:return std::nullopt;}}return std::pair{a,b};
}
inline std::optional<State> translate(const State& s,std::pair<int,int> d,std::size_t n){
    auto a=shift(s.a,d.first,n),b=shift(s.b,d.second,n);if(!a||!b)return std::nullopt;
    return State{s.pc,s.phase,std::move(*a),std::move(*b)};
}
inline std::optional<State> play(const cfg::Indexed& e,State s,const std::vector<std::size_t>& word,std::size_t n){
    for(std::size_t j=0;j<n;++j){auto i=word[j];if(i>=e.program().size()||e.selected(s)!=i)return std::nullopt;s=apply(s,e.program()[i]);}return s;
}
// A repeated word is a translation of the counter coordinates. Every guard
// in a control fibre is constant true, or one counter > 0. For the selected
// ordinal, all earlier same-fibre guards must be false. Every prefix value
// is affine in repetition index; checking both ends proves identical
// positivity/zero and nonnegative prefix values throughout the interval.
inline std::optional<State> certify(const cfg::Indexed& e,const State& seed,const Segment& s){
    auto d=displacement(e.program(),s);if(!d)return std::nullopt;
    auto first=play(e,seed,s.word,s.word.size());if(!first)return std::nullopt;
    if(s.repeats==1)return first;
    if(!sameFibre(seed,*first))return std::nullopt;
    auto last=translate(seed,*d,s.repeats-1);if(!last)return std::nullopt;
    auto end=play(e,*last,s.word,s.word.size());if(!end||!sameFibre(seed,*end))return std::nullopt;
    auto expected=translate(seed,*d,s.repeats);if(!expected||*expected!=*end)return std::nullopt;
    return end;
}
inline std::optional<State> reopen(const cfg::Indexed& e,const State& seed,const Segment& s,std::size_t k){
    if(!certify(e,seed,s)||k/s.word.size()>s.repeats||(k/s.word.size()==s.repeats&&k%s.word.size()))return std::nullopt;
    if(s.repeats==1)return play(e,seed,s.word,k);
    auto d=displacement(e.program(),s);auto base=translate(seed,*d,k/s.word.size());
    return base?play(e,*base,s.word,k%s.word.size()):std::nullopt;
}
struct History {
    cfg::Indexed engine;State seed,current;std::vector<Segment> segments;
    std::size_t clock=0;bool stopped=false;
    History(Program p,State s):engine(std::move(p)),seed(s),current(std::move(s)){}
    void observe(std::size_t budget){
        if(budget>std::numeric_limits<std::size_t>::max()-clock)throw std::length_error("observation clock overflow");
        while(budget&&!stopped){
            State s=current;Segment seg;bool cycle=false;
            const auto limit=std::min(budget,maxWord);
            for(std::size_t j=0;j<limit;++j){
                auto i=engine.selected(s);if(i==engine.program().size())break;
                seg.word.push_back(i);s=apply(s,engine.program()[i]);
                if(sameFibre(current,s)){cycle=true;break;}
            }
            if(seg.word.empty()){
                segments.push_back({{engine.program().size()},1});++clock;--budget;stopped=true;break;
            }
            if(cycle){
                auto cap=budget/seg.word.size();seg.repeats=cap;
                auto end=certify(engine,current,seg);
                if(!end){std::size_t lo=1,hi=cap;while(lo<hi){auto m=lo+(hi-lo)/2+1;seg.repeats=m;if(certify(engine,current,seg))lo=m;else hi=m-1;}seg.repeats=lo;end=certify(engine,current,seg);}
                if(!end)throw std::logic_error("cycle certificate failed");
                s=std::move(*end);
            }
            const auto n=seg.word.size()*seg.repeats;
            segments.push_back(std::move(seg));current=std::move(s);clock+=n;budget-=n;
        }
    }
    std::optional<State> point(std::size_t at)const{
        if(at>clock)return std::nullopt;
        State s=seed;for(const auto& seg:segments){
            if(seg.word.empty()||!seg.repeats||seg.repeats>std::numeric_limits<std::size_t>::max()/seg.word.size())return std::nullopt;
            auto n=seg.word.size()*seg.repeats;
            if(seg.word.size()==1&&seg.word[0]==engine.program().size()){
                if(seg.repeats!=1||engine.selected(s)!=engine.program().size())return std::nullopt;
                return at==0?std::optional<State>(s):std::nullopt;
            }
            if(at<=n)return reopen(engine,s,seg,at);
            auto t=certify(engine,s,seg);if(!t)return std::nullopt;s=std::move(*t);at-=n;
        }return at==0?std::optional<State>(s):std::nullopt;
    }
    bool verify()const{
        State s=seed;std::size_t n=0;bool halt=false;
        for(const auto& seg:segments){
            if(halt||seg.word.empty()||!seg.repeats||seg.repeats>(std::numeric_limits<std::size_t>::max()-n)/seg.word.size())return false;
            if(seg.word.size()==1&&seg.word[0]==engine.program().size()){
                if(seg.repeats!=1||engine.selected(s)!=engine.program().size())return false;
                halt=true;
            }else{auto t=certify(engine,s,seg);if(!t)return false;s=std::move(*t);}
            n+=seg.word.size()*seg.repeats;
        }
        return n==clock&&halt==stopped&&s==current;
    }
};
} // namespace dashi::fractran::affine
