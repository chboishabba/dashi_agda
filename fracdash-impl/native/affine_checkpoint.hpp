#pragma once
// Reuse the v36901 token/Counter/program readers; new v36902 affine format.
// Admission validates each segment, not an expanded sequential prefix.
#include "affine_history.hpp"
#include "tape_checkpoint.hpp"
namespace dashi::fractran::affine {
inline void write(std::ostream& o,const History& h){
    using namespace dashi::native;
    require(h.verify(),"invalid affine history");put(o,36902);put(o,2);writeProgram(o,h.engine.program());writeState(o,h.seed);
    put(o,h.segments.size());for(const auto& s:h.segments){put(o,s.repeats);put(o,s.word.size());for(auto i:s.word)put(o,i);}
    put(o,h.clock);writeState(o,h.current);put(o,h.stopped);o<<'\n';require(bool(o),"affine write failed");
}
inline History read(std::istream& in){
    using namespace dashi::native;
    Reader r{in};require(r.number()==36902&&r.number()==2,"wrong affine version or kind");
    auto p=readFractionProgram(r);auto seed=readFraction(r);History h(std::move(p),std::move(seed));
    auto n=r.size();h.segments.reserve(n);while(n--){Segment s;s.repeats=r.number();auto len=r.size();require(len>0&&len<=maxWord,"invalid affine word length");while(len--)s.word.push_back(r.number());h.segments.push_back(std::move(s));}
    h.clock=r.number();h.current=readFraction(r);h.stopped=r.flag();r.end();require(h.verify(),"affine checkpoint mismatch");return h;
}
// Exact ordinal address without materializing repetitions. Call after verify
// when reading an untrusted history. Index k is the attempted transition
// from point k (the terminal no-rule attempt has ordinal program.size()).
inline std::optional<std::size_t> ordinalAt(const History& h,std::size_t k){
    if(k>=h.clock)return std::nullopt;
    for(const auto& s:h.segments){if(s.word.empty()||!s.repeats||s.repeats>std::numeric_limits<std::size_t>::max()/s.word.size())return std::nullopt;auto n=s.word.size()*s.repeats;if(k<n)return s.word[k%s.word.size()];k-=n;}return std::nullopt;
}
} // namespace dashi::fractran::affine
