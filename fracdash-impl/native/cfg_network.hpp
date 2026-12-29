#pragma once
// JMD/SFM executable-vector direction; DASHI application of existing signed
// network, Conway FRACTRAN and classical basic-block compiler prior art.
// Source owner: HyperfabricFractranCompilerExact.stepAt / macroCorrect.
#include "signed_fractran.hpp"
#include <map>
#include <string>
namespace dashi::fractran::cfg {
enum class Increment { a,b };
struct Block {
    std::string label;
    std::vector<Increment> body;
    Op terminator; // jump, decA, decB, stop only
    std::string yes,no;
};
struct Origin { std::string block; std::size_t operation; };
struct Lowered {
    std::vector<Instruction> code;
    std::vector<Origin> origins;
    std::map<std::string,std::size_t> entries;
};
inline Lowered lower(const std::vector<Block>& blocks) {
    if(blocks.empty()) throw std::invalid_argument("empty CFG");
    Lowered out;
    std::size_t pc=0;
    for(const auto& b:blocks) {
        if(b.label.empty() || !out.entries.emplace(b.label,pc).second)
            throw std::invalid_argument("duplicate/empty block");
        if(b.body.size()>=std::numeric_limits<std::size_t>::max()-pc)
            throw std::length_error("CFG too large");
        pc+=b.body.size()+1;
    }
    auto target=[&](const std::string& label) {
        auto it=out.entries.find(label);
        if(it==out.entries.end()) throw std::invalid_argument("unknown successor");
        return it->second;
    };
    for(const auto& b:blocks) {
        for(std::size_t i=0;i<b.body.size();++i) {
            out.origins.push_back({b.label,i});
            Op op;
            switch(b.body[i]) {
                case Increment::a: op=Op::incA; break;
                case Increment::b: op=Op::incB; break;
                default: throw std::invalid_argument("invalid increment");
            }
            out.code.push_back({op,out.code.size()+1,0});
        }
        out.origins.push_back({b.label,b.body.size()});
        switch(b.terminator) {
            case Op::jump:
                if(!b.no.empty()) throw std::invalid_argument("extra successor");
                out.code.push_back({Op::jump,target(b.yes),0}); break;
            case Op::decA: case Op::decB:
                out.code.push_back({b.terminator,target(b.yes),target(b.no)}); break;
            case Op::stop:
                if(!b.yes.empty() || !b.no.empty()) throw std::invalid_argument("stop successor");
                out.code.push_back({Op::stop}); break;
            default: throw std::invalid_argument("not a terminator");
        }
    }
    return out;
}
// Index is derived from the immutable original ordered rule list. Skipped
// unrelated rules are disabled by exact control identity, not by heuristics.
class Indexed {
    const Program program_;
    std::map<std::pair<std::size_t,Phase>,std::vector<std::size_t>> fibres_;
public:
    explicit Indexed(Program p):program_(std::move(p)) {
        for(std::size_t i=0;i<program_.size();++i) {
            const auto& r=program_[i]; fibres_[{r.source,r.from}].push_back(i);
        }
    }
    const Program& program() const { return program_; }
    std::size_t selected(const State& s) const {
        auto it=fibres_.find({s.pc,s.phase});
        if(it!=fibres_.end()) for(auto i:it->second)
            if(enabled(s,program_[i])) return i;
        return program_.size();
    }
    Receipt step(const State& s) const {
        auto i=selected(s);
        if(i==program_.size()) return {s,i,std::nullopt};
        return {s,i,apply(s,program_[i])};
    }
};
// Compact finite trace: immutable program + seed + original rule ordinals.
// Reopening uses the reference full scan, including blocked-prefix checks.
// Does not claim unique reverse dynamics from the final state alone.
class CompactHistory {
    Indexed engine_;
    const State seed_;
    State current_;
    std::vector<std::size_t> ordinals_;
    bool stopped_=false;
public:
    CompactHistory(Program p,State seed):engine_(std::move(p)),seed_(seed),current_(std::move(seed)) {}
    void observe(std::size_t budget) {
        while(budget-- && !stopped_) {
            auto r=engine_.step(current_);
            ordinals_.push_back(r.blocked_prefix);
            if(r.after) current_=std::move(*r.after); else stopped_=true;
        }
    }
    const State& current() const {return current_;}
    const auto& ordinals() const {return ordinals_;}
    bool stopped() const {return stopped_;}
    static bool reopen(const Program& p,State seed,const std::vector<std::size_t>& ordinals,
                       const State& endpoint,bool stopped) {
        bool ended=false;
        for(auto i:ordinals) {
            if(ended) return false;
            auto r=scan(p,seed);
            if(r.blocked_prefix!=i || !replay(p,r)) return false;
            if(r.after) seed=std::move(*r.after); else ended=true;
        }
        return seed==endpoint && ended==stopped;
    }
    bool verify() const {return reopen(engine_.program(),seed_,ordinals_,current_,stopped_);}
    const Program& program() const {return engine_.program();}
    const State& seed() const {return seed_;}
    static CompactHistory restore(Program p,State seed,std::vector<std::size_t> ordinals,
                                  State endpoint,bool stopped) {
        if(!reopen(p,seed,ordinals,endpoint,stopped)) throw std::invalid_argument("invalid compact history");
        CompactHistory h(std::move(p),std::move(seed));
        h.ordinals_=std::move(ordinals);h.current_=std::move(endpoint);h.stopped_=stopped;
        return h;
    }
};
} // namespace dashi::fractran::cfg
