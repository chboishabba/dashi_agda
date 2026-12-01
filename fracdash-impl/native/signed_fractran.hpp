#pragma once
// DASHI native signed-exponent kernel, 2026-12-01.
// Conway FRACTRAN; CM2 ISA: Dudenhefner, FSCD 2022, DOI 10.4230/LIPIcs.FSCD.2022.16.
// DASHI source: HyperfabricBalancedCounterExact and HyperfabricFractranCompilerExact.
// Independent native refinement, not extracted Agda. No integer materialisation
// or modulus in the runtime guard/update path. The original Haskell baseline
// chboishabba/fractran@6ccc7ccf2acef5a7215b9c0ecaa31ec48d573018 remains distinct.
#include <cstdint>
#include <cstddef>
#include <limits>
#include <optional>
#include <stdexcept>
#include <utility>
#include <vector>

namespace dashi::fractran {
class Counter {
    std::vector<std::int8_t> digits_; // low digit first; empty is zero
public:
    Counter() = default;
    explicit Counter(std::vector<std::int8_t> digits) : digits_(std::move(digits)) {
        for (auto x : digits_) if (x < -1 || x > 1) throw std::invalid_argument("not a trit");
        if (!digits_.empty() && digits_.back() != 1) throw std::invalid_argument("noncanonical counter");
    }
    bool empty() const noexcept { return digits_.empty(); }
    const auto& digits() const noexcept { return digits_; }
    void increment() {
        std::size_t i = 0;
        while (i < digits_.size() && digits_[i] == 1) ++i;
        // Allocate before mutating so allocation failure cannot corrupt the state.
        if (i == digits_.size()) digits_.push_back(0);
        for (std::size_t k = 0; k < i; ++k) digits_[k] = -1;
        ++digits_[i];
    }
    void decrement() {
        if (empty()) throw std::logic_error("blocked borrow");
        std::size_t i = 0;
        while (digits_[i] == -1) ++i; // canonical leading +1 guarantees a stop
        for (std::size_t k = 0; k < i; ++k) digits_[k] = 1;
        --digits_[i];
        if (digits_.back() == 0) digits_.pop_back();
    }
    bool operator==(const Counter&) const = default;
};

enum class Phase { boundary, first, second };
enum class Effect { keep, growA, growB, takeA, takeB };
enum class Op { incA, incB, jump, decA, decB, stop };
struct State {
    std::size_t pc = 0;
    Phase phase = Phase::boundary;
    Counter a, b;
    bool operator==(const State&) const = default;
};
struct Instruction { Op op; std::size_t yes = 0, no = 0; };
struct Rule {
    std::size_t source, target;
    Phase from, to;
    Effect effect;
    bool operator==(const Rule&) const = default;
};
using Program = std::vector<Rule>;

inline Program compile(const std::vector<Instruction>& code) {
    Program result;
    auto pair = [&](std::size_t q, Phase m, std::size_t dest, Effect effect) {
        result.push_back({q, q, Phase::boundary, m, effect});
        result.push_back({q, dest, m, Phase::boundary, Effect::keep});
    };
    for (std::size_t q = 0; q < code.size(); ++q) {
        const auto i = code[q];
        switch (i.op) {
            case Op::incA: pair(q, Phase::first, i.yes, Effect::growA); break;
            case Op::incB: pair(q, Phase::first, i.yes, Effect::growB); break;
            case Op::jump: pair(q, Phase::first, i.yes, Effect::keep); break;
            case Op::decA: pair(q, Phase::first, i.yes, Effect::takeA);
                           pair(q, Phase::second, i.no, Effect::keep); break;
            case Op::decB: pair(q, Phase::first, i.yes, Effect::takeB);
                           pair(q, Phase::second, i.no, Effect::keep); break;
            case Op::stop: break;
        }
    }
    return result;
}
inline bool enabled(const State& s, const Rule& r) noexcept {
    return s.pc == r.source && s.phase == r.from &&
           (r.effect != Effect::takeA || !s.a.empty()) &&
           (r.effect != Effect::takeB || !s.b.empty());
}
inline State apply(const State& s, const Rule& r) {
    if (!enabled(s, r)) throw std::logic_error("blocked rule");
    State t = s;
    t.pc = r.target; t.phase = r.to;
    switch (r.effect) {
        case Effect::growA: t.a.increment(); break;
        case Effect::growB: t.b.increment(); break;
        case Effect::takeA: t.a.decrement(); break;
        case Effect::takeB: t.b.decrement(); break;
        case Effect::keep: break;
    }
    return t;
}
struct Receipt {
    State before;
    std::size_t blocked_prefix; // literal prefix of the retained original program
    std::optional<State> after; // none iff every rule is blocked
    bool operator==(const Receipt&) const = default;
};
inline Receipt scan(const Program& p, const State& s) {
    for (std::size_t i = 0; i < p.size(); ++i)
        if (enabled(s, p[i])) return {s, i, apply(s, p[i])};
    return {s, p.size(), std::nullopt};
}
inline bool replay(const Program& p, const Receipt& r) {
    if (r.blocked_prefix > p.size()) return false;
    for (std::size_t i = 0; i < r.blocked_prefix; ++i)
        if (enabled(r.before, p[i])) return false;
    if (!r.after) return r.blocked_prefix == p.size();
    return r.blocked_prefix < p.size() && enabled(r.before, p[r.blocked_prefix]) &&
           apply(r.before, p[r.blocked_prefix]) == *r.after;
}

// A finite observed prefix plus the unchanged program and exact continuation.
// Budget exhaustion is not a verdict of divergence or of halting.
class History {
    const Program program_;
    State current_;
    std::vector<Receipt> events_;
    bool stopped_ = false;
public:
    History(Program p, State seed) : program_(std::move(p)), current_(std::move(seed)) {}
    void observe(std::size_t budget) {
        while (budget-- && !stopped_) {
            auto r = scan(program_, current_);
            if (r.after) {
                State next = *r.after;
                events_.push_back(std::move(r));
                current_ = std::move(next);
            } else {
                events_.push_back(std::move(r));
                stopped_ = true;
            }
        }
    }
    bool stopped() const noexcept { return stopped_; }
    const State& current() const noexcept { return current_; }
    const Program& program() const noexcept { return program_; }
    const std::vector<Receipt>& events() const noexcept { return events_; }
};
} // namespace dashi::fractran
