#pragma once
// Compiler-facing typed state instance of HyperfabricTypedStateTransportExact.
// Reuses signed Counter; not a second FRACTRAN backend. Fixed u8 word slice,
// finite addressed memory, single argument/result calls; no real I/O.
// Classical CFG/SSA semantics, Conway FRACTRAN, JMD/SFM executable-vector
// direction and DASHI/FRACDASH application weld retain separate attribution.
#include "signed_fractran.hpp"
#include <algorithm>
namespace dashi::fractran::typed {
class Word {
    Counter digits_;
    static const Counter& limit() {
        static const Counter m=[] {Counter c;for(unsigned i=0;i<255;++i)c.increment();return c;}();
        return m;
    }
public:
    Word()=default;
    explicit Word(unsigned n) {
        if(n>255) throw std::invalid_argument("u8 literal");
        while(n--) digits_.increment();
    }
    bool zero() const {return digits_.empty();}
    const Counter& digits() const {return digits_;}
    bool operator==(const Word&) const=default;
    // Exact signed carry/borrow using the existing counter. Deliberately
    // slow unit-add implementation; no performance claim.
    bool add(const Word& other) {
        auto remaining=other.digits_;
        bool wrap=false;
        while(!remaining.empty()){
            remaining.decrement();
            if(digits_==limit()){digits_=Counter{};wrap=true;}
            else digits_.increment();
        }
        return wrap;
    }
};
struct Copy {std::size_t dst,src;bool operator==(const Copy&) const=default;};
struct Edge {
    std::size_t target=0;
    std::vector<Copy> phi;
    bool operator==(const Edge&) const=default;
};
enum class Op { constant, add, load, store, jump, branchZero, call, ret, emit, halt, checkedAdd, loadIndexed, storeIndexed, callLocal };
enum class Status { live, halted, trapped };
enum class Fault { none, pc, registerIndex, memoryIndex, phiDuplicate, stack, literal, opcode, overflow };
struct Row {
    Op op;
    std::size_t dst=0,a=0,b=0;
    unsigned literal=0;
    Edge yes,no;
};
struct Frame {
    Edge resume;
    std::size_t dst;
    std::vector<Word> saved;
    std::vector<Word> savedMemory{}; // owned prefix; shared suffix is not captured
    bool operator==(const Frame&) const=default;
};
struct State {
    std::size_t pc=0;
    std::vector<Word> regs, memory;
    std::vector<Frame> stack;
    std::vector<Word> effects; // logical output only
    std::vector<bool> wraps;
    Status status=Status::live;
    Fault fault=Fault::none;
    bool operator==(const State&) const=default;
};
using Program=std::vector<Row>;
inline void edge(const Program& p,State& s,const Edge& e) {
    if(e.target>=p.size()) throw Fault::pc;
    std::vector<bool> seen(s.regs.size());
    const auto old=s.regs;
    for(const auto& c:e.phi){
        if(c.dst>=old.size()||c.src>=old.size())throw Fault::registerIndex;
        if(seen[c.dst])throw Fault::phiDuplicate;
        seen[c.dst]=true;
        s.regs[c.dst]=old[c.src];
    }
    s.pc=e.target;
}
inline State step(const Program& p,const State& s) {
    if(s.status!=Status::live)return s;
    State t=s;
    auto reg=[&](std::size_t i)->Word&{
        if(i>=t.regs.size())throw Fault::registerIndex;
        return t.regs[i];
    };
    auto mem=[&](std::size_t i)->Word&{
        if(i>=t.memory.size())throw Fault::memoryIndex;
        return t.memory[i];
    };
    try {
        if(s.pc>=p.size())throw Fault::pc;
        const auto& r=p[s.pc];
        switch(r.op){
        case Op::constant:
            if(r.literal>255)throw Fault::literal;
            reg(r.dst)=Word(r.literal);edge(p,t,r.yes);break;
        case Op::add:{
            Word w=reg(r.a),v=reg(r.b);
            const bool wrap=w.add(v);reg(r.dst)=std::move(w);
            t.wraps.push_back(wrap);edge(p,t,r.yes);break;}
        case Op::checkedAdd:{
            Word w=reg(r.a),v=reg(r.b);
            if(w.add(v))throw Fault::overflow;
            reg(r.dst)=std::move(w);edge(p,t,r.yes);break;}
        case Op::loadIndexed:case Op::storeIndexed:{
            const bool load=r.op==Op::loadIndexed;
            const auto base=load?r.b:r.dst;
            const auto& idx=reg(load?r.a:r.b);
            unsigned i=0;for(auto d=idx.digits().digits().rbegin();d!=idx.digits().digits().rend();++d)
                i=static_cast<unsigned>(3*static_cast<int>(i)+*d);
            if(r.literal>256||base>t.memory.size()||r.literal>t.memory.size()-base||i>=r.literal)
                throw Fault::memoryIndex;
            if(load)reg(r.dst)=mem(base+i);else mem(base+i)=reg(r.a);
            edge(p,t,r.yes);break;}
        case Op::load:reg(r.dst)=mem(r.a);edge(p,t,r.yes);break;
        case Op::store:mem(r.dst)=reg(r.a);edge(p,t,r.yes);break;
        case Op::jump:edge(p,t,r.yes);break;
        case Op::branchZero:edge(p,t,reg(r.a).zero()?r.yes:r.no);break;
        case Op::call:case Op::callLocal:{
            if(r.yes.target>=p.size()||r.no.target>=p.size())throw Fault::pc;
            (void)reg(r.dst);Word arg=reg(r.a);
            Frame f{r.no,r.dst,t.regs};
            if(r.op==Op::callLocal){
                if(r.b>t.memory.size())throw Fault::memoryIndex;
                f.savedMemory.assign(t.memory.begin(),t.memory.begin()+r.b);
                std::fill_n(t.memory.begin(),r.b,Word{});
            }
            t.stack.push_back(std::move(f));
            std::fill(t.regs.begin(),t.regs.end(),Word{});
            reg(0)=arg;edge(p,t,r.yes);break;}
        case Op::ret:{
            if(t.stack.empty())throw Fault::stack;
            Word result=reg(r.a);Frame f=std::move(t.stack.back());t.stack.pop_back();
            if(f.savedMemory.size()>t.memory.size())throw Fault::memoryIndex;
            std::copy(f.savedMemory.begin(),f.savedMemory.end(),t.memory.begin());
            t.regs=std::move(f.saved);reg(f.dst)=result;edge(p,t,f.resume);break;}
        case Op::emit:t.effects.push_back(reg(r.a));edge(p,t,r.yes);break;
        case Op::halt:
            if(!t.stack.empty())throw Fault::stack;
            t.status=Status::halted;break;
        default:throw Fault::opcode;
        }
    }catch(Fault f){
        // Failed coupled transport is atomic. No partial memory, phi, or
        // logical effect survives the failed guard.
        t=s;t.status=Status::trapped;t.fault=f;
    }
    return t;
}
struct History {
    const Program program;
    const State seed;
    State current;
    std::vector<std::size_t> path;
    History(Program p,State s):program(std::move(p)),seed(s),current(std::move(s)){}
    void observe(std::size_t budget){
        while(budget--&&current.status==Status::live){
            State next=step(program,current);
            path.push_back(current.pc);current=std::move(next);
        }
    }
    bool replay()const{
        State x=seed;
        for(auto q:path){
            if(x.status!=Status::live||x.pc!=q)return false;
            x=step(program,x);
        }
        return x==current;
    }
};
} // namespace dashi::fractran::typed
