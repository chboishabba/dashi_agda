#include "literal_continuation_cfg.hpp"
#include <cassert>
#include <iostream>
namespace L=dashi::fractran::literal_continuation;
namespace T=L::T;
namespace G=L::G;
using L::Nat;
T::Row row(T::Op op,std::size_t d=0,std::size_t a=0,std::size_t b=0,
           unsigned literal=0,T::Edge yes={},T::Edge no={}){
    return {op,d,a,b,literal,std::move(yes),std::move(no)};
}
int main(){
    using enum T::Op;
    // Same recursive source fixture as the compact hybrid gate, with
    // distinct call sites and return phi; arithmetic, effects and memory
    // remain owned by the original generated CFG.
    const T::Program program{
        row(call,2,0,0,0,{2,{}},{1,{{1,2},{2,1}}}),
        row(halt),
        row(branchZero,0,0,0,0,{8,{}},{3,{}}),
        row(constant,1,0,0,255,{4,{}}),
        row(add,0,0,1,0,{5,{}}),
        row(call,2,0,0,0,{2,{}},{6,{}}),
        row(emit,0,2,0,0,{7,{}}),
        row(ret,0,2),
        row(constant,0,0,0,42,{9,{}}),
        row(ret,0,0)
    };
    const auto layout=L::compile(program,3,1);
    const auto ruleCount=layout.base.rules.rules.size();
    const auto laneCount=layout.base.rules.scratch+1;
    std::size_t seeds=0,macros=0,calls=0,returns=0,segments=0,points=0,refused=0,wide=0,traps=0;
    Nat total=0,maxClock=0;
    const Nat budget=Nat(1)<<4096;
    for(unsigned depth:{0u,1u,3u,8u,16u,32u,64u}){
        T::State ref;ref.regs={T::Word(depth),T::Word(17),T::Word(9)};
        ref.memory={T::Word(91)};
        auto s=L::seed(layout,ref);
        while(ref.status==T::Status::live){
            const auto before=s;
            auto m=L::step(layout,s,budget);assert(m);
            auto expected=T::step(program,ref);
            assert(L::observe(layout,*m,ref)==expected);
            assert(L::verify(layout,s,*m));
            if(m->clock>0){
                assert(!L::step(layout,s,m->clock-1));assert(s==before);++refused;
                assert(L::point(layout,s,*m,0)==s);
                assert(L::point(layout,s,*m,m->clock)==m->endpoint);points+=2;
            }
            if(program[ref.pc].op==call||program[ref.pc].op==ret){
                auto k=m->clock/2;
                auto x=L::point(layout,s,*m,k),y=L::point(layout,s,*m,k+1);
                assert(x&&y&&G::scan(layout.base.rules,*x).second==y);++points;
                auto bad=*m;++bad.clock;assert(!L::verify(layout,s,bad));++refused;
                if(program[ref.pc].op==call)++calls;else ++returns;
            }
            if(m->clock>std::numeric_limits<std::size_t>::max())++wide;
            if(m->clock>maxClock)maxClock=m->clock;
            total+=m->clock;segments+=m->segments.size();++macros;
            s=std::move(m->endpoint);ref=std::move(expected);
            assert(s.lanes.size()==laneCount&&layout.base.rules.rules.size()==ruleCount);
        }
        assert(ref.status==T::Status::halted&&ref.stack.empty()&&ref.effects.size()==depth);
        assert(ref.regs[1]==T::Word(42)&&ref.regs[2]==T::Word(17)&&ref.memory[0]==T::Word(91));
        assert(dashi::fractran::wide::value(s.lanes[layout.stack])==1);++seeds;
    }
    for(bool inside:{false,true}){
        const T::Program p=inside?T::Program{row(call,0,0,0,0,{1,{}},{1,{}}),row(halt)}:
                                    T::Program{row(ret,0,0)};
        T::State ref;ref.regs={T::Word(7)};auto l=L::compile(p,1,0);auto s=L::seed(l,ref);
        while(ref.status==T::Status::live){
            auto m=L::step(l,s,budget);assert(m);
            auto next=T::step(p,ref);assert(L::observe(l,*m,ref)==next);
            s=std::move(m->endpoint);ref=std::move(next);
        }
        assert(ref.status==T::Status::trapped&&ref.fault==T::Fault::stack);++traps;
    }
    assert(calls==returns&&wide>0&&traps==2);
    std::cout<<"seeds="<<seeds<<" macros="<<macros<<" calls="<<calls<<" returns="<<returns
      <<" rules="<<ruleCount<<" lanes="<<laneCount<<" segments="<<segments<<" points="<<points
      <<" refused="<<refused<<" wide="<<wide<<" traps="<<traps
      <<" max_macro_clock="<<maxClock<<" total_clock="<<total<<"\n";
}
