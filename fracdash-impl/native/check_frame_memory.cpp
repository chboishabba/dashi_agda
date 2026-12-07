#include "wide_cfg_checkpoint.hpp"
#include "graph_fractran_literal.hpp"
#include <cassert>
#include <iostream>
namespace H=dashi::native::wide_cfg;
namespace T=H::T;
namespace L=H::L;
using H::Nat;
T::Row row(T::Op op,std::size_t d=0,std::size_t a=0,std::size_t b=0,unsigned v=0,T::Edge yes={},T::Edge no={}){
    return {op,d,a,b,v,std::move(yes),std::move(no)};
}
dashi::native::typed_cfg::Input fixture(unsigned depth,bool fault=false){
    using enum T::Op;
    dashi::native::typed_cfg::Input x;
    x.program={row(callLocal,2,0,2,0,{2,{}},{1,{}}),row(halt),
        row(store,0,0,0,0,{3,{}}),row(constant,1,0,0,1,{4,{}}),
        row(store,1,1,0,0,{5,{}}),row(branchZero,0,0,0,0,{12,{}},{6,{}}),
        row(constant,1,0,0,255,{7,{}}),row(add,0,0,1,0,{8,{}}),
        row(callLocal,2,0,2,0,{2,{}},{9,{}}),row(load,0,0,0,0,{10,{}}),
        row(emit,0,0,0,0,{11,{}}),row(ret,0,2),
        row(load,2,2,0,0,{13,{}}),row(constant,1,0,0,42,{14,{}}),
        row(store,2,1,0,0,{15,{}}),row(ret,0,2)};
    if(fault)x.program[15]=row(loadIndexed,0,1,0,2,{15,{}});
    x.seed.regs={T::Word(depth),T::Word(0),T::Word(9)};
    x.seed.memory={T::Word(91),T::Word(92),T::Word(7)};
    return x;
}
int main(){
    const Nat cap=Nat(1)<<4096;
    std::size_t histories=0,steps=0,points=0,refusals=0,wide=0,faults=0;
    for(auto policy:{L::Packing::dense,L::Packing::padded})for(unsigned depth:{0u,1u,3u,8u,16u,32u})for(bool fault:{false,true}){
        const auto in=fixture(depth,fault);const auto bytes=dashi::native::typed_cfg::encode(in);
        H::Session h(bytes,policy);auto t=in.seed;
        const auto original=h.encode();assert(!h.advance(0)&&h.encode()==original);++refusals;
        while(!h.stopped()){
            const auto old=h.observed();assert(old==t);
            assert(h.advance(cap));t=T::step(in.program,t);assert(h.observed()==t);++steps;
            if(in.program[old.pc].op==T::Op::callLocal){
                assert(t.memory[0].zero()&&t.memory[1].zero()&&t.memory[2]==old.memory[2]);
                assert(t.stack.back().savedMemory==std::vector<T::Word>(old.memory.begin(),old.memory.begin()+2));
            }
            if(h.records().size()==1||h.records().size()==10){
                auto r=H::Session::decode(h.encode());assert(r.observed()==t&&r.encode()==h.encode());
                auto k=h.clock()/2;auto a=r.point(k),b=r.point(k+1);
                assert(a&&b&&H::G::scan(h.layout().base.rules,*a).second==b);++points;
            }
        }
        if(h.clock()>std::numeric_limits<std::size_t>::max())++wide;
        if(fault){
            assert(t.status==T::Status::trapped&&t.fault==T::Fault::memoryIndex);
            assert(t.stack.size()==depth+1&&t.memory[2]==T::Word(42));
            assert(t.stack.front().savedMemory==std::vector<T::Word>({T::Word(91),T::Word(92)}));++faults;
        }else{
            assert(t.status==T::Status::halted&&t.stack.empty()&&t.regs[2]==T::Word(7));
            assert(t.memory==std::vector<T::Word>({T::Word(91),T::Word(92),T::Word(42)}));
            assert(t.effects.size()==depth);
            for(unsigned i=0;i<depth;++i)assert(t.effects[i]==T::Word(i+1));
        }
        auto end=H::Session::decode(h.encode());assert(end.observed()==t&&end.encode()==h.encode());
        assert(end.sourcePoint(end.records().size())==t);++histories;
    }
    // Mixed frame shapes: a normal call does not capture shared memory.
    auto in=fixture(3);in.program[0].op=T::Op::call;in.program[0].b=0;
    H::Session mixed(dashi::native::typed_cfg::encode(in));assert(mixed.observe(1000,cap)&&mixed.stopped());
    assert(mixed.observed().memory==std::vector<T::Word>({T::Word(3),T::Word(1),T::Word(42)}));
    assert(H::Session::decode(mixed.encode()).observed()==mixed.observed());++histories;
    // Malformed owned prefix must be refused statically and trap atomically in the source.
    in.program[0].op=T::Op::callLocal;in.program[0].b=4;
    try{(void)L::compile(in.program,3,3);assert(false);}catch(const std::invalid_argument&){++refusals;}
    auto expected=in.seed;expected.status=T::Status::trapped;expected.fault=T::Fault::memoryIndex;
    assert(T::step(in.program,in.seed)==expected);
    std::cout<<"histories="<<histories<<" steps="<<steps<<" points="<<points<<" refusals="<<refusals
             <<" wide="<<wide<<" faults="<<faults<<'\n';
}
