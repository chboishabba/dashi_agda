#include "wide_cfg_checkpoint.hpp"
#include "graph_fractran_literal.hpp"
#include <cassert>
#include <iostream>
namespace H=dashi::native::wide_cfg;
namespace L=H::L;
namespace T=H::T;
namespace G=H::G;
using H::Nat;
T::Row row(T::Op op,std::size_t d=0,std::size_t a=0,std::size_t b=0,unsigned v=0,T::Edge yes={}){
    return {op,d,a,b,v,std::move(yes),{}};
}
int main(){
    using enum T::Op;
    std::size_t arithmetic=0,indexed=0,success=0,faults=0,budgets=0,points=0,checkpoints=0,literal=0;
    const Nat cap=Nat(1)<<4096;
    auto run=[&](const L::Layout& l,const T::State& seed,bool fail,T::Fault reason,bool testLiteral=false){
        auto s=L::seed(l,seed);auto m=L::step(l,s,cap);assert(m);
        auto want=T::step(l.source,seed);auto got=L::observe(l,*m,seed);assert(want==got);
        if(fail){auto f=seed;f.status=T::Status::trapped;f.fault=reason;
            assert(got==f&&m->endpoint.lanes==s.lanes);++faults;}
        else {assert(got.status==T::Status::live);++success;}
        assert(m->clock>0&&!L::step(l,s,m->clock-1));++budgets;
        auto k=m->clock/2;auto x=L::point(l,s,*m,k),y=L::point(l,s,*m,k+1);
        assert(x&&y&&G::scan(l.base.rules,*x).second==y);++points;
        if(testLiteral){G::literal::Realization z(l.base.rules);auto e=G::scan(l.base.rules,*x);auto f=z.scan(z.encode(*x));
            assert(e.first==f.first&&f.second==z.encode(*y));++literal;}
        return got;
    };
    for(std::size_t dst:{0u,1u,2u}){
        const T::Program p{row(checkedAdd,dst,0,1,0,{1,{{0,2},{2,0}}}),row(halt)};
        const auto l=L::compile(p,3,2);
        for(unsigned a=0;a<256;++a)for(unsigned b:{0u,1u,127u,128u,254u,255u}){
            T::State s;s.regs={T::Word(a),T::Word(b),T::Word(17)};s.memory={T::Word(3),T::Word(5)};
            auto got=run(l,s,a+b>255,T::Fault::overflow,a==1&&b==1);
            if(a+b<=255){auto rs=s.regs;rs[dst]=T::Word(a+b);std::swap(rs[0],rs[2]);assert(got.regs==rs&&got.wraps.empty());}
            ++arithmetic;
        }
    }
    for(unsigned extent:{0u,1u,3u,16u,256u})for(bool load:{false,true}){
        const T::Program p{load?row(loadIndexed,0,0,1,extent,{1,{}}):row(storeIndexed,1,0,0,extent,{1,{}}),row(halt)};
        const auto l=L::compile(p,2,extent+2);
        for(unsigned i=0;i<256;++i){
            T::State s;s.regs={T::Word(i),T::Word(93)};
            for(unsigned j=0;j<extent+2;++j)s.memory.emplace_back((j*7+3)%256);
            auto got=run(l,s,i>=extent,T::Fault::memoryIndex,extent==3&&i==1);
            if(i<extent){auto expected=s;expected.pc=1;if(load)expected.regs[0]=s.memory[1+i];else expected.memory[1+i]=s.regs[0];assert(got==expected);}
            ++indexed;
        }
    }
    for(bool overflow:{false,true}){
        dashi::native::typed_cfg::Input in;
        in.program={row(add,1,0,0,0,{1,{}}),row(emit,0,1,0,0,{2,{}}),
            {call,2,0,0,0,{4,{}},{3,{}}},row(halt),
            overflow?row(checkedAdd,0,0,0,0,{5,{}}):row(storeIndexed,0,0,0,1,{5,{}}),row(ret,0,0)};
        in.seed.regs={T::Word(255),T::Word(0),T::Word(9)};in.seed.memory={T::Word(17)};
        H::Session h(dashi::native::typed_cfg::encode(in));assert(h.observe(3,cap));
        auto before=h.observed();auto bytes=h.encode();assert(!h.advance(0)&&h.encode()==bytes);
        assert(h.advance(cap)&&h.stopped());auto want=before;want.status=T::Status::trapped;
        want.fault=overflow?T::Fault::overflow:T::Fault::memoryIndex;assert(h.observed()==want);
        auto d=H::Session::decode(h.encode());assert(d.observed()==want&&d.encode()==h.encode());
        assert(d.sourcePoint(3)==before&&d.sourcePoint(4)==want);++checkpoints;
    }
    std::size_t invalid=0;for(auto p:{T::Program{row(loadIndexed,0,0,1,2,{0,{}})},T::Program{row(checkedAdd,9,0,0,0,{0,{}})}}){
        try{(void)L::compile(p,1,1);}catch(const std::invalid_argument&){++invalid;}
    }
    assert(invalid==2);
    std::cout<<"arithmetic="<<arithmetic<<" indexed="<<indexed<<" success="<<success<<" faults="<<faults
        <<" budgets="<<budgets<<" points="<<points<<" checkpoints="<<checkpoints<<" literal="<<literal<<" invalid="<<invalid<<'\n';
}
