#include "monster_crt_wide_history.hpp"
#include <iostream>
namespace H=dashi::native::wide_cfg;
namespace T=H::T;
namespace G=H::G;
namespace C=dashi::fractran::monster_crt;
namespace N=dashi::native;
using H::Nat;
static void need(bool x){if(!x)throw std::runtime_error("wide history CRT mismatch");}
static T::Row row(T::Op op,std::size_t d=0,std::size_t a=0,std::size_t b=0,unsigned literal=0,T::Edge yes={},T::Edge no={}){
    return {op,d,a,b,literal,std::move(yes),std::move(no)};
}
// Original recursive fixture from check_wide_cfg_checkpoint.cpp.
static N::typed_cfg::Input fixture(){
    using enum T::Op;
    N::typed_cfg::Input x;
    x.program={row(call,2,0,0,0,{2,{}},{1,{{1,2},{2,1}}}),row(halt),
        row(branchZero,0,0,0,0,{8,{}},{3,{}}),row(constant,1,0,0,255,{4,{}}),
        row(add,0,0,1,0,{5,{}}),row(call,2,0,0,0,{2,{}},{6,{}}),
        row(emit,0,2,0,0,{7,{}}),row(ret,0,2),row(constant,0,0,0,42,{9,{}}),row(ret,0,0)};
    x.seed.regs={T::Word(32),T::Word(17),T::Word(9)};x.seed.memory={T::Word(91)};return x;
}
static Nat oracle(const std::vector<std::size_t>& atlas,std::size_t controls,const G::State& s,const Nat& q){
    Nat n=atlas.at(s.pc)%q;for(std::size_t j=0;j<s.lanes.size();++j){
        Nat z=boost::multiprecision::powm(Nat(atlas.at(controls+j)),dashi::fractran::wide::value(s.lanes[j]),q);n=n*z%q;
    }return n;
}
int main(){
    C::SparseWork work{};std::size_t histories=0,points=0,refused=0;
    for(auto packing:{H::L::Packing::dense,H::L::Packing::padded}){
        H::Session h(N::typed_cfg::encode(fixture()),packing);
        need(h.observe(80,Nat(1)<<4096)&&!h.stopped()&&h.clock()>std::numeric_limits<std::size_t>::max());
        auto wire=h.encode();auto restored=H::Session::decode(wire);C::WideHistoryReadout reader(restored);
        const auto& table=restored.layout().base.rules;auto atlas=G::literal::Realization::checkedAtlas(table);
        Nat k=restored.clock()/2;
        for(const Nat& t:std::vector<Nat>{0,k,k+1,restored.clock()}){
            auto s=restored.point(t);need(bool(s)&&reader.at(t)==*s);
            auto r=reader.readAll(t,work);
            for(std::size_t i=0;i<15;++i){Nat q=C::power(C::primes[i],C::depths[i]);need(r[i]==oracle(atlas,table.controls,*s,q));}
            need(reader.read(t,1,work)==r[1]);++points;
        }
        need(G::scan(table,reader.at(k)).second==reader.at(k+1));
        try{(void)reader.at(restored.clock()+1);need(false);}catch(const std::out_of_range&){++refused;}
        auto bad=wire;bad.pop_back();bool rejected=false;try{(void)H::Session::decode(bad);}catch(const std::exception&){rejected=true;}need(rejected);++refused;
        need(reader.session().encode()==wire);++histories;
    }
    // The original source status survives a zero-clock halt independently
    // of the arithmetic observer, which deliberately sees the same state.
    N::typed_cfg::Input x;x.program={row(T::Op::halt)};x.seed.regs={T::Word(7)};
    H::Session h(N::typed_cfg::encode(x));C::WideHistoryReadout before(h);
    need(h.observe(1,0)&&h.stopped()&&h.clock()==0);C::WideHistoryReadout after(h);
    need(before.readAll(0,work)==after.readAll(0,work));
    need(!before.session().stopped()&&after.session().stopped());
    std::cout<<"histories="<<histories<<" wide_points="<<points<<" lanes="<<work.lanes<<" refused="<<refused<<"\n";
}
