// Exact-source native differential gate, not extraction or kernel acceptance.
// Existing typed::step, sparse valuation scan and literal integer scan are
// independent readouts; Conway and standard CFG compilation retain attribution.
#include "typed_cfg_fractran.hpp"
#include "graph_fractran_literal.hpp"
#include <iostream>
#include <random>
namespace C=dashi::fractran::cfg;
namespace G=dashi::fractran::graph;
namespace T=dashi::fractran::typed;
static void need(bool b){if(!b)throw std::runtime_error("typed CFG differential");}
static T::Row row(T::Op op,std::size_t d=0,std::size_t a=0,std::size_t b=0,
                  unsigned literal=0,T::Edge yes={},T::Edge no={}){
    return T::Row{op,d,a,b,literal,std::move(yes),std::move(no)};
}
struct Counts{std::size_t seeds=0,macros=0,micros=0,halts=0,prefixes=0,wraps=0,outputs=0,literal=0,tamper=0,budget=0;};
static void check(const T::Program& p,T::State seed,std::size_t budget,Counts& n,bool literal){
    auto c=C::compile(p,seed.regs.size(),seed.memory.size());
    auto state=C::seed(c,seed);
    auto reference=seed;
    std::optional<G::literal::Realization> realization;
    if(literal)realization.emplace(c.rules);
    ++n.seeds;
    for(std::size_t i=0;i<budget&&reference.status==T::Status::live;++i){
        auto before=state;
        auto r=C::step(c,state,100000,true);need(r.has_value());
        auto& [after,receipt]=*r;
        auto expected=T::step(p,reference);
        auto observed=C::observe(c,after,reference,receipt);
        need(observed==expected);
        need(C::verify(c,before,after,receipt));
        ++n.macros;n.micros+=receipt.ordinals.size();
        if(receipt.wrap&&*receipt.wrap)++n.wraps;
        if(receipt.effect)++n.outputs;
        if(!receipt.ordinals.empty()){
            auto changed=receipt;changed.ordinals[0]=c.rules.rules.size();
            need(!C::verify(c,before,after,changed));++n.tamper;
            need(!C::step(c,before,receipt.ordinals.size()-1));++n.budget;
        }
        if(realization){
            auto z=realization->encode(before);
            auto physical=before;
            for(auto ordinal:receipt.ordinals){
                auto e=G::scan(c.rules,physical);auto f=realization->scan(z);
                need(e.first==ordinal&&f.first==ordinal&&e.second&&f.second);
                physical=std::move(*e.second);z=std::move(*f.second);++n.literal;
            }
            need(physical==after&&z==realization->encode(after));
            if(receipt.halted)need(!realization->scan(z).second);
        }
        state=std::move(after);reference=std::move(expected);
    }
    if(reference.status==T::Status::halted)++n.halts;else ++n.prefixes;
}
int main(){
    Counts n;using O=T::Op;
    // Branch zero / nonzero; the add's destination aliases both operands.
    // Store/load, simultaneous swap, wrap and zero logical output.
    const T::Program p{
        row(O::branchZero,0,0,0,0,{1,{}},{2,{}}),
        row(O::constant,0,0,0,255,{2,{}}),
        row(O::add,0,0,0,0,{3,{{0,1},{1,0}}}),
        row(O::store,0,1,0,0,{4,{}}),
        row(O::load,2,0,0,0,{5,{}}),
        row(O::emit,0,2,0,0,{6,{}}),
        row(O::halt)
    };
    for(auto a:{0u,1u,2u,127u,128u,255u})for(auto b:{0u,1u,255u}){
        T::State s;s.regs={T::Word(a),T::Word(b),T::Word(7)};s.memory={T::Word(3)};
        check(p,s,10,n,a==1&&b==0);
    }
    // True recurrent source control, including self-loop returning to the
    // same source PC. Its internal loops must not end the macro early.
    const T::Program cyc{
        row(O::constant,1,0,0,255,{1,{}}),
        row(O::add,0,0,1,0,{2,{}}),
        row(O::branchZero,0,0,0,0,{3,{}},{1,{}}),
        row(O::halt)
    };
    for(auto a:{0u,1u,2u,9u,255u}){
        T::State s;s.regs={T::Word(a),T::Word(0)};check(cyc,s,20,n,false);
    }
    T::State z;z.regs={T::Word(3)};
    check({row(O::jump,0,0,0,0,{0,{}})},z,8,n,true);
    // Arbitrary cyclic/branching combinations, not just the fixtures.
    std::mt19937 gen(369);
    for(unsigned trial=0;trial<60;++trial){
        T::Program code;const std::size_t len=1+gen()%5;
        for(std::size_t j=0;j<len;++j){
            T::Edge yes{gen()%len,{}},no{gen()%len,{}};
            if(gen()%3==0)yes.phi={{0,1},{1,0}};
            if(gen()%3==0)no.phi={{1,0}};
            auto k=gen()%8;
            switch(k){
                case 0:code.push_back(row(O::constant,gen()%2,0,0,static_cast<unsigned>(gen()%8),std::move(yes)));break;
                case 1:code.push_back(row(O::add,gen()%2,gen()%2,gen()%2,0,std::move(yes)));break;
                case 2:code.push_back(row(O::load,gen()%2,0,0,0,std::move(yes)));break;
                case 3:code.push_back(row(O::store,0,gen()%2,0,0,std::move(yes)));break;
                case 4:code.push_back(row(O::jump,0,0,0,0,std::move(yes)));break;
                case 5:code.push_back(row(O::branchZero,0,gen()%2,0,0,std::move(yes),std::move(no)));break;
                case 6:code.push_back(row(O::emit,0,gen()%2,0,0,std::move(yes)));break;
                default:code.push_back(row(O::halt));break;
            }
        }
        T::State s;s.regs={T::Word(static_cast<unsigned>(gen()%8)),T::Word(static_cast<unsigned>(gen()%8))};
        s.memory={T::Word(static_cast<unsigned>(gen()%8))};check(code,s,12,n,false);
    }
    unsigned refused=0;
    for(const auto& bad:std::vector<T::Program>{
        {},{row(O::call)},{row(O::ret)},{row(O::constant,0,0,0,256)},
        {row(O::jump,0,0,0,0,{1,{}})},
        {row(O::load,0,2)},
        {row(O::jump,0,0,0,0,{0,{{0,0},{0,0}}})}}){
        try{(void)C::compile(bad,1,1);}catch(const std::invalid_argument&){++refused;}
    }
    need(refused==7&&n.halts&&n.prefixes&&n.wraps&&n.outputs&&n.literal&&n.tamper);
    std::cout<<"seeds="<<n.seeds<<" macros="<<n.macros<<" micros="<<n.micros
      <<" halts="<<n.halts<<" live_prefixes="<<n.prefixes<<" wraps="<<n.wraps
      <<" outputs="<<n.outputs<<" literal="<<n.literal<<" tamper="<<n.tamper
      <<" budget="<<n.budget<<" refused="<<refused<<"\n";
}
