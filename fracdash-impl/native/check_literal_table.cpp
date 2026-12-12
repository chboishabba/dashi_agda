// Regression for the actual shared literal/valuation table contract.
// Conway FRACTRAN and classical prime factorisation; DASHI integration.
#include "graph_fractran_literal.hpp"
#include <iostream>
namespace G=dashi::fractran::graph;
static void need(bool b){if(!b)throw std::logic_error("literal table regression");}
static G::Compiled fixture(){
    G::Compiled c;
    c.controls=3;c.scratch=1;
    c.rules={{0,1,{{0,1,true},{0,1,true},{1,3,false}}},
             {0,2,{}},{1,0,{{0,1,false}}}};
    c.index={{0,1},{2},{}};
    return c;
}
int main(){
    const auto c=fixture();
    const G::literal::Realization literal(c);
    std::size_t cases=0,refused=0;
    for(std::size_t q=0;q<c.controls;++q)
        for(unsigned a=0;a<5;++a)for(unsigned b=0;b<5;++b){
            G::State s{q,{G::word(a),G::word(b)}};
            const auto event=G::scan(c,s);
            need(event==G::indexed(c,s));
            const auto actual=literal.scan(literal.encode(s));
            need(actual.first==event.first);
            need(bool(actual.second)==bool(event.second));
            if(event.second)need(*actual.second==literal.encode(*event.second));
            ++cases;
        }
    auto reject=[&](auto change){
        auto bad=c;change(bad);
        try{const G::literal::Realization badLiteral(bad);(void)badLiteral;}
        catch(const std::invalid_argument&){++refused;return;}
        throw std::logic_error("admitted malformed table");
    };
    reject([](auto& x){x.rules[0].target=0;}); // control cancels
    reject([](auto& x){x.rules[0].delta.push_back({0,1,false});}); // lane cancels
    reject([](auto& x){x.rules[0].delta[0].count=0;});
    reject([](auto& x){x.rules[0].delta[0].lane=2;});
    reject([](auto& x){x.rules[0].target=3;});
    reject([](auto& x){x.rules[0].source=3;});
    reject([](auto& x){std::swap(x.index[0][0],x.index[0][1]);});
    reject([](auto& x){x.index[0].pop_back();});
    reject([](auto& x){x.index[2].push_back(0);});
    reject([](auto& x){x.index.pop_back();});
    reject([](auto& x){x.scratch=std::numeric_limits<std::size_t>::max();});
    need(cases==75&&refused==11);
    std::cout<<"literal table cases="<<cases<<" refused="<<refused<<"\n";
}
