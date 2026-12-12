// Regression for the actual shared literal/valuation table contract.
// Conway FRACTRAN and classical prime factorisation; DASHI integration.
#include "graph_fractran_literal.hpp"
#include "wide_affine_transfer.hpp"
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
    const G::literal::GuardChart chart(c);
    need(chart.modulus()==294); // 2 * 3 * 7^2, duplicate consume aggregated
    std::size_t cases=0,refused=0,crtCases=0,crtSteps=0,crtRefused=0;
    for(std::size_t q=0;q<c.controls;++q)
        for(unsigned a=0;a<5;++a)for(unsigned b=0;b<5;++b){
            G::State s{q,{G::word(a),G::word(b)}};
            const auto event=G::scan(c,s);
            need(event==G::indexed(c,s));
            const auto actual=literal.scan(literal.encode(s));
            need(actual.first==event.first);
            need(bool(actual.second)==bool(event.second));
            if(event.second)need(*actual.second==literal.encode(*event.second));
            const auto r=chart.project(s);
            need(r==chart.project(literal.encode(s)));
            need(chart.select(r)==event.first);++crtCases;
            if(event.second){
                const auto lifted=chart.projectLifted(s,event.first);
                need(lifted==chart.projectLifted(literal.encode(s),event.first));
                need(chart.advance(event.first,lifted)==chart.project(*event.second));
                ++crtSteps;
            }
            ++cases;
        }
    // Arbitrary positive literal integer, not just canonical valuation state.
    for(unsigned i=1;i<=4096;++i){
        const G::literal::Integer n=i;
        const auto event=literal.scan(n);
        need(chart.select(chart.project(n))==event.first);++crtCases;
        if(event.second){
            need(chart.advance(event.first,chart.projectLifted(n,event.first))==chart.project(*event.second));
            ++crtSteps;
        }
    }
    // Exact sparse valuation whose literal integer is physically
    // infeasible to materialize. Only modular powers are evaluated.
    {
        using dashi::fractran::wide::counter;
        using dashi::fractran::wide::Nat;
        G::State huge{0,{counter<dashi::fractran::Counter>(Nat(1)<<4096),G::word(3)}};
        const auto event=G::scan(c,huge);need(bool(event.second));
        need(chart.select(chart.project(huge))==event.first);
        need(chart.advance(event.first,chart.projectLifted(huge,event.first))==chart.project(*event.second));
        ++crtCases;++crtSteps;
    }
    // A fixed guard chart is NOT a transition congruence. These two
    // admitted states encode 10 and 250, both equal modulo 30.
    {
        G::Compiled loop;loop.controls=2;loop.scratch=0;
        loop.rules={{0,1,{{0,1,true}}},{1,0,{}}};loop.index={{0},{1}};
        const G::literal::GuardChart gc(loop);
        const G::State x{0,{G::word(1)}},y{0,{G::word(3)}};
        const auto nx=gc.literal.encode(x),ny=gc.literal.encode(y);
        need(nx==10&&ny==250&&gc.modulus()==30);
        need(gc.project(x)==gc.project(y)&&gc.select(gc.project(x))==0);
        const auto a=G::scan(loop,x),b=G::scan(loop,y);
        need(a.second&&b.second&&gc.project(*a.second)!=gc.project(*b.second));
        need(gc.advance(0,gc.projectLifted(x,0))==gc.project(*a.second));
        need(gc.advance(0,gc.projectLifted(y,0))==gc.project(*b.second));
        crtCases+=2;crtSteps+=2;
    }
    auto rejectCRT=[&](auto test){
        try{test();}catch(const std::invalid_argument&){++crtRefused;return;}
        throw std::logic_error("admitted malformed CRT receipt");
    };
    rejectCRT([&]{auto r=chart.project(G::literal::Integer(1));r.pop_back();(void)chart.select(r);});
    rejectCRT([&]{auto r=chart.project(G::literal::Integer(1));r[0]=chart.moduli[0];(void)chart.select(r);});
    rejectCRT([&]{auto r=chart.projectLifted(G::literal::Integer(98),1);(void)chart.advance(1,r);});
    rejectCRT([&]{auto r=chart.projectLifted(G::literal::Integer(98),0);r[0]=-1;(void)chart.advance(0,r);});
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
    need(crtCases==4174&&crtRefused==4);
    std::cout<<"literal table cases="<<cases<<" refused="<<refused<<" crt_cases="<<crtCases<<" crt_steps="<<crtSteps<<" crt_refused="<<crtRefused<<"\n";
}
