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
    // Same structural gate as the actual graph, typed and wide emitters.
    const auto generated=G::compile({{G::Kind::input,0,0},{G::Kind::constant,7,0},{G::Kind::add,0,1}},1);
    G::validateGeneratedPairs(generated);
    std::size_t pairRefused=0;
    auto rejectPair=[&](auto change){
        auto bad=generated;change(bad);
        bad.index.assign(bad.controls,{});
        for(std::size_t i=0;i<bad.rules.size();++i)bad.index.at(bad.rules[i].source).push_back(i);
        G::validateLiteralTable(bad); // these are valid literal tables
        try{G::validateGeneratedPairs(bad);}
        catch(const std::invalid_argument&){++pairRefused;return;}
        throw std::logic_error("admitted nonprivate generated stage");
    };
    rejectPair([](auto& x){x.rules.pop_back();});
    rejectPair([](auto& x){std::swap(x.rules[1],x.rules[3]);});
    rejectPair([](auto& x){x.rules[3].target=x.rules[0].target;});
    rejectPair([](auto& x){x.rules[2].source=x.rules[0].target;});
    need(pairRefused==4);
    G::validateGeneratedDrain(generated,0);
    std::size_t drainRefused=0;
    auto rejectDrain=[&](auto change){
        auto bad=generated;change(bad);
        bad.index.assign(bad.controls,{});
        for(std::size_t i=0;i<bad.rules.size();++i)bad.index.at(bad.rules[i].source).push_back(i);
        G::validateGeneratedPairs(bad); // private stages still valid
        try{G::validateGeneratedDrain(bad,0);}
        catch(const std::invalid_argument&){++drainRefused;return;}
        throw std::logic_error("admitted malformed drain block");
    };
    rejectDrain([](auto& x){x.rules[1].delta.push_back({0,1,false});});
    rejectDrain([](auto& x){x.rules[0].delta.push_back({0,1,true});});
    rejectDrain([](auto& x){x.rules[0].delta.front().consume=false;});
    rejectDrain([](auto& x){std::swap(x.rules[0],x.rules[2]);std::swap(x.rules[1],x.rules[3]);});
    rejectDrain([](auto& x){x.rules[4].source=x.rules[0].source;});
    need(drainRefused==5);
    const G::GuardFibres guards{{4,{{16,5,2,256,false,{{5,1,false}}},{18,5,2,0,false,{}}}}};
    G::validateGeneratedGuards(generated,guards);
    std::size_t guardRefused=0;
    auto rejectGuard=[&](auto change){
        auto bad=generated;change(bad);
        bad.index.assign(bad.controls,{});
        for(std::size_t i=0;i<bad.rules.size();++i)bad.index.at(bad.rules[i].source).push_back(i);
        G::validateGeneratedPairs(bad);
        try{G::validateGeneratedGuards(bad,guards);}
        catch(const std::invalid_argument&){++guardRefused;return;}
        throw std::logic_error("admitted malformed guard fibre");
    };
    rejectGuard([](auto& x){x.rules[16].delta[0].count=255;});
    rejectGuard([](auto& x){x.rules[16].delta[1].lane=4;});
    rejectGuard([](auto& x){x.rules[17].delta.push_back({2,256,false});});
    rejectGuard([](auto& x){std::swap(x.rules[16],x.rules[18]);std::swap(x.rules[17],x.rules[19]);});
    need(guardRefused==4);
    const G::DrainSpec firstDrain{0,0,1,{{0,1,true},{6,1,false},{2,1,false}}};
    G::validateGeneratedDrain(generated,firstDrain);
    std::size_t bindingRefused=0;
    for(bool wrongTarget:{false,true}){
        auto bad=generated;
        if(wrongTarget)bad.rules[3].target=2;else bad.rules[0].delta[0].count=2;
        G::validateGeneratedPairs(bad);
        G::validateGeneratedDrain(bad,0); // still well-shaped
        try{G::validateGeneratedDrain(bad,firstDrain);}
        catch(const std::invalid_argument&){++bindingRefused;}
    }
    try{G::validateGeneratedPairs(generated,generated.controls);}
    catch(const std::invalid_argument&){++bindingRefused;}
    need(bindingRefused==3);
    G::GuardFibres complete{{4,{{16,5,2,1,false,{}},{18,5,2,0,false,{}}}}};
    G::validateDescendingGuard(complete,4,1);
    std::size_t coverageRefused=0;
    try{G::validateDescendingGuard(complete,4,2);}
    catch(const std::invalid_argument&){++coverageRefused;}
    auto hidden=generated;hidden.rules[16].delta.push_back({1,1,true});
    auto hiddenContract=guards;hiddenContract[4][0].extra.push_back({1,1,true});
    G::validateGeneratedPairs(hidden);
    try{G::validateGeneratedGuards(hidden,hiddenContract);}
    catch(const std::invalid_argument&){++coverageRefused;}
    need(coverageRefused==2);
    // Exercise actual compiled graph drains at nonzero global ordinals.
    // Construct the expected local chart independently of G::apply and
    // compare all lanes (not just the selected accumulators), global
    // ordinal, indexed selection and integer FRACTRAN realization.
    const G::literal::Realization ambient(generated);
    std::size_t ambientCases=0,ambientEvents=0;
    const std::vector<G::DrainSpec> specs{
        {0,0,1,{{0,1,true},{6,1,false},{2,1,false}}},
        {4,1,2,{{6,1,true},{0,1,false}}},
        {8,2,3,{{1,1,true},{6,1,false},{2,1,false}}},
        {12,3,4,{{6,1,true},{1,1,false}}}
    };
    for(const auto& spec:specs){
        G::validateGeneratedDrain(generated,spec);
        for(unsigned x=0;x<8;++x)for(unsigned seed=0;seed<3;++seed){
            const auto src=spec.effects.front().lane;
            G::State s{spec.source,{}};
            for(std::size_t l=0;l<=generated.scratch;++l)
                s.lanes.push_back(G::word(static_cast<unsigned>((l+seed)%5)));
            s.lanes[src]=G::word(x);
            auto original=s;
            auto step=[&](std::size_t i,const G::State& expected){
                const auto e=G::scan(generated,s);
                need(e.first==i&&e.second&&*e.second==expected);
                need(G::indexed(generated,s)==e);
                const auto z=ambient.scan(ambient.encode(s));
                need(z.first==i&&z.second&&*z.second==ambient.encode(expected));
                s=expected;++ambientEvents;
            };
            for(unsigned j=0;j<x;++j){
                auto t=s;
                t.pc=generated.rules[spec.ordinal].target;
                t.lanes[src].decrement();
                for(std::size_t k=1;k<spec.effects.size();++k)
                    t.lanes[spec.effects[k].lane].increment();
                step(spec.ordinal,t);t.pc=spec.source;step(spec.ordinal+1,t);
            }
            auto t=s;t.pc=generated.rules[spec.ordinal+2].target;
            step(spec.ordinal+2,t);t.pc=spec.target;step(spec.ordinal+3,t);
            need(s.lanes[src].empty());
            for(std::size_t l=0;l<s.lanes.size();++l){
                bool touched=false;for(auto d:spec.effects)if(d.lane==l)touched=true;
                if(!touched)need(s.lanes[l]==original.lanes[l]);
            }
            // The drain's exit is the next stage, not a source halt.
            need(G::scan(generated,s).second.has_value());++ambientCases;
        }
    }
    // Actual guard uses a non-restoring high arm plus wrap witness.
    for(unsigned value:{0u,1u,255u,256u,510u}){
        G::State s{4,std::vector<decltype(G::word(0))>(generated.scratch+1)};
        s.lanes[2]=G::word(value);s.lanes[0]=G::word(9);
        const auto ordinal=value>=256?16u:18u;
        auto t=s;t.pc=generated.rules[ordinal].target;
        if(value>=256){t.lanes[2]=G::word(value-256);t.lanes[5]=G::word(1);}
        auto e=G::scan(generated,s);need(e.first==ordinal&&e.second&&*e.second==t);
        auto z=ambient.scan(ambient.encode(s));
        need(z.first==ordinal&&z.second&&*z.second==ambient.encode(t));
        s=t;t.pc=5;e=G::scan(generated,s);need(e.first==ordinal+1&&e.second&&*e.second==t);
        z=ambient.scan(ambient.encode(s));need(z.first==ordinal+1&&z.second&&*z.second==ambient.encode(t));
        ++ambientCases;ambientEvents+=2;
    }
    need(ambientCases==101&&ambientEvents==874);
    need(cases==75&&refused==11);
    std::cout<<"literal table cases="<<cases<<" refused="<<refused<<" pair_refused="<<pairRefused<<" drain_refused="<<drainRefused<<" guard_refused="<<guardRefused<<" binding_refused="<<bindingRefused<<" coverage_refused="<<coverageRefused<<" ambient_cases="<<ambientCases<<" ambient_events="<<ambientEvents<<"\n";
}
