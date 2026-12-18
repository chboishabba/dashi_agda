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
namespace W=dashi::fractran::wide;
namespace P=W::periodic;
static void checkPeriodic(){
    G::Compiled c;c.controls=4;c.scratch=3;
    c.rules={{0,3,{{3,1,true}}},
        {0,1,{{0,1,true},{0,1,true},{1,3,true},{2,1,true}}},
        {0,2,{{0,2,true},{1,3,true}}},
        {1,0,{{2,1,false}}},{2,0,{}},{3,0,{{3,1,false}}}};
    c.index={{0,1,2},{3},{4},{5}};
    G::validateLiteralTable(c);
    const auto a=P::compile(c,0,4,{1,3}),b=P::compile(c,0,4,{2,4});
    const auto split=P::factor(a.guard,b.guard);
    need(a.delta==b.delta&&split.common.selected.size()==2&&split.common.blocked.size()==1);
    std::size_t cases=0,points=0;
    for(unsigned x=0;x<=16;++x)for(unsigned y=0;y<=16;++y)
    for(unsigned z=0;z<3;++z)for(unsigned w=0;w<2;++w){
        const std::vector<W::Nat> e{x,y,z,w};
        const G::State seed{0,{G::word(x),G::word(y),G::word(z),G::word(w)}};
        const auto both=P::sharedLimits(a,b,e);
        need(both.first==P::limit(a.guard,e,a.delta)&&both.second==P::limit(b.guard,e,b.delta));
        for(const auto* p:{&a,&b}){
            auto cur=seed;std::size_t clock=0;
            for(;;){
                const auto event=G::scan(c,cur);
                if(!event.second||event.first!=p->word[clock%p->word.size()])break;
                ++clock;cur=*event.second;
                auto reopened=P::reopen(c,seed,*p,W::Nat(clock));
                need(reopened&&*reopened==cur);++points;
            }
            const auto n=P::limit(p->guard,e,p->delta);
            need(n&&*n==clock/p->word.size());
            need(!P::reopen(c,seed,*p,(*n)*p->word.size()+1));
        }
        ++cases;
    }
    std::size_t projectedCases=0;
    for(std::size_t axis:{2u,3u,0u}){
        auto different=c;different.rules[4].delta.push_back({axis,1,false});
        const auto l=P::compile(different,0,4,{1,3}),r=P::compile(different,0,4,{2,4});
        const auto common=P::factorProjected(l,r);
        need(l.delta!=r.delta&&common.common.selected.size()==(axis==0?1u:2u));
        need(common.common.blocked.size()==(axis==3?0u:1u));
        for(unsigned x=0;x<=16;++x)for(unsigned y=0;y<=16;++y)
        for(unsigned z=0;z<3;++z)for(unsigned w=0;w<2;++w){
            const std::vector<W::Nat> e{x,y,z,w};
            const auto both=P::sharedLimits(l,r,e);
            need(both.first==P::limit(l.guard,e,l.delta)&&both.second==P::limit(r.guard,e,r.delta));
            ++projectedCases;
        }
    }
    need(projectedCases==5202);
    const W::Nat n=W::Nat(1)<<4096;
    using Counter=dashi::fractran::Counter;
    const G::State huge{0,{W::counter<Counter>(2*n),W::counter<Counter>(3*n),G::word(1),G::word(0)}};
    const auto both=P::sharedLimits(a,b,{2*n,3*n,1,0});
    need(both.first&&*both.first==n&&both.second&&*both.second==0);
    const auto end=P::reopen(c,huge,a,2*n);
    need(end&&end->pc==0&&end->lanes==std::vector<Counter>({G::word(0),G::word(0),G::word(1),G::word(0)}));
    need(!P::reopen(c,huge,a,2*n+1));
    // Earlier rule becomes enabled only when both rising lanes pay it.
    G::Compiled q;q.controls=3;q.scratch=1;
    q.rules={{0,2,{{0,3,true},{1,3,true}}},{0,1,{{0,1,false},{1,1,false}}},{1,0,{}},{2,0,{}}};
    q.index={{0,1},{2},{3}};
    const auto h=P::compile(q,0,2,{1,2});
    for(unsigned x=0;x<5;++x)for(unsigned y=0;y<5;++y){
        const std::vector<W::Nat> e{x,y};
        const auto count=P::limit(h.guard,e,h.delta);
        need(count&&*count==std::max(3-std::min(3u,x),3-std::min(3u,y)));
    }
    std::cout<<"periodic shared cases="<<cases<<" projected cases="<<projectedCases<<" original clock points="<<points<<"\n";
}
int main(){
    checkPeriodic();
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
    // Verify the whole original prefix using one initial demand chart,
    // not fresh exact-state projection at each step.
    std::size_t prefixCases=0,prefixSteps=0;
    for(unsigned n=1;n<=4096;++n){
        G::literal::Integer x=n;
        std::vector<std::size_t> word;
        for(unsigned k=0;k<24;++k){
            const auto e=literal.scan(x);if(!e.second)break;
            word.push_back(e.first);x=*e.second;
        }
        const bool halt=!literal.scan(x).second;
        need(chart.replayPrefix(word,chart.projectPrefix(G::literal::Integer(n),word),halt)==chart.project(x));
        ++prefixCases;prefixSteps+=word.size();
    }
    {
        // Every 3/10 consumes a factor 5; every 2/3 restores control 2.
        // Start 2*5^128 and replay 256 original fractions without
        // reconstructing the literal integer at any intermediate point.
        G::Compiled loop;loop.controls=2;loop.scratch=0;
        loop.rules={{0,1,{{0,1,true}}},{1,0,{}}};loop.index={{0},{1}};
        const G::literal::GuardChart gc(loop);
        const G::State seed{0,{G::word(128)}},end{0,{G::word(0)}};
        std::vector<std::size_t> word;
        for(unsigned i=0;i<128;++i){word.push_back(0);word.push_back(1);}
        const auto demand=gc.prefixModuli(word);
        const auto exponents=gc.repeatedDemandExponents({0,1},128);
        need(exponents==std::vector<G::literal::Integer>({2,1,129}));
        const G::literal::Integer hugeRepeats=G::literal::Integer(1)<<4096;
        const auto large=gc.repeatedDemandExponents({0,1},hugeRepeats);
        need(large[0]==2&&large[1]==1&&large[2]==hugeRepeats+1);
        // Compare expanded and summarized demand for arbitrary proposed
        // words, including words that cannot actually be executed.
        // The summary does NOT grant rule applicability.
        for(const auto& w:std::vector<std::vector<std::size_t>>{{},{0},{1},{0,1},{1,0},{0,0,1}})
            for(unsigned k=0;k<20;++k){
                std::vector<std::size_t> expanded;
                for(unsigned j=0;j<k;++j)expanded.insert(expanded.end(),w.begin(),w.end());
                const auto exact=gc.prefixModuli(expanded);
                const auto compact=gc.repeatedDemandExponents(w,k);
                for(std::size_t j=0;j<exact.size();++j)
                    need(exact[j]==G::literal::power(G::literal::Integer(gc.literal.primes[j]),compact[j].convert_to<unsigned>()));
            }

        need(demand[0]==4&&demand[1]==3&&demand[2]==G::literal::power(5,129));
        need(gc.replayPrefix(word,gc.projectPrefix(seed,word),true)==gc.project(end));
        ++prefixCases;prefixSteps+=word.size();
    }
    auto rejectCRT=[&](auto test){
        try{test();}catch(const std::invalid_argument&){++crtRefused;return;}
        throw std::logic_error("admitted malformed CRT receipt");
    };
    rejectCRT([&]{auto r=chart.project(G::literal::Integer(1));r.pop_back();(void)chart.select(r);});
    rejectCRT([&]{auto r=chart.project(G::literal::Integer(1));r[0]=chart.moduli[0];(void)chart.select(r);});
    rejectCRT([&]{auto r=chart.projectLifted(G::literal::Integer(98),1);(void)chart.advance(1,r);});
    rejectCRT([&]{auto r=chart.projectLifted(G::literal::Integer(98),0);r[0]=-1;(void)chart.advance(0,r);});
    rejectCRT([&]{const std::vector<std::size_t> word{1};(void)chart.replayPrefix(word,chart.projectPrefix(G::literal::Integer(98),word));});
    rejectCRT([&]{const std::vector<std::size_t> word{};(void)chart.replayPrefix(word,chart.projectPrefix(G::literal::Integer(98),word),true);});
    rejectCRT([&]{(void)chart.prefixModuli({chart.requirements.size()});});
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
    need(crtCases==4174&&crtRefused==7&&prefixCases==4097);
    std::cout<<"literal table cases="<<cases<<" refused="<<refused<<" crt_cases="<<crtCases<<" crt_steps="<<crtSteps<<" crt_refused="<<crtRefused<<" prefix_cases="<<prefixCases<<" prefix_steps="<<prefixSteps<<"\n";
}
