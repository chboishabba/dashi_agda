#include "wide_cfg_cli.hpp"
#include <cassert>
#include <cstdlib>
namespace H=dashi::native::wide_cfg;
namespace T=H::T;
namespace N=dashi::native;
using H::Nat;
T::Row row(T::Op op,std::size_t d=0,std::size_t a=0,std::size_t b=0,
           unsigned literal=0,T::Edge yes={},T::Edge no={}){
    return {op,d,a,b,literal,std::move(yes),std::move(no)};
}
N::typed_cfg::Input fixture(unsigned depth){
    using enum T::Op;
    N::typed_cfg::Input x;
    x.program={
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
    x.seed.regs={T::Word(depth),T::Word(17),T::Word(9)};x.seed.memory={T::Word(91)};return x;
}
// Compare an accelerated macro to the actual emitted ordered table,
// without asking the accelerator to certify its own expansion. The
// source/trap boundary must be the FIRST one reached, not just an equal
// later endpoint. Explicitly retain the zero-clock source halt.
void checkOriginalMacro(const H::L::Layout& l,H::G::State& g,T::State& source,
                        H::L::EpochHistory& epochs,std::size_t& transitions){
    const Nat cap=100000;
    const auto m=H::L::step(l,g,cap);assert(m);
    auto direct=g;Nat count=0;
    for(const auto& segment:m->segments){
        assert(segment.repeats>0);
        for(Nat j=0;j<segment.repeats;++j){
            for(auto ordinal:segment.word){
                auto event=H::G::scan(l.base.rules,direct);
                assert(event.second&&event.first==ordinal);
                direct=std::move(*event.second);++count;++transitions;
                assert(count<=m->clock);
                if(count<m->clock)
                    assert(direct.pc>=l.source.size()&&!H::L::trapSource(l,direct.pc));
            }
        }
    }
    assert(count==m->clock&&direct==m->endpoint);
    if(count==0){
        assert(m->halted&&l.source[source.pc].op==T::Op::halt);
        assert(!H::G::scan(l.base.rules,g).second);
    }else{
        assert(!m->halted&&(direct.pc<l.source.size()||H::L::trapSource(l,direct.pc)));
        assert(!H::L::step(l,g,count-1));
    }
    if(auto expectedClock=H::L::arithmeticSourceClock(l,source))
        assert(m->clock==*expectedClock);
    const auto op=l.source[source.pc].op;
    auto expected=T::step(l.source,source);
    assert(H::L::observe(l,*m,source)==expected);
    if(l.epochs){
        epochs=H::L::epochStep(epochs,op,expected.status);
        assert(epochs.suspended.size()==expected.stack.size());
        assert(H::L::epochMatches(l,direct,epochs));
    }
    source=std::move(expected);g=std::move(direct);
}
// Exact table parity with the Agda WideAliasedCheckedAdd fixture.
// Compare every row including the unused return network and halt trap.
// Exact parity with the complete formal generation fixture.
void checkGenerationEmitterTable(){
    using enum T::Op;
    const T::Program p={row(call,0,0,0,0,{2,{}},{1,{}}),row(halt),row(ret,0,0)};
    const auto l=H::L::compile(p,1,0,H::L::Packing::dense,true);
    const auto& t=l.base.rules;
    const std::vector<H::G::Rule> expected{
        {3,6,{}},
        {6,5,{}},
        {5,7,{}},
        {7,2,{}},
        {4,9,{}},
        {9,8,{}},
        {8,10,{}},
        {10,1,{}},
        {11,13,{{6,256,true},{7,1,false}}},
        {13,11,{}},
        {11,14,{}},
        {14,12,{}},
        {12,16,{{6,1,true},{0,1,false}}},
        {16,12,{}},
        {12,17,{}},
        {17,15,{}},
        {15,19,{{7,1,true},{6,1,false}}},
        {19,15,{}},
        {15,20,{}},
        {20,18,{}},
        {18,22,{{9,1,true}}},
        {22,21,{}},
        {18,24,{}},
        {24,23,{}},
        {23,26,{{0,1,true}}},
        {26,23,{}},
        {23,27,{}},
        {27,25,{}},
        {25,29,{{8,1,true},{0,1,false}}},
        {29,25,{}},
        {25,30,{}},
        {30,28,{}},
        {28,31,{}},
        {31,4,{}},
        {0,33,{}},
        {33,32,{}},
        {32,35,{{0,1,true},{7,1,false},{8,1,false}}},
        {35,32,{}},
        {32,36,{}},
        {36,34,{}},
        {34,38,{{7,1,true},{0,1,false}}},
        {38,34,{}},
        {34,39,{}},
        {39,37,{}},
        {37,41,{{12,1,true},{7,3,false}}},
        {41,37,{}},
        {37,42,{}},
        {42,40,{}},
        {40,44,{{7,1,true},{12,1,false}}},
        {44,40,{}},
        {40,45,{}},
        {45,43,{}},
        {43,49,{}},
        {49,46,{}},
        {46,50,{{10,1,true}}},
        {50,47,{{10,1,false}}},
        {46,51,{}},
        {51,48,{}},
        {47,53,{{10,2,true},{7,1,false}}},
        {53,47,{}},
        {47,54,{}},
        {54,52,{}},
        {52,56,{{10,1,true},{13,1,false}}},
        {56,52,{}},
        {52,57,{}},
        {57,55,{}},
        {55,59,{{7,1,true},{10,1,false}}},
        {59,55,{}},
        {55,60,{}},
        {60,58,{}},
        {58,62,{{12,1,true},{7,3,false}}},
        {62,58,{}},
        {58,63,{}},
        {63,61,{}},
        {61,65,{{7,1,true},{12,1,false}}},
        {65,61,{}},
        {61,66,{}},
        {66,64,{}},
        {64,68,{{12,1,false}}},
        {68,67,{}},
        {67,70,{{13,1,true},{12,1,false}}},
        {70,67,{}},
        {67,71,{}},
        {71,69,{}},
        {69,72,{}},
        {72,46,{}},
        {48,74,{{11,1,true},{7,1,false},{10,1,false}}},
        {74,48,{}},
        {48,75,{}},
        {75,73,{}},
        {73,77,{{7,1,true},{11,1,false}}},
        {77,73,{}},
        {73,78,{}},
        {78,76,{}},
        {76,80,{{11,1,false}}},
        {80,79,{}},
        {79,82,{{6,1,true},{7,256,false}}},
        {82,79,{}},
        {79,83,{}},
        {83,81,{}},
        {81,85,{{7,1,true},{6,1,false}}},
        {85,81,{}},
        {81,86,{}},
        {86,84,{}},
        {84,88,{{0,1,true},{6,1,false}}},
        {88,84,{}},
        {84,89,{}},
        {89,87,{}},
        {87,91,{}},
        {91,90,{}},
        {90,93,{{8,1,true},{0,1,false}}},
        {93,90,{}},
        {90,94,{}},
        {94,92,{}},
        {92,95,{}},
        {95,3,{}},
        {1,97,{{6,3,true}}},
        {97,96,{{6,3,false}}},
        {2,100,{{6,3,true}}},
        {100,98,{{6,3,false}}},
        {2,101,{}},
        {101,99,{}},
        {98,103,{{0,1,true},{8,1,false}}},
        {103,98,{}},
        {98,104,{}},
        {104,102,{}},
        {102,106,{{10,1,true}}},
        {106,102,{}},
        {102,107,{}},
        {107,105,{}},
        {105,112,{}},
        {112,108,{}},
        {108,114,{{12,3,true},{7,1,false}}},
        {114,108,{}},
        {108,115,{}},
        {115,113,{}},
        {113,117,{{12,1,true},{13,1,false}}},
        {117,113,{}},
        {113,118,{}},
        {118,116,{}},
        {116,120,{{7,1,true},{12,1,false}}},
        {120,116,{}},
        {116,121,{}},
        {121,119,{}},
        {119,122,{{13,2,true}}},
        {122,110,{}},
        {119,123,{{13,1,true}}},
        {123,111,{}},
        {119,124,{}},
        {124,109,{}},
        {110,126,{{10,1,true},{7,2,false}}},
        {126,110,{}},
        {110,127,{}},
        {127,125,{}},
        {125,129,{{7,1,true},{10,1,false}}},
        {129,125,{}},
        {125,130,{}},
        {130,128,{}},
        {128,131,{{10,1,false}}},
        {131,108,{}},
        {111,133,{{10,1,true},{7,2,false}}},
        {133,111,{}},
        {111,134,{}},
        {134,132,{}},
        {132,136,{{7,1,true},{10,1,false}}},
        {136,132,{}},
        {132,137,{}},
        {137,135,{}},
        {135,138,{}},
        {138,108,{}},
        {109,140,{{0,1,true}}},
        {140,109,{}},
        {109,141,{}},
        {141,139,{}},
        {139,142,{}},
        {142,11,{}},
    };
    assert(t.controls==143&&t.scratch+1==14&&t.rules.size()==expected.size());
    for(std::size_t i=0;i<expected.size();++i){
        const auto& a=t.rules[i];const auto& b=expected[i];
        assert(a.source==b.source&&a.target==b.target&&a.delta.size()==b.delta.size());
        for(std::size_t j=0;j<a.delta.size();++j)
            assert(a.delta[j].lane==b.delta[j].lane&&a.delta[j].count==b.delta[j].count&&a.delta[j].consume==b.delta[j].consume);
    }
    // Full original-entry fibre certificate used by the uniform proof.
    for(std::size_t i : {8u,12u,16u,24u,28u,36u,40u,44u,48u,58u,62u,66u,70u,74u,80u,86u,90u,96u,100u,104u,110u,122u,126u,132u,136u,140u,150u,154u,160u,164u,170u}){
        H::G::DrainSpec d{i,expected[i].source,expected[i+3].target,expected[i].delta};
        H::G::validatePrivateDrain(t,d,l.base.source.size());
    }
    const auto inventory=H::G::extractPrivateDrains(t,l.base.source.size());
    assert(inventory.size()==31);
    for(const auto& d:inventory){
        auto wrong=t;wrong.rules[d.ordinal].delta.front().count++;
        bool rejected=false;try{H::G::validateDrainInventory(wrong,inventory,l.base.source.size());}
        catch(const std::invalid_argument&){rejected=true;}
        assert(rejected);
        wrong=t;wrong.rules[d.ordinal+3].delta.push_back({0,1,false});
        rejected=false;try{H::G::validateDrainInventory(wrong,inventory,l.base.source.size());}
        catch(const std::invalid_argument&){rejected=true;}
        assert(rejected);
    }
    assert(l.trapPc[1]==96&&l.trapPc[2]==99);
    for(unsigned x=0;x<256;++x){
        N::typed_cfg::Input input;input.program=p;input.seed.regs={T::Word(x)};
        H::Session s(N::typed_cfg::encode(input),H::L::Packing::dense,true);
        const Nat cap=100000;
        assert(s.advance(cap)&&s.clock()==562+8*x);
        assert(s.observed().pc==2&&s.sites()==H::L::SiteHistory{0});
        assert(s.advance(cap)&&s.clock()==610+16*x);
        assert(s.observed().pc==1&&s.sites().empty());
        assert(s.advance(cap)&&s.clock()==610+16*x&&s.stopped());
        assert(s.epochs().current==0&&s.epochs().next==2&&s.epochs().suspended.empty());
        auto again=H::Session::decode(s.encode());
        assert(again.clock()==s.clock()&&again.observed()==s.observed());
    }

}
void checkWideAliasedTable(){
    using enum T::Op;
    const T::Program p={row(checkedAdd,0,0,0,0,{1,{}}),row(halt)};
    const auto l=H::L::compile(p,1,0,H::L::Packing::dense,false);
    const auto& t=l.base.rules;
    const std::vector<H::G::Rule> expected{
        {2,4,{}},
        {4,3,{}},
        {3,5,{}},
        {5,1,{}},
        {6,8,{{6,256,true},{7,1,false}}},
        {8,6,{}},
        {6,9,{}},
        {9,7,{}},
        {7,11,{{6,1,true},{0,1,false}}},
        {11,7,{}},
        {7,12,{}},
        {12,10,{}},
        {10,14,{{7,1,true},{6,1,false}}},
        {14,10,{}},
        {10,15,{}},
        {15,13,{}},
        {13,17,{}},
        {17,16,{}},
        {0,19,{}},
        {19,18,{}},
        {18,21,{{0,1,true},{7,1,false},{8,1,false}}},
        {21,18,{}},
        {18,22,{}},
        {22,20,{}},
        {20,24,{{7,1,true},{0,1,false}}},
        {24,20,{}},
        {20,25,{}},
        {25,23,{}},
        {23,27,{{0,1,true},{7,1,false},{8,1,false}}},
        {27,23,{}},
        {23,28,{}},
        {28,26,{}},
        {26,30,{{7,1,true},{0,1,false}}},
        {30,26,{}},
        {26,31,{}},
        {31,29,{}},
        {29,35,{{8,256,true}}},
        {35,32,{}},
        {29,36,{}},
        {36,33,{}},
        {32,38,{{8,1,true}}},
        {38,32,{}},
        {32,39,{}},
        {39,37,{}},
        {37,40,{}},
        {40,34,{}},
        {33,42,{{0,1,true}}},
        {42,33,{}},
        {33,43,{}},
        {43,41,{}},
        {41,45,{{8,1,true},{0,1,false}}},
        {45,41,{}},
        {41,46,{}},
        {46,44,{}},
        {44,47,{}},
        {47,2,{}},
        {1,49,{{6,3,true}}},
        {49,48,{{6,3,false}}},
    };
    assert(t.controls==50&&t.scratch+1==10&&t.rules.size()==expected.size());
    for(std::size_t i=0;i<expected.size();++i){
        const auto& a=t.rules[i];const auto& b=expected[i];
        assert(a.source==b.source&&a.target==b.target&&a.delta.size()==b.delta.size());
        for(std::size_t j=0;j<a.delta.size();++j)
            assert(a.delta[j].lane==b.delta[j].lane&&a.delta[j].count==b.delta[j].count&&a.delta[j].consume==b.delta[j].consume);
    }
    // Full original-entry fibre certificate used by the uniform proof.
    for(std::size_t i : {4u,8u,12u,20u,24u,28u,32u,40u,46u,50u}){
        H::G::DrainSpec d{i,expected[i].source,expected[i+3].target,expected[i].delta};
        H::G::validatePrivateDrain(t,d,l.base.source.size());
    }
    const auto inventory=H::G::extractPrivateDrains(t,l.base.source.size());
    assert(inventory.size()==10);
    for(const auto& d:inventory){
        auto wrong=t;wrong.rules[d.ordinal].delta.front().count++;
        bool rejected=false;try{H::G::validateDrainInventory(wrong,inventory,l.base.source.size());}
        catch(const std::invalid_argument&){rejected=true;}
        assert(rejected);
        wrong=t;wrong.rules[d.ordinal+3].delta.push_back({0,1,false});
        rejected=false;try{H::G::validateDrainInventory(wrong,inventory,l.base.source.size());}
        catch(const std::invalid_argument&){rejected=true;}
        assert(rejected);
    }
    assert(l.trapPc[0]==34&&l.trapPc[1]==48);
    std::size_t transitions=0;
    for(unsigned n=0;n<256;++n){
        T::State s;s.regs={T::Word(n)};
        auto g=H::L::seed(l,s);H::L::EpochHistory e;
        const auto before=transitions;
        checkOriginalMacro(l,g,s,e,transitions);
        const auto expectedClock=n<128?14*n+22:12*n-496;
        assert(transitions-before==expectedClock);
        if(n<128){assert(s.status==T::Status::live);checkOriginalMacro(l,g,s,e,transitions);assert(s.status==T::Status::halted);}
        else assert(s.status==T::Status::trapped&&s.fault==T::Fault::overflow);
    }
}
// Exercise the mandatory clock oracle on the remaining original opcodes.
// A modular add and emit preamble give nontrivial previous wrap/effect
// observations before the tested opcode. All phi sources are snapshots.
std::size_t checkOrdinaryClockMacros(){
    using enum T::Op;
    std::size_t transitions=0;
    const std::vector<T::Edge> edges{{3,{}},{3,{{0,1}}},{3,{{0,1},{1,0}}},{3,{{0,0},{1,2},{2,1}}}};
    const std::vector<std::vector<unsigned>> seeds{{0,1,7},{127,129,255},{255,255,0},{0,0,255}};
    for(auto packing:{H::L::Packing::dense,H::L::Packing::padded})
      for(auto op:{constant,add,load,store,jump,branchZero,emit})
      for(const auto& vals:seeds)for(unsigned dst:{0u,1u,2u})for(const auto& edge:edges){
        T::Row tested=row(op,dst,0,1,0,edge);
        switch(op){
        case constant:tested=row(op,dst,0,0,37,edge);break;
        case load:tested=row(op,dst,0,0,0,edge);break;
        case store:tested=row(op,1,dst,0,0,edge);break;
        case branchZero:tested=row(op,0,dst,0,0,edge,{4,{{0,2},{2,0}}});break;
        case emit:tested=row(op,0,dst,0,0,edge);break;
        default:break;
        }
        T::Program p{row(add,2,0,1,0,{1,{}}),row(emit,0,2,0,0,{2,{}}),tested,row(halt),row(halt)};
        T::State source;for(auto v:vals)source.regs.emplace_back(v);
        source.memory={T::Word(11),T::Word(23)};
        auto l=H::L::compile(p,3,2,packing,true);auto g=H::L::seed(l,source);
        H::L::EpochHistory epochs;
        while(source.status==T::Status::live){
            const auto expected=H::L::sourceClock(l,source,{},epochs);
            const auto before=transitions;
            checkOriginalMacro(l,g,source,epochs,transitions);
            assert(Nat(transitions-before)==expected);
        }
        assert(source.status==T::Status::halted);
    }
    return transitions;
}
// Exercise actual original-address descriptors (including no fault arm
// at full byte extent), and reject a valid-shaped wrong cell request.
void checkIndexedEmissionDescriptors(){
    using enum T::Op;
    for(auto packing:{H::L::Packing::dense,H::L::Packing::padded})
      for(auto op:{loadIndexed,storeIndexed})
      for(unsigned extent:{0u,1u,2u,7u,16u,127u,255u,256u}){
        const auto r=op==loadIndexed?row(op,0,0,0,extent,{1,{{0,1},{1,0}}})
                                   :row(op,0,0,0,extent,{1,{{0,1},{1,0}}});
        const auto l=H::L::compile({r,row(halt)},2,256,packing,true);
        assert(l.indexed.size()==1&&l.indexed.front().cells.size()==extent);
        const auto& e=l.indexed.front();
        H::L::validateIndexedEmission(l,e);
        assert(l.base.sourceRows.size()==l.base.source.size()&&l.wideSourceRows.size()==l.source.size());
        assert(l.guardRequests.at(e.dispatch).size()==extent+(extent<256));
        if(extent){
            auto wrong=e;wrong.cells.front().src=wrong.cells.front().dst;
            bool rejected=false;try{H::L::validateIndexedEmission(l,wrong);}
            catch(const std::exception&){rejected=true;}assert(rejected);
        }
    }
}
void checkContinuationRegionDescriptors(){
    using enum T::Op;
    const T::Program program{
        row(callLocal,1,0,1,0,{2,{}},{1,{{0,1},{1,0}}}),
        row(halt),
        row(callLocal,0,1,2,0,{4,{}},{3,{}}),
        row(ret,0,0),row(ret,0,1)
    };
    for(auto packing:{H::L::Packing::dense,H::L::Packing::padded})
      for(bool epochs:{false,true}){
        const auto l=H::L::compile(program,2,2,packing,epochs);
        H::L::validateContinuationEmissions(l);
        auto wrong=l;wrong.callResumes[1]=wrong.callResumes[0];
        bool rejected=false;try{H::L::validateContinuationEmissions(wrong);}
        catch(const std::exception&){rejected=true;}assert(rejected);
        // A different valid-looking phi destination must not pass
        // simply because the retained source edge is unchanged.
        wrong=l;
        const auto resume=wrong.callResumes[0];
        const auto first=wrong.base.sourceRows[resume].first+2;
        wrong.base.rules.rules[first].delta.back().lane=wrong.base.phiBase+1;
        rejected=false;try{H::L::validateContinuationEmissions(wrong);}
        catch(const std::exception&){rejected=true;}assert(rejected);
        wrong=l;wrong.source[2].b=1;
        rejected=false;try{H::L::validateContinuationEmissions(wrong);}
        catch(const std::exception&){rejected=true;}assert(rejected);
        wrong=l;wrong.base.rules.rules[wrong.sharedReturnRows.first].delta.push_back({0,1,false});
        rejected=false;try{H::L::validateContinuationEmissions(wrong);}
        catch(const std::exception&){rejected=true;}assert(rejected);
    }
}
std::size_t checkOriginalMacros(){
    using enum T::Op;
    std::size_t transitions=0;
    for(auto packing:{H::L::Packing::dense,H::L::Packing::padded}){
        // Checked success and overflow, including aliased destination,
        // followed by the real skeleton's simultaneous phi swap.
        for(auto dst:{0u,1u,2u})for(auto a:{0u,1u,127u,255u})for(auto b:{0u,1u,128u,255u}){
            T::Program p={row(checkedAdd,dst,0,1,0,{1,{{0,1},{1,0}}}),row(halt)};
            T::State source;source.regs={T::Word(a),T::Word(b),T::Word(17)};
            auto l=H::L::compile(p,3,0,packing,true);auto g=H::L::seed(l,source);
            H::L::EpochHistory epochs;
            while(source.status==T::Status::live)
                checkOriginalMacro(l,g,source,epochs,transitions);
        }
        // Exact wide indexed clock in the actual compiler, including
        // zero/full extent and aliases of the index with dst/value.
        for(auto op:{loadIndexed,storeIndexed})for(unsigned extent:{0u,1u,2u,4u,256u})
          for(unsigned alias:{0u,1u}){
            std::vector<unsigned> indices{0,1,extent?extent-1:0,std::min(255u,extent),255};
            std::sort(indices.begin(),indices.end());
            indices.erase(std::unique(indices.begin(),indices.end()),indices.end());
            for(auto index:indices){
                const bool load=op==loadIndexed;
                T::Program p={load?row(op,alias,1,0,extent,{1,{}}):
                                     row(op,0,alias,1,extent,{1,{}}),row(halt)};
                T::State source;source.regs={T::Word(9),T::Word(index)};
                for(unsigned j=0;j<extent;++j)source.memory.emplace_back((j*19+23)%256);
                auto l=H::L::compile(p,2,extent,packing,true);auto g=H::L::seed(l,source);
                H::L::EpochHistory epochs;
                std::size_t expected=4;
                if(index<extent){
                    const unsigned word=(index*19+23)%256;
                    const unsigned reg=alias?index:9;
                    expected=load?2*reg+4*word+16:2*word+4*reg+16;
                }
                const auto before=transitions;
                checkOriginalMacro(l,g,source,epochs,transitions);
                assert(transitions-before==expected);
                if(source.status==T::Status::live)
                    checkOriginalMacro(l,g,source,epochs,transitions);
            }
        }
        // Tiny real call/return path, in both stack charts, with live
        // generation issuance/restoration and the final zero-clock halt.
        T::Program p={row(call,0,0,0,0,{2,{}},{1,{}}),row(halt),row(ret)};
        T::State source;source.regs={T::Word(7)};
        auto l=H::L::compile(p,1,0,packing,true);auto g=H::L::seed(l,source);
        H::L::EpochHistory epochs;
        for(int i=0;i<3;++i)checkOriginalMacro(l,g,source,epochs,transitions);
        assert(source.status==T::Status::halted&&epochs.current==0&&epochs.next==2);
    }
    return transitions;
}
int main(int argc,char** argv){try{
    if(argc==3&&std::string_view(argv[1])=="fixture"){
        auto b=N::typed_cfg::encode(fixture(16));std::ofstream o(argv[2],std::ios::binary);
        o.write(reinterpret_cast<const char*>(b.data()),static_cast<std::streamsize>(b.size()));
        assert(o);return 0;
    }
    if(argc>1)return H::cli::run(argc,argv);
    const Nat cap=Nat(1)<<4096;
    checkGenerationEmitterTable();
    checkWideAliasedTable();
    checkIndexedEmissionDescriptors();
    checkContinuationRegionDescriptors();
    const auto originalTransitions=checkOriginalMacros()+checkOrdinaryClockMacros();
    std::size_t histories=0,sourcePoints=0,microPoints=0,refused=0,bytesDense=0,bytesPadded=0,disk=0;
    for(auto packing:{H::L::Packing::dense,H::L::Packing::padded}){
        auto x=fixture(32);auto wire=N::typed_cfg::encode(x);H::Session h(wire,packing);
        const auto initial=h.encode();assert(!h.advance(0)&&h.encode()==initial);++refused;
        assert(h.observe(80,cap)&&!h.stopped()&&!h.observed().stack.empty());
        auto mid=h.encode();auto reopened=H::Session::decode(mid);
        assert(reopened.encode()==mid&&reopened.observed()==h.observed()&&reopened.clock()==h.clock());
        assert(h.clock()>std::numeric_limits<std::size_t>::max());
        const Nat k=h.clock()/2;
        auto a=reopened.point(k),b=reopened.point(k+1);assert(a&&b);
        assert(H::G::scan(h.layout().base.rules,*a).second==b);++microPoints;
        assert(reopened.point(h.clock())==h.state());++microPoints;
        assert(!reopened.point(h.clock()+1));++refused;
        assert(reopened.observe(1000,cap)&&reopened.stopped());
        assert(h.observe(1000,cap)&&h.encode()==reopened.encode());
        auto end=h.encode();auto verified=H::Session::decode(end);
        assert(verified.encode()==end&&verified.observed()==h.observed());
        auto t=x.seed;
        for(std::size_t i=0;i<=h.records().size();++i){
            if(i==0||i==80||i+1>=h.records().size()){assert(verified.sourcePoint(i)==t);++sourcePoints;}
            if(i<h.records().size())t=T::step(x.program,t);
        }
        assert(verified.sourcePoint(h.records().size()-1)->status==T::Status::live);
        assert(verified.sourcePoint(h.records().size())->status==T::Status::halted);
        const auto beforeHalt=verified.sourceBoundary(h.records().size()-1);
        const auto afterHalt=verified.sourceBoundary(h.records().size());
        assert(beforeHalt&&afterHalt);
        assert(beforeHalt->occurrence+1==afterHalt->occurrence);
        assert(beforeHalt->literalClock==afterHalt->literalClock);
        assert(beforeHalt->valuation==afterHalt->valuation);
        assert(beforeHalt->source.status==T::Status::live&&afterHalt->source.status==T::Status::halted);
        assert(verified.point(verified.clock())==verified.state());++microPoints;
        assert(t.regs[1]==T::Word(42)&&t.regs[2]==T::Word(17)&&t.effects.size()==32);
        // Malformed outer schema/packing, truncated and trailing frames.
        auto reject=[&](auto bad){
            try{(void)H::Session::decode(bad);}catch(const std::exception&){++refused;return;}
            throw std::logic_error("corruption accepted");
        };
        auto bad=end;bad[4]=2;reject(bad);
        bad=end;bad[5]^=1;reject(bad);
        bad=end;bad.pop_back();reject(bad);
        bad=end;bad.push_back(0);reject(bad);
        std::size_t len=0;for(std::size_t j=6;j<10;++j)len=(len<<8)|end[j];
        auto lim=H::limits();auto w=H::W::unpack(H::W::Bytes(end.begin()+10+len,end.end()),lim);
        H::W::Cursor c{w,lim};c.p=3;
        auto field=[&](){auto start=c.p;(void)c.nat();return std::pair{start,c.p};};
        auto mutate=[&](std::pair<std::size_t,std::size_t> span,const Nat& replacement){
            auto z=w;H::W::Word replacementWord;H::W::putNat(replacementWord,replacement,lim);
            z.erase(z.begin()+span.first,z.begin()+span.second);
            z.insert(z.begin()+span.first,replacementWord.begin(),replacementWord.end());
            H::W::Bytes out(end.begin(),end.begin()+10+len);auto p=H::W::pack(z,lim);
            out.insert(out.end(),p.begin(),p.end());reject(out);
        };
        auto controls=field();mutate(controls,0);(void)field();(void)field();
        for(const auto& rule:h.layout().base.rules.rules){
            auto q=field();if(&rule==&h.layout().base.rules.rules.back())mutate(q,rule.source+1);
            (void)field();(void)field();
            for(std::size_t j=0;j<rule.delta.size();++j){(void)field();(void)field();(void)field();}
        }
        (void)field();++c.p;(void)field();auto ord=field();mutate(ord,h.layout().base.rules.rules.size());
        (void)field();auto rep=field();mutate(rep,0);
        auto pattern=(std::filesystem::temp_directory_path()/"hf-wide-check.XXXXXX").string();
        auto* p=::mkdtemp(pattern.data());assert(p);std::filesystem::path root(p);
        try{
            auto target=root/"state",tmp=root/"tmp";
            h.publish(target,tmp);auto d=H::Session::read(target);
            assert(d.encode()==end&&!std::filesystem::exists(tmp));++disk;
        }catch(...){std::filesystem::remove_all(root);throw;}
        std::filesystem::remove_all(root);
        if(packing==H::L::Packing::dense)bytesDense=end.size();else bytesPadded=end.size();
        ++histories;
    }
    // Epoch mode is a distinct wire version, same original source program,
    // and independently reconstructed generation history. Resume must be
    // byte-identical to direct execution, including the original rule clock.
    for(auto packing:{H::L::Packing::dense,H::L::Packing::padded}){
        auto x=fixture(9);const auto wire=N::typed_cfg::encode(x);
        H::Session h(wire,packing,true);
        assert(h.epochs().current==0&&h.epochs().next==1);
        const auto initial=h.encode();assert(initial[4]==2);
        assert(!h.advance(0)&&h.encode()==initial);
        assert(h.observe(15,cap)&&!h.stopped()&&!h.epochs().suspended.empty());
        auto mid=h.encode();auto resumed=H::Session::decode(mid);
        assert(resumed.encode()==mid&&resumed.epochs()==h.epochs());
        assert(resumed.epochPoint(0)==H::L::EpochHistory{});
        assert(resumed.epochPoint(h.records().size())==h.epochs());
        const auto p=resumed.sourceBoundary(h.records().size());
        assert(p&&p->source==h.observed()&&p->epochs==h.epochs());
        assert(p->occurrence==h.records().size()&&p->literalClock==h.clock());
        assert(p->valuation==h.state()&&resumed.point(p->literalClock)==p->valuation);
        assert(!resumed.sourceBoundary(h.records().size()+1));
        assert(resumed.observe(1000,cap)&&resumed.stopped());
        assert(h.observe(1000,cap)&&h.encode()==resumed.encode());
        assert(h.epochs().current==0&&h.epochs().next==11&&h.epochs().suspended.empty());
        auto bad=h.encode();bad[4]=1;
        bool rejected=false;try{(void)H::Session::decode(bad);}catch(const std::exception&){rejected=true;}
        assert(rejected);++refused;
        assert(H::Session::decode(h.encode()).epochs()==h.epochs());++histories;
    }
    // Repeated siblings at the same relative depth must receive distinct
    // generations; a retired sibling cannot be mistaken for its replacement.
    {
        using enum T::Op;
        N::typed_cfg::Input x;
        x.program={row(call,0,0,0,0,{3,{}},{1,{}}),
                   row(call,0,0,0,0,{3,{}},{2,{}}),row(halt),row(ret)};
        x.seed.regs={T::Word(7)};
        H::Session h(N::typed_cfg::encode(x),H::L::Packing::dense,true);
        assert(h.advance(cap)&&h.epochs().current==1);
        assert(h.advance(cap)&&h.epochs().current==0&&h.epochs().next==2);
        assert(h.advance(cap)&&h.epochs().current==2&&h.epochs().next==3);
        assert(!H::L::ownerDepth(h.epochs(),1)&&H::L::ownerDepth(h.epochs(),0)==0);
        const auto retired=h.sourceBoundary(2),live=h.sourceBoundary(3);
        assert(retired&&live&&retired->epochs&&live->epochs);
        assert(retired->epochs->current==0&&live->epochs->current==2);
        assert(retired->source.stack.empty()&&live->source.stack.size()==1);
        assert(retired->occurrence==2&&live->occurrence==3);
        assert(retired->literalClock<live->literalClock);
        assert(h.point(retired->literalClock)==retired->valuation);
        assert(h.point(live->literalClock)==live->valuation);
        auto duplicate=*live->epochs;duplicate.suspended.push_back(duplicate.current);
        assert(!H::L::epochInvariant(duplicate)&&!H::L::ownerDepth(duplicate,0));
        auto future=*live->epochs;future.next=future.current;
        assert(!H::L::epochInvariant(future));
        assert(h.observe(2,cap)&&h.stopped()&&h.epochs().next==3);++histories;
    }
    // Nested owned-prefix extents with a shared-suffix write and two
    // different original site codes. No direct expansion of enormous
    // literal frame ranks; checked Session replay and bounded points.
    for(auto packing:{H::L::Packing::dense,H::L::Packing::padded}){
        using enum T::Op;
        for(unsigned value:{0u,1u,7u,255u}){
            N::typed_cfg::Input x;
            x.program={row(callLocal,0,0,1,0,{1,{}},{5,{}}),
                       row(callLocal,0,0,2,0,{2,{}},{4,{}}),
                       row(store,2,0,0,0,{3,{}}),
                       row(ret,0,0),row(ret,0,0),row(halt)};
            x.seed.regs={T::Word(value)};
            x.seed.memory={T::Word(11),T::Word(23),T::Word(91)};
            H::Session s(N::typed_cfg::encode(x),packing,true);
            const std::vector<H::L::SiteHistory> expectedSites{{0},{0,1},{0,1},{0},{},{}};
            for(std::size_t k=0;k<expectedSites.size();++k){
                const auto before=s.clock();
                assert(s.advance(cap));
                assert(s.sites()==expectedSites[k]);
                auto p=s.sourceBoundary(k+1);
                assert(p&&p->occurrence==k+1&&p->literalClock==s.clock());
                assert(p->valuation==s.state()&&p->sites==s.sites());
                assert(p->epochs==s.epochs()&&p->source==s.observed());
                assert(H::L::sourceMatches(s.layout(),s.state(),s.observed(),s.sites()));
                if(k==5)assert(s.clock()==before);
                else assert(s.clock()>before);
                const auto mid=H::Session::decode(s.encode());
                assert(mid.sites()==s.sites()&&mid.epochs()==s.epochs()&&mid.state()==s.state());
            }
            assert(s.stopped()&&s.observed().status==T::Status::halted);
            assert(s.observed().memory==std::vector<T::Word>({T::Word(11),T::Word(23),T::Word(value)}));
            assert(s.epochs().current==0&&s.epochs().next==3&&s.epochs().suspended.empty());
        }
    }
    // Different original call sites can project to the exact same Frame.
    // The ranked source relation must refuse substituting one site code
    // for the other even when every decoded public source field agrees.
    for(auto packing:{H::L::Packing::dense,H::L::Packing::padded}){
        using enum T::Op;
        N::typed_cfg::Input x;
        x.program={row(call,0,0,0,0,{3,{}},{2,{}}),
                   row(call,0,0,0,0,{3,{}},{2,{}}),row(halt),row(ret)};
        x.seed.regs={T::Word(7)};
        H::Session a(N::typed_cfg::encode(x),packing,true);
        x.seed.pc=1;H::Session b(N::typed_cfg::encode(x),packing,true);
        assert(a.advance(cap)&&b.advance(cap));
        assert(a.observed()==b.observed()&&a.epochs()==b.epochs());
        assert(a.sites()==H::L::SiteHistory{0}&&b.sites()==H::L::SiteHistory{1});
        assert(H::L::sourceMatches(a.layout(),a.state(),a.observed(),a.sites()));
        assert(!H::L::sourceMatches(a.layout(),a.state(),a.observed(),b.sites()));
        auto wrong=a.state();wrong.lanes[a.layout().stack]=b.state().lanes[b.layout().stack];
        assert(!H::L::sourceMatches(a.layout(),wrong,a.observed(),a.sites()));
        auto restored=H::Session::decode(a.encode());
        assert(restored.sites()==a.sites()&&restored.sourceBoundary(1)->sites==a.sites());
        assert(restored.advance(cap)&&restored.sites().empty());
    }
    // Zero-clock halt differs from live seed; a source stack fault remains
    // a trap, not a halt. Both must survive the persisted readout.
    for(auto op:{T::Op::halt,T::Op::ret}){
        N::typed_cfg::Input x;x.program={row(op)};x.seed.regs={T::Word(7)};
        H::Session h(N::typed_cfg::encode(x));assert(h.observe(1,cap));
        auto d=H::Session::decode(h.encode());assert(d.observed()==T::step(x.program,x.seed));
        assert(d.sourcePoint(0)==x.seed&&d.sourcePoint(1)==d.observed());sourcePoints+=2;
        if(op==T::Op::halt)assert(d.clock()==0&&d.observed().status==T::Status::halted);
        else assert(d.observed().status==T::Status::trapped);
        ++histories;
    }
    std::cout<<"histories="<<histories<<" source_points="<<sourcePoints<<" micro_points="<<microPoints
      <<" original_transitions="<<originalTransitions<<" refused="<<refused<<" disk="<<disk<<" dense_bytes="<<bytesDense<<" padded_bytes="<<bytesPadded<<"\n";
    return 0;
}catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}}
