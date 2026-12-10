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
    checkWideAliasedTable();
    const auto originalTransitions=checkOriginalMacros();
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
