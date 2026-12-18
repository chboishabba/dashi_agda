#include "literal_continuation_cfg.hpp"
#include "graph_fractran_literal.hpp"
#include <cassert>
#include <iostream>
#include <string_view>
namespace L=dashi::fractran::literal_continuation;
namespace T=L::T;
namespace G=L::G;
using L::Nat;
T::Row row(T::Op op,std::size_t d=0,std::size_t a=0,std::size_t b=0,
           unsigned literal=0,T::Edge yes={},T::Edge no={}){
    return {op,d,a,b,literal,std::move(yes),std::move(no)};
}
int main(int argc,char** argv){
    assert(argc==1||(argc==2&&std::string_view(argv[1])=="padded"));
    const auto packing=argc==1?L::Packing::dense:L::Packing::padded;
    using enum T::Op;
    // Same recursive source fixture as the compact hybrid gate, with
    // distinct call sites and return phi; arithmetic, effects and memory
    // remain owned by the original generated CFG.
    const T::Program program{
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
    const auto layout=L::compile(program,3,1,packing);
    const auto ruleCount=layout.base.rules.rules.size();
    const auto laneCount=layout.base.rules.scratch+1;
    std::size_t seeds=0,macros=0,calls=0,returns=0,segments=0,points=0,refused=0,wide=0,traps=0;
    Nat total=0,maxClock=0;
    std::size_t maxStackTrits=0;
    const Nat budget=Nat(1)<<4096;
    for(unsigned depth:{0u,1u,3u,8u,16u,32u,64u}){
        T::State ref;ref.regs={T::Word(depth),T::Word(17),T::Word(9)};
        ref.memory={T::Word(91)};
        auto s=L::seed(layout,ref);
        while(ref.status==T::Status::live){
            const auto before=s;
            auto m=L::step(layout,s,budget);assert(m);
            auto expected=T::step(program,ref);
            assert(L::observe(layout,*m,ref)==expected);
            assert(L::verify(layout,s,*m));
            if(m->clock>0){
                assert(!L::step(layout,s,m->clock-1));assert(s==before);++refused;
                assert(L::point(layout,s,*m,0)==s);
                assert(L::point(layout,s,*m,m->clock)==m->endpoint);points+=2;
            }
            if(program[ref.pc].op==call||program[ref.pc].op==ret){
                auto k=m->clock/2;
                auto x=L::point(layout,s,*m,k),y=L::point(layout,s,*m,k+1);
                assert(x&&y&&G::scan(layout.base.rules,*x).second==y);++points;
                auto bad=*m;++bad.clock;assert(!L::verify(layout,s,bad));++refused;
                if(program[ref.pc].op==call)++calls;else ++returns;
            }
            if(m->clock>std::numeric_limits<std::size_t>::max())++wide;
            if(m->clock>maxClock)maxClock=m->clock;
            total+=m->clock;segments+=m->segments.size();++macros;
            s=std::move(m->endpoint);ref=std::move(expected);
            maxStackTrits=std::max(maxStackTrits,s.lanes[layout.stack].digits().size());
            assert(s.lanes.size()==laneCount&&layout.base.rules.rules.size()==ruleCount);
        }
        assert(ref.status==T::Status::halted&&ref.stack.empty()&&ref.effects.size()==depth);
        assert(ref.regs[1]==T::Word(42)&&ref.regs[2]==T::Word(17)&&ref.memory[0]==T::Word(91));
        assert(dashi::fractran::wide::value(s.lanes[layout.stack])==1);++seeds;
    }
    for(bool inside:{false,true}){
        const T::Program p=inside?T::Program{row(call,0,0,0,0,{1,{}},{1,{}}),row(halt)}:
                                    T::Program{row(ret,0,0)};
        T::State ref;ref.regs={T::Word(7)};auto l=L::compile(p,1,0,packing);auto s=L::seed(l,ref);
        while(ref.status==T::Status::live){
            auto m=L::step(l,s,budget);assert(m);
            auto next=T::step(p,ref);assert(L::observe(l,*m,ref)==next);
            s=std::move(m->endpoint);ref=std::move(next);
        }
        assert(ref.status==T::Status::trapped&&ref.fault==T::Fault::stack);++traps;
    }
    // Variable frame extent, exact suffix restoration and local edit.
    // Use the actual native rank packing; do not inject the edited rank
    // into a running history before reference authority is implemented.
    {
        const T::Program mixed{row(call,0,0,0,0,{1,{}},{1,{}}),
            row(callLocal,0,0,2,0,{2,{}},{2,{}}),row(halt)};
        const auto l=L::compile(mixed,3,2,packing);
        Nat rank=1;
        auto push=[&](std::size_t site,const std::vector<unsigned>& mem,const std::vector<unsigned>& regs){
            for(auto v:mem)rank=rank*l.wordRadix+v;
            for(auto v:regs)rank=rank*l.wordRadix+v;
            rank=rank*l.siteRadix+site;
        };
        push(1,{9,10},{1,2,3});push(0,{},{4,5,6});push(1,{11,12},{7,8,9});
        for(std::size_t d=0;d<3;++d){
            const auto v=L::reopenAncestor(l,rank,d);assert(v&&L::closeAncestor(*v)==rank);
            assert(L::ancestorWord(l,*v,false,0)==(d==0?7u:d==1?4u:1u));
            assert(!L::ancestorWord(l,*v,false,3));
        }
        assert(!L::reopenAncestor(l,rank,3));
        assert(!L::replaceAncestorWord(l,rank,1,true,0,42));
        const auto edited=L::replaceAncestorWord(l,rank,2,true,1,42);assert(edited);
        const auto before=L::reopenAncestor(l,rank,2),after=L::reopenAncestor(l,*edited,2);
        assert(before&&after&&before->prefix==after->prefix&&before->suffix==after->suffix&&before->site==after->site);
        assert(L::ancestorWord(l,*after,true,0)==9u&&L::ancestorWord(l,*after,true,1)==42u);
        assert(L::replaceAncestorWord(l,*edited,2,true,1,10)==rank);
        assert(!L::replaceAncestorWord(l,rank,2,true,1,256));
        // The detached receiver executes only original ordered rule pairs.
        // Compare its endpoint with the independent numeric zipper, and
        // verify refusal restores the input rank, not a partial traversal.
        for(bool memory:{false,true})for(std::size_t offset:{0u,1u,2u,3u}){
            auto [edit,ports]=L::compileAncestorEdit(mixed,3,2,memory,offset,packing);
            for(std::size_t d:{0u,1u,2u,3u,7u})for(unsigned v:{0u,42u,255u,256u}){
                T::State input;input.regs={T::Word(19),T::Word(27),T::Word(33)};
                input.memory={T::Word(71),T::Word(81)};
                auto initial=L::seed(edit,input);initial.pc=ports.entry;
                initial.lanes[edit.stack]=dashi::fractran::wide::counter<decltype(initial.lanes)::value_type>(rank);
                initial.lanes[ports.depth]=dashi::fractran::wide::counter<decltype(initial.lanes)::value_type>(Nat(d));
                initial.lanes[ports.value]=dashi::fractran::wide::counter<decltype(initial.lanes)::value_type>(Nat(v));
                auto cur=initial;Nat clock=0;std::size_t iterations=0;
                while(cur.pc!=ports.success&&cur.pc!=ports.failure){
                    assert(++iterations<100000);
                    auto e=G::scan(edit.base.rules,cur);
                    assert(e.second&&e.first+1<edit.base.rules.rules.size());
                    dashi::fractran::wide::Segment w{{e.first,e.first+1},1};
                    if(auto count=dashi::fractran::wide::count(edit.base.rules,cur,w);count&&*count>0)w.repeats=*count;
                    auto out=dashi::fractran::wide::certify(edit.base.rules,cur,w,G::scan);assert(out);
                    auto first=dashi::fractran::wide::reopen(edit.base.rules,cur,w,Nat(1),G::scan);
                    assert(first&&first==e.second);
                    clock+=2*w.repeats;assert(clock<=budget);cur=std::move(*out);
                }
                const auto expected=L::replaceAncestorWord(l,rank,d,memory,offset,v);
                assert((cur.pc==ports.success)==bool(expected));
                assert(dashi::fractran::wide::value(cur.lanes[edit.stack])==(expected?*expected:rank));
                assert(cur.lanes[ports.depth].empty()&&cur.lanes[ports.suffix].empty());
                for(std::size_t j=0;j<cur.lanes.size();++j)
                    if(j!=edit.stack&&j!=ports.depth&&j!=ports.suffix)assert(cur.lanes[j]==initial.lanes[j]);
                assert(clock>0);++points;
            }
        }
        ++points;
    }
    // Actual generated call rules establish identity. Detached edit inputs
    // are injected only into private request ports for this regression,
    // NOT as a source-language loan admission or live session mutation.
    {
        const T::Program nested{
            row(callLocal,0,0,2,0,{1,{}},{3,{}}),
            row(call,0,0,0,0,{2,{}},{4,{}}),row(ret),row(halt),row(ret)};
        for(bool memory:{false,true})for(std::size_t offset:{0u,1u,2u}){
            auto [l,p]=L::compileGenerationEdit(nested,2,2,memory,offset,packing);
            T::State t;t.regs={T::Word(7),T::Word(11)};
            t.memory={T::Word(31),T::Word(47)};
            auto s=L::seed(l,t);L::EpochHistory epochs;
            for(unsigned k=0;k<2;++k){
                auto m=L::step(l,s,budget);assert(m);
                auto next=T::step(nested,t);
                epochs=L::epochStep(epochs,nested[t.pc].op,next.status);
                assert(L::epochMatches(l,m->endpoint,epochs)&&L::observe(l,*m,t)==next);
                t=std::move(next);s=std::move(m->endpoint);
            }
            assert(epochs.current==2&&epochs.suspended.size()==2);
            // Exercise the actual generated two-consume equality pair
            // at a synthetic intermediate state. This is a local rule
            // regression, not an admitted source activation.
            {
                namespace W=dashi::fractran::wide;
                const auto& table=l.base.rules;
                bool found=false;
                for(std::size_t i=0;i+1<table.rules.size();++i){
                    const auto& r=table.rules[i];const auto& back=table.rules[i+1];
                    if(r.delta.size()!=2||!r.delta[0].consume||!r.delta[1].consume||
                       r.delta[0].count!=1||r.delta[1].count!=1||r.delta[0].lane==r.delta[1].lane||
                       back.source!=r.target||back.target!=r.source||!back.delta.empty())continue;
                    G::State probe{r.source,std::vector<dashi::fractran::Counter>(table.scratch+1)};
                    const Nat huge=Nat(1)<<4096;
                    probe.lanes[r.delta[0].lane]=W::counter<dashi::fractran::Counter>(huge);
                    probe.lanes[r.delta[1].lane]=W::counter<dashi::fractran::Counter>(huge+1);
                    W::Segment w{{i,i+1},huge};
                    if(!W::cycleShape(table,probe,w,true))continue;
                    assert(!W::count(table,probe,w)&&W::count(table,probe,w,true)==huge);
                    auto out=W::certify(table,probe,w,G::scan,true);assert(out);
                    assert(out->lanes[r.delta[0].lane].empty()&&out->lanes[r.delta[1].lane]==G::word(1));
                    auto a=W::reopen(table,probe,w,2*huge-1,G::scan,true);
                    assert(a&&G::scan(table,*a).second==out);
                    ++w.repeats;assert(!W::certify(table,probe,w,G::scan,true));
                    found=true;break;
                }
                assert(found);
            }

            const auto rank=dashi::fractran::wide::value(s.lanes[l.stack]);
            for(unsigned owner:{0u,1u,2u,3u,255u})for(unsigned holder:{1u,2u,3u})
            for(unsigned value:{0u,42u,255u,256u}){
                auto initial=s;initial.pc=p.entry;
                using Counter=decltype(initial.lanes)::value_type;
                auto put=[&](std::size_t lane,unsigned v){
                    initial.lanes[lane]=dashi::fractran::wide::counter<Counter>(Nat(v));
                };
                put(p.owner,owner);put(p.holder,holder);put(p.edit.value,value);
                const auto run=L::runReceiver(l,initial,p.edit.success,p.edit.failure,budget);
                assert(run&&run->clock>0);
                const auto& cur=run->endpoint;
                if(owner==0&&holder==2&&value==42){
                    const auto legacy=L::runReceiver(l,initial,p.edit.success,p.edit.failure,budget,false);
                    assert(legacy&&legacy->endpoint==cur&&legacy->clock==run->clock);
                    assert(legacy->segments.size()>=run->segments.size());
                    const Nat k=run->clock/2;
                    const auto a=L::receiverPoint(l,initial,p.edit.success,p.edit.failure,*run,k);
                    const auto b=L::receiverPoint(l,initial,p.edit.success,p.edit.failure,*run,k+1);
                    assert(a&&b&&G::scan(l.base.rules,*a).second==b);
                    assert(L::receiverPoint(l,initial,p.edit.success,p.edit.failure,*run,run->clock)==cur);
                    assert(!L::runReceiver(l,initial,p.edit.success,p.edit.failure,run->clock-1));
                    auto bad=*run;++bad.clock;
                    assert(!L::receiverPoint(l,initial,p.edit.success,p.edit.failure,bad,0));
                }
                const auto depth=L::ownerDepth(epochs,Nat(owner));
                std::optional<Nat> expected;
                if(holder==2&&depth)expected=L::replaceAncestorWord(l,rank,*depth,memory,offset,value);
                assert((cur.pc==p.edit.success)==bool(expected));
                assert(dashi::fractran::wide::value(cur.lanes[l.stack])==(expected?*expected:rank));
                assert(L::epochMatches(l,cur,epochs));
                for(std::size_t j=0;j<cur.lanes.size();++j)
                    if(j!=l.stack)assert(cur.lanes[j]==initial.lanes[j]);
                ++points;
            }
        }
    }
    // Small original integer oracle: the same finite table has one prime
    // per control/lane, independent of call depth. Compare actual n*a % b
    // first-applicable scan at selected original microclock coordinates.
    std::size_t literal=0;
    const T::Program small{row(call,0,0,0,0,{2,{}},{1,{}}),row(halt),row(ret,0,0)};
    T::State ref;ref.regs={T::Word(2)};
    const auto l=L::compile(small,1,0,packing);
    const G::literal::Realization integer(l.base.rules);
    auto state=L::seed(l,ref);
    while(ref.status==T::Status::live){
        auto m=L::step(l,state,budget);assert(m);
        if(m->clock>0){
            const std::vector<Nat> ks{Nat(0),Nat(m->clock/2),Nat(m->clock-1)};
            for(const auto& k:ks){
                auto x=L::point(l,state,*m,k),y=L::point(l,state,*m,k+1);assert(x&&y);
                const auto e=G::scan(l.base.rules,*x);
                const auto f=integer.scan(integer.encode(*x));
                assert(e.second==y&&f.first==e.first&&f.second==integer.encode(*y));++literal;
            }
        }
        auto next=T::step(small,ref);assert(L::observe(l,*m,ref)==next);
        state=std::move(m->endpoint);ref=std::move(next);
    }
    assert(calls==returns&&wide>0&&traps==2&&literal==6);
    std::cout<<"packing="<<(packing==L::Packing::dense?"dense":"padded")<<" word_radix="<<layout.wordRadix
      <<" site_radix="<<layout.siteRadix<<" max_stack_trits="<<maxStackTrits<<" seeds="<<seeds<<" macros="<<macros<<" calls="<<calls<<" returns="<<returns
      <<" rules="<<ruleCount<<" lanes="<<laneCount<<" segments="<<segments<<" points="<<points
      <<" refused="<<refused<<" wide="<<wide<<" traps="<<traps
      <<" literal="<<literal<<" max_macro_clock="<<maxClock<<" total_clock="<<total<<"\n";
}
