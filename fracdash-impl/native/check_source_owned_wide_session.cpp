// Full original wide Session differential, including exact HFLC wire.
// Optional policy only; no change to default CLI or checkpoint version.
#include "wide_cfg_checkpoint.hpp"
#include <iostream>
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

static void need(bool b){if(!b)throw std::runtime_error("cached wide Session mismatch");}
static void equal(const H::Session& a,const H::Session& b){
    need(a.state()==b.state()&&a.observed()==b.observed()&&a.records()==b.records()&&
         a.clock()==b.clock()&&a.epochs()==b.epochs()&&a.sites()==b.sites()&&a.encode()==b.encode());
}
static void sourceEqual(const H::Session& a,const H::Session& b,std::size_t k){
    auto x=a.sourceBoundary(k),y=b.sourceBoundary(k);
    need(x&&y&&x->source==y->source&&x->epochs==y->epochs&&x->sites==y->sites&&
         x->occurrence==y->occurrence&&x->literalClock==y->literalClock&&x->valuation==y->valuation);
}
int main(){
    using enum T::Op;
    using H::Execution;
    const Nat cap=Nat(1)<<4096;
    std::vector<N::typed_cfg::Input> cases{fixture(2),fixture(3)};
    for(unsigned v:{0u,7u,255u}){
        N::typed_cfg::Input x;
        x.program={row(callLocal,0,0,1,0,{1,{}},{5,{}}),row(callLocal,0,0,2,0,{2,{}},{4,{}}),
                   row(store,2,0,0,0,{3,{}}),row(ret),row(ret),row(halt)};
        x.seed.regs={T::Word(v)};x.seed.memory={T::Word(11),T::Word(23),T::Word(91)};cases.push_back(x);
        x={};x.program={row(checkedAdd,0,0,1,0,{1,{{0,1},{1,0}}}),row(halt)};
        x.seed.regs={T::Word(v),T::Word(128)};cases.push_back(x);
        for(auto op:{loadIndexed,storeIndexed}){
            x={};x.program={op==loadIndexed?row(op,0,1,0,2,{1,{}}):row(op,0,0,1,2,{1,{}}),row(halt)};
            x.seed.regs={T::Word(9),T::Word(v)};x.seed.memory={T::Word(23),T::Word(42)};cases.push_back(x);
        }
    }
    for(auto op:{halt,ret}){N::typed_cfg::Input x;x.program={row(op)};x.seed.regs={T::Word(7)};cases.push_back(x);}
    std::size_t histories=0,macros=0,points=0,sourcePoints=0,refused=0,corrupt=0,disk=0;
    for(auto packing:{H::L::Packing::dense,H::L::Packing::padded})for(bool epochs:{false,true})for(const auto& x:cases){
        auto wire=N::typed_cfg::encode(x);
        H::Session a(wire,packing,epochs,Execution::original),b(wire,packing,epochs,Execution::cached);
        equal(a,b);
        while(!a.stopped()){
            need(a.records().size()<200);auto before=b.encode();const Nat old=a.clock();
            need(a.advance(cap));const Nat delta=a.clock()-old;
            if(delta>0){need(!b.advance(delta-1)&&b.encode()==before);++refused;}
            need(b.advance(cap));equal(a,b);++macros;
            sourceEqual(a,b,a.records().size());++sourcePoints;
            if(delta>0){
                const Nat k=old+delta/2;
                auto p=a.point(k),q=b.point(k),r=b.point(k+1);
                need(p&&q&&r&&p==q&&H::G::scan(a.layout().base.rules,*q).second==r);
                ++points;
            }
            need(a.point(a.clock())==b.point(b.clock()));++points;
            if(a.records().size()==1){
                auto c=H::Session::decode(a.encode(),Execution::cached);
                auto d=H::Session::decode(b.encode(),Execution::original);equal(a,c);equal(b,d);
            }
        }
        need(b.stopped()&&!b.point(b.clock()+1)&&!b.sourceBoundary(b.records().size()+1));
        auto end=b.encode();equal(a,H::Session::decode(end,Execution::cached));
        equal(b,H::Session::decode(end,Execution::original));
        auto reject=[&](const H::W::Bytes& z){
            for(auto policy:{Execution::original,Execution::cached}){
                bool bad=false;try{(void)H::Session::decode(z,policy);}catch(const std::exception&){bad=true;}
                need(bad);++corrupt;
            }
        };
        auto bad=end;bad.pop_back();reject(bad);
        bad=end;bad[4]=0;reject(bad);
        // A changed literal rule table, not just a changed execution label.
        std::size_t len=0;for(std::size_t j=6;j<10;++j)len=(len<<8)|end[j];
        auto lim=H::limits();auto w=H::W::unpack(H::W::Bytes(end.begin()+10+len,end.end()),lim);
        H::W::Cursor c{w,lim};c.p=3;
        const auto begin=c.p;(void)c.nat();const auto last=c.p;
        H::W::Word z;H::W::putNat(z,0,lim);w.erase(w.begin()+begin,w.begin()+last);w.insert(w.begin()+begin,z.begin(),z.end());
        bad=H::W::Bytes(end.begin(),end.begin()+10+len);auto packed=H::W::pack(w,lim);bad.insert(bad.end(),packed.begin(),packed.end());reject(bad);
        if(histories==0){
            auto pattern=(std::filesystem::temp_directory_path()/"hf-cached-check.XXXXXX").string();
            auto* p=::mkdtemp(pattern.data());need(p!=nullptr);std::filesystem::path root(p);
            try{b.publish(root/"state",root/"tmp");equal(a,H::Session::read(root/"state",Execution::cached));++disk;}
            catch(...){std::filesystem::remove_all(root);throw;}
            std::filesystem::remove_all(root);
        }
        ++histories;
    }
    std::cout<<"histories="<<histories<<" macros="<<macros<<" points="<<points<<" source_points="<<sourcePoints<<" budget_refusals="<<refused<<" corrupt="<<corrupt<<" disk="<<disk<<'\n';
}
