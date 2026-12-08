// Differential gate: original graph::scan and wide::certify versus the
// exact same device routine in host preflight and HIP device execution.
#ifdef __HIPCC__
#include <hip/hip_runtime.h>
#endif
#include "gpu_fractran_core.hpp"
#include "literal_continuation_cfg.hpp"
#include "typed_cfg_wire.hpp"
#include <fstream>
#include <iostream>
#include <limits>
#include <memory>
#include <cstdlib>
#include <string_view>
namespace L=dashi::fractran::literal_continuation;
namespace G=L::G;namespace T=L::T;namespace W=dashi::fractran::wide;
namespace K=dashi::fractran::gpu;
using K::U;using W::Nat;
static void need(bool b,const char* m){if(!b)throw std::runtime_error(m);}
static U narrow(std::size_t x){need(x<K::none,"GPU index width");return static_cast<U>(x);}
static void pack(Nat x,U* a,U n){
    need(x>=0,"negative coordinate");
    for(U i=0;i<n;++i){a[i]=(x&0xffffffffu).convert_to<U>();x>>=32;}
    need(x==0,"seed width");
}
static Nat unpack(const U* a,U n){Nat x=0;for(U i=n;i-->0;){x<<=32;x+=a[i];}return x;}
struct Flat{
    std::vector<K::Rule> rules;std::vector<K::Delta> deltas;
    std::vector<U> offsets,ordinals;U controls,lanes,words;
    Flat(const G::Compiled& p,U w):controls(narrow(p.controls)),lanes(narrow(p.scratch+1)),words(w){
        G::validateLiteralTable(p);need(w&&w<=K::maxWords,"limb policy");
        need(p.rules.size()<K::none,"rule cap");
        G::State shape;shape.lanes.resize(lanes);
        for(std::size_t i=0;i<p.rules.size();++i){
            const auto& r=p.rules[i];K::Rule row{narrow(r.target),narrow(deltas.size()),0,K::none};
            std::map<std::size_t,std::pair<U,bool>> sums;
            for(auto d:r.delta){auto& s=sums[d.lane];
                need(d.count<=K::none-s.first,"delta width");s.first+=d.count;s.second=d.consume;}
            for(auto [lane,s]:sums)deltas.push_back({narrow(lane),s.first,U(s.second)});
            row.end=narrow(deltas.size());shape.pc=r.source;
            if(i+1<p.rules.size()&&W::cycleShape(p,shape,W::Segment{{i,i+1},1}))row.cycleReturn=narrow(i+1);
            rules.push_back(row);
        }
        for(const auto& fibre:p.index){offsets.push_back(narrow(ordinals.size()));for(auto i:fibre)ordinals.push_back(narrow(i));}
        offsets.push_back(narrow(ordinals.size()));
    }
    K::Table view()const{return {rules.data(),deltas.data(),offsets.data(),ordinals.data(),controls,lanes,words};}
};
#ifdef __HIPCC__
static void hip(hipError_t e){if(e!=hipSuccess)throw std::runtime_error(hipGetErrorString(e));}
template<class A>struct Buffer{
    A* ptr=nullptr;std::size_t n;
    explicit Buffer(std::size_t size):n(size){hip(hipMalloc(reinterpret_cast<void**>(&ptr),sizeof(A)*(n?n:1)));}
    ~Buffer(){if(ptr)hipFree(ptr);}
    void close(){if(ptr){hip(hipFree(ptr));ptr=nullptr;}}
    Buffer(const Buffer&)=delete;Buffer& operator=(const Buffer&)=delete;
    void put(const A* a){if(n)hip(hipMemcpy(ptr,a,n*sizeof(A),hipMemcpyHostToDevice));}
    void get(A* a){if(n)hip(hipMemcpy(a,ptr,n*sizeof(A),hipMemcpyDeviceToHost));}
};
__global__ void execute(K::Table table,K::Job* job,U* lanes,U* clock,K::Trace* trace,U* repeats,U budget){
    if(threadIdx.x==0&&blockIdx.x==0)K::run(table,*job,lanes,clock,trace,repeats,budget);
}
struct Resident{
    Buffer<K::Rule> rules;Buffer<K::Delta> deltas;Buffer<U> offsets,ordinals,lanes,clock,repeats;
    Buffer<K::Job> job;Buffer<K::Trace> trace;K::Table table;
    Resident(const Flat& f,const K::Job& j,const std::vector<U>& s,const std::vector<U>& c,U budget):
        rules(f.rules.size()),deltas(f.deltas.size()),offsets(f.offsets.size()),ordinals(f.ordinals.size()),
        lanes(s.size()),clock(c.size()),repeats(std::size_t(budget)*f.words),job(1),trace(budget),
        table{rules.ptr,deltas.ptr,offsets.ptr,ordinals.ptr,f.controls,f.lanes,f.words}{
        rules.put(f.rules.data());deltas.put(f.deltas.data());offsets.put(f.offsets.data());ordinals.put(f.ordinals.data());
        lanes.put(s.data());clock.put(c.data());job.put(&j);
        // Initialize all trace bytes once; every used record is replaced before readback.
        hip(hipMemset(trace.ptr,0,trace.n*sizeof(K::Trace)));hip(hipMemset(repeats.ptr,0,repeats.n*sizeof(U)));
    }
    void close(){
        hip(hipDeviceSynchronize());
        repeats.close();trace.close();job.close();clock.close();lanes.close();ordinals.close();offsets.close();deltas.close();rules.close();
        hip(hipDeviceSynchronize());
    }
    void dispatch(K::Job& j,std::vector<U>& s,std::vector<U>& c,std::vector<K::Trace>& tr,std::vector<U>& rep,U budget){
        hipLaunchKernelGGL(execute,dim3(1),dim3(64),0,0,table,job.ptr,lanes.ptr,clock.ptr,trace.ptr,repeats.ptr,budget);
        hip(hipGetLastError());hip(hipDeviceSynchronize());
        job.get(&j);lanes.get(s.data());clock.get(c.data());trace.get(tr.data());repeats.get(rep.data());
    }
};
#endif
struct Totals{std::size_t cases=0,events=0,dispatches=0,wide=0,refusals=0,sourceSteps=0;};
static void compare(const G::Compiled& p,G::State ref,U words,bool device,Totals& totals,bool expectWidth=false,U limit=8192,const L::Layout* layout=nullptr,T::State source={}){
    const Flat f(p,words);constexpr U budget=64;
    need(ref.pc<p.controls&&ref.lanes.size()==f.lanes,"seed shape");
    std::vector<U> state(std::size_t(f.lanes)*words),clock(words),repeats(std::size_t(budget)*words);
    std::vector<K::Trace> trace(budget);
    for(U i=0;i<f.lanes;++i)pack(W::value(ref.lanes[i]),state.data()+std::size_t(i)*words,words);
    K::Job job{narrow(ref.pc),0,K::prefix};Nat elapsed=0,cap=1;for(U i=0;i<words;++i)cap*=4294967296ull;
    if(layout)need(L::seed(*layout,source)==ref,"source seed");
    auto observe=[&](bool halted){
        if(!layout)return;
        need(source.status==T::Status::live,"post-terminal source transition");
        L::Macro m{source.pc,ref,{},0,halted};
        auto expected=T::step(layout->source,source);
        need(L::observe(*layout,m,source)==expected,"typed source state/guard/effect mismatch");
        source=std::move(expected);++totals.sourceSteps;
    };
#ifdef __HIPCC__
    std::unique_ptr<Resident> gpu;
    if(device)gpu=std::make_unique<Resident>(f,job,state,clock,budget);
#else
    need(!device,"host binary cannot launch GPU");
#endif
    for(U chunk=0;chunk<limit;++chunk){
#ifdef __HIPCC__
        if(device)gpu->dispatch(job,state,clock,trace,repeats,budget);else
#endif
        K::run(f.view(),job,state.data(),clock.data(),trace.data(),repeats.data(),budget);
        ++totals.dispatches;U used=0,stop=K::prefix;
        for(;used<budget;++used){
            auto e=G::scan(p,ref);if(!e.second){stop=K::dead;break;}
            Nat k=1,cost=1;U second=K::none;G::State next=*e.second;
            if(e.first+1<p.rules.size()){
                W::Segment w{{e.first,e.first+1},1};
                if(auto count=W::count(p,ref,w);count&&*count>0){
                    w.repeats=*count;auto v=W::certify(p,ref,w,G::scan);need(bool(v),"CPU certificate");
                    next=std::move(*v);k=*count;cost=2*k;second=narrow(e.first+1);
                }
            }
            bool fits=elapsed+cost<cap;
            for(const auto& lane:next.lanes)if(W::value(lane)>=cap)fits=false;
            if(!fits){stop=K::width;break;}
            need(used<job.used,"missing GPU event");
            need(trace[used].first==e.first&&trace[used].second==second&&
                 unpack(repeats.data()+std::size_t(used)*words,words)==k,"original ordinal/repeat mismatch");
            if(k>std::numeric_limits<std::uint64_t>::max())++totals.wide;
            elapsed+=cost;ref=std::move(next);++totals.events;
            if(layout&&L::boundary(*layout,ref))observe(false);
        }
        need(job.used==used&&job.stop==stop&&job.pc==ref.pc&&unpack(clock.data(),words)==elapsed,"clock/control/status mismatch");
        for(U i=0;i<f.lanes;++i)need(unpack(state.data()+std::size_t(i)*words,words)==W::value(ref.lanes[i]),"valuation mismatch");
        if(stop!=K::prefix){
            need((stop==K::width)==expectWidth,"unexpected width or terminal");
            if(stop==K::width)++totals.refusals;
            if(layout&&stop==K::dead){
                if(source.status==T::Status::live)observe(true);
                need(source.status!=T::Status::live,"source terminal status");
            }
            #ifdef __HIPCC__
            if(device)gpu->close();
            #endif
            ++totals.cases;return;
        }
    }
    throw std::runtime_error("bounded dispatch budget exhausted");
}
static T::Row row(T::Op op,std::size_t d=0,std::size_t a=0,std::size_t b=0,unsigned literal=0,T::Edge yes={},T::Edge no={}){
    return {op,d,a,b,literal,std::move(yes),std::move(no)};
}
static int acceptance(int argc,char** argv){
    try{
        need(argc>=2,"usage: check_gpu_fractran --host|--gpu [canonical CFG wires...]");
        const bool device=std::string_view(argv[1])=="--gpu";
        need(device||std::string_view(argv[1])=="--host","mode");
#ifdef __HIPCC__
        if(device){hipDeviceProp_t props{};hip(hipGetDeviceProperties(&props,0));
            need(std::string_view(props.gcnArchName).starts_with("gfx803"),"expected gfx803 device 0");
            char bus[64]{};hip(hipDeviceGetPCIBusId(bus,sizeof(bus),0));
            const char* expected=std::getenv("HF_LEASE_PCI");need(expected&&std::string_view(bus)==expected,"HIP device differs from lease");
            hip(hipSetDevice(0));std::cout<<"device="<<props.gcnArchName<<" "<<props.name<<"\n";}
#else
        need(!device,"HIP binary required");
#endif
        Totals t;
        G::Compiled duplicate;duplicate.controls=3;duplicate.scratch=1;
        duplicate.rules={{0,1,{{0,1,true},{0,1,true},{1,3,false}}},{0,2,{}},{1,2,{}}};
        duplicate.index={{0,1},{2},{}};
        for(unsigned a=0;a<4;++a)compare(duplicate,{0,{G::word(a),G::word(1)}},4,device,t);
        G::Compiled cycle;cycle.controls=3;cycle.scratch=1;
        cycle.rules={{0,1,{{0,3,true},{1,5,false}}},{1,0,{}},{0,2,{}}};cycle.index={{0,2},{1},{}};
        using Counter=typename decltype(G::State{}.lanes)::value_type;
        auto counter=[](Nat n){return W::counter<Counter>(n);};
        compare(cycle,{0,{counter((Nat(1)<<100)+2),counter(7)}},4,device,t);
        compare(cycle,{0,{counter(Nat(1)<<127),counter(Nat(1)<<127)}},4,device,t,true);
        // Clock overflow must refuse without changing lanes or committing the event.
        G::Compiled clockOnly;clockOnly.controls=3;clockOnly.scratch=0;
        clockOnly.rules={{0,1,{{0,1,true}}},{1,0,{}},{0,2,{}}};clockOnly.index={{0,2},{1},{}};
        compare(clockOnly,{0,{counter(Nat(1)<<127)}},4,device,t,true);
        using enum T::Op;
        const T::Program recursive{
            row(call,2,0,0,0,{2,{}},{1,{{1,2},{2,1}}}),row(halt),
            row(branchZero,0,0,0,0,{8,{}},{3,{}}),row(constant,1,0,0,255,{4,{}}),
            row(add,0,0,1,0,{5,{}}),row(call,2,0,0,0,{2,{}},{6,{}}),
            row(emit,0,2,0,0,{7,{}}),row(ret,0,2),row(constant,0,0,0,42,{9,{}}),row(ret,0,0)};
        for(auto packing:{L::Packing::dense,L::Packing::padded}){
            auto l=L::compile(recursive,3,1,packing);
            for(unsigned depth:{0u,1u,8u,16u,32u}){
                T::State s;s.regs={T::Word(depth),T::Word(17),T::Word(9)};s.memory={T::Word(91)};
                compare(l.base.rules,L::seed(l,s),K::maxWords,device,t,false,8192,&l,s);
            }
            const T::Program trap{row(checkedAdd,0,0,1,0,{1,{}}),row(halt)};
            auto x=L::compile(trap,2,0,packing);
            for(unsigned a:{0u,255u}){T::State s;s.regs={T::Word(a),T::Word(1)};
                compare(x.base.rules,L::seed(x,s),4,device,t,false,8192,&x,s);}
        }
        for(int i=2;i<argc;++i){
            std::ifstream f(argv[i],std::ios::binary);need(bool(f),"wire open");
            dashi::native::wire::Bytes bytes;char c;
            while(f.get(c)){need(bytes.size()<250004,"wire cap");bytes.push_back(static_cast<std::uint8_t>(c));}
            need(f.eof()&&!f.bad(),"wire read");
            auto input=dashi::native::typed_cfg::decode(bytes);
            auto l=L::compile(input.program,input.seed.regs.size(),input.seed.memory.size());
            compare(l.base.rules,L::seed(l,input.seed),K::maxWords,device,t,false,8192,&l,input.seed);
            std::cout<<"accepted wire="<<argv[i]<<"\n";
        }
        need(t.wide>0&&t.refusals==2,"coverage");
        std::cout<<(device?"GPU":"HOST")<<" exact FRACTRAN accepted cases="<<t.cases<<" events="<<t.events
                 <<" source_steps="<<t.sourceSteps<<" dispatches="<<t.dispatches<<" wide="<<t.wide<<" width_refusals="<<t.refusals<<"\n";
        return 0;
    }catch(const std::exception& e){std::cerr<<"REFUSED: "<<e.what()<<"\n";return 1;}
}

#ifdef __HIPCC__
// Loaded only inside the existing armed, supervised Python lease child.
extern "C" int hf_gpu_acceptance(int argc,char** argv){
    const int rc=acceptance(argc,argv);std::cout.flush();std::cerr.flush();return rc;
}
#else
int main(int argc,char** argv){return acceptance(argc,argv);}
#endif
