#pragma once
// Exact existing typed CFG source wire factored out of typed_cfg_checkpoint.
// No semantic or byte-format change. Shared by bounded and wide runtimes.
#include "typed_cfg_fractran.hpp"
#include "signed_graph_wire_core.hpp"
namespace dashi::native::typed_cfg {
namespace C=fractran::cfg;
namespace G=fractran::graph;
namespace T=fractran::typed;
namespace W=wire;
using W::require;
struct Input { T::Program program; T::State seed; };
inline W::Bytes encode(const Input& x){
    W::Limits lim; W::Word w{-1,1};
    auto n=[&](std::size_t v){ W::putNat(w,v,lim); require(w.size()<=lim.trits,"CFG wire budget"); };
    require(x.program.size()<=10000&&x.seed.regs.size()<=4096&&x.seed.memory.size()<=4096,"CFG input size");
    require(x.seed.status==T::Status::live&&x.seed.fault==T::Fault::none&&
        x.seed.stack.empty()&&x.seed.effects.empty()&&x.seed.wraps.empty(),"CFG seed history");
    n(x.program.size());n(x.seed.regs.size());n(x.seed.memory.size());n(x.seed.pc);
    for(const auto& v:x.seed.regs)n(C::readWord(v.digits()));
    for(const auto& v:x.seed.memory)n(C::readWord(v.digits()));
    auto edge=[&](const T::Edge& e){
        require(e.phi.size()<=x.seed.regs.size(),"phi count");
        n(e.target);n(e.phi.size());for(auto p:e.phi){n(p.dst);n(p.src);}
    };
    for(const auto& row:x.program){
        n(static_cast<unsigned>(row.op));n(row.dst);n(row.a);n(row.b);n(row.literal);
        edge(row.yes);edge(row.no);
    }
    return W::pack(w,lim);
}
inline Input decode(const W::Bytes& bytes){
    W::Limits lim;auto w=W::unpack(bytes,lim);W::Cursor c{w,lim};
    require(c.take()==-1&&c.take()==1,"CFG wire schema");
    auto n=[&](std::size_t cap){auto v=c.nat();require(v<=cap,"CFG wire coordinate");return v.convert_to<std::size_t>();};
    auto len=n(10000),regs=n(4096),mem=n(4096);Input x;
    require(len>0,"empty CFG");x.seed.pc=n(len-1);
    for(std::size_t i=0;i<regs;++i)x.seed.regs.emplace_back(static_cast<unsigned>(n(255)));
    for(std::size_t i=0;i<mem;++i)x.seed.memory.emplace_back(static_cast<unsigned>(n(255)));
    auto edge=[&](){
        T::Edge e;e.target=n(1000000);auto count=n(regs);
        for(std::size_t i=0;i<count;++i)e.phi.push_back({n(1000000),n(1000000)});
        return e;
    };
    for(std::size_t i=0;i<len;++i){
        T::Row row{};row.op=static_cast<T::Op>(n(static_cast<unsigned>(T::Op::storeIndexed)));
        row.dst=n(1000000);row.a=n(1000000);row.b=n(1000000);row.literal=static_cast<unsigned>(n(256));
        row.yes=edge();row.no=edge();x.program.push_back(std::move(row));
    }
    require(c.p==w.size()&&encode(x)==bytes,"noncanonical CFG wire");
    return x;
}
} // namespace dashi::native::typed_cfg
