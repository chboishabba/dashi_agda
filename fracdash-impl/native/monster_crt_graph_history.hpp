#pragma once
// Attach to the original graph compiler's literal atlas and affine history.
// No new transition semantics and no materialized fraction table.
#include "monster_crt_sparse.hpp"
#include "graph_fractran_literal.hpp"
#include "graph_fractran_affine.hpp"
namespace dashi::fractran::monster_crt {
inline SparseReadout graphReader(const graph::Compiled& c){
    return SparseReadout(graph::literal::Realization::checkedAtlas(c),c.controls);
}
class GraphHistoryReadout {
    const graph::Compiled c_;
    const graph::affine_graph::History h_;
    const SparseReadout readout_;
public:
    GraphHistoryReadout(graph::Compiled c,graph::affine_graph::History h):
        c_(std::move(c)),h_(std::move(h)),readout_(graphReader(c_)){
        if(!h_.verify(c_))throw std::invalid_argument("unverified graph history");
    }
    graph::State at(std::size_t clock)const{
        if(clock==h_.clock)return h_.endpoint;
        auto s=h_.point(c_,clock);if(!s)throw std::out_of_range("graph history clock");return *s;
    }
    U read(std::size_t clock,std::size_t i,SparseWork& w)const{
        if(clock==h_.clock)return readout_.read(h_.endpoint,i,w);
        return readout_.read(at(clock),i,w);
    }
    Residues readAll(std::size_t clock,SparseWork& w)const{
        if(clock==h_.clock)return readout_.all(h_.endpoint,w);
        return readout_.all(at(clock),w);
    }
};
} // namespace dashi::fractran::monster_crt
