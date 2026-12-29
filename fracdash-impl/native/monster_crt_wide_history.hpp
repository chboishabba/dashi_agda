#pragma once
// Original wide checkpoint Session owns rule/source replay and status.
// This reader owns a snapshot, preserving source identity and full clock.
#include "monster_crt_graph_history.hpp"
#include "wide_cfg_checkpoint.hpp"
namespace dashi::fractran::monster_crt {
class WideHistoryReadout {
    using Session=dashi::native::wide_cfg::Session;
    const Session h_;
    const SparseReadout readout_;
public:
    explicit WideHistoryReadout(Session h):
        h_(std::move(h)),readout_(graphReader(h_.layout().base.rules)){}
    const Session& session()const{return h_;}
    graph::State at(const wide::Nat& clock)const{
        if(clock==h_.clock())return h_.state();
        auto s=h_.point(clock);if(!s)throw std::out_of_range("wide history clock");return *s;
    }
    U read(const wide::Nat& clock,std::size_t i,SparseWork& w)const{
        if(clock==h_.clock())return readout_.read(h_.state(),i,w);
        return readout_.read(at(clock),i,w);
    }
    Residues readAll(const wide::Nat& clock,SparseWork& w)const{
        if(clock==h_.clock())return readout_.all(h_.state(),w);
        return readout_.all(at(clock),w);
    }
};
} // namespace dashi::fractran::monster_crt
