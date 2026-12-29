#pragma once
// Persistence adapter for the existing indexed FRACTRAN executor.
#include "cfg_network.hpp"
#include "tape_checkpoint.hpp"
namespace dashi::native {
inline Snapshot<FractionPolicy> snapshot(const fractran::cfg::CompactHistory& h){
    Snapshot<FractionPolicy> s(h.program(),h.seed());s.current=h.current();s.path=h.ordinals();s.stopped=h.stopped();return s;
}
inline fractran::cfg::CompactHistory restoreIndexed(Snapshot<FractionPolicy> s){
    return fractran::cfg::CompactHistory::restore(std::move(s.program),std::move(s.seed),std::move(s.path),std::move(s.current),s.stopped);
}
inline fractran::cfg::CompactHistory readIndexed(std::istream& in){return restoreIndexed(read<FractionPolicy>(in));}
inline void publishIndexed(const std::filesystem::path& path,const std::filesystem::path& temp,const fractran::cfg::CompactHistory& h){publish(path,temp,snapshot(h));}
} // namespace dashi::native
