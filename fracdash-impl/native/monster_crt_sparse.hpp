#pragma once
// Classical CRT/Euler reduction, Conway FRACTRAN, JMD codec; DASHI consumer.
// The supplied ordered prime atlas must be the source compiler's literal atlas.
#include "monster_crt_readout.hpp"
#include <algorithm>
namespace dashi::fractran::monster_crt {
struct SparseWork : Work { U inspected=0, active=0; };
class SparseReadout {
    const std::vector<std::size_t> atlas_;
    const std::size_t controls_;
    std::array<std::size_t,15> positions_{};
    template<class S> void shape(const S& s)const{
        if(s.pc>=controls_||s.lanes.size()!=atlas_.size()-controls_)
            throw std::invalid_argument("sparse literal state shape");
    }
    template<class S> unsigned valuation(const S& s,std::size_t i,SparseWork& w)const{
        const auto j=positions_.at(i);const auto k=depths.at(i);
        if(j==atlas_.size())return 0;
        if(j<controls_)return static_cast<unsigned>(s.pc==j);
        return clipped(s.lanes.at(j-controls_),k,w);
    }
    template<class S> std::vector<std::size_t> support(const S& s,SparseWork& w)const{
        std::vector<std::size_t> out;
        for(std::size_t j=0;j<s.lanes.size();++j){++w.inspected;if(!s.lanes[j].empty()){out.push_back(j);++w.active;}}
        return out;
    }
    template<class S> U unitRead(const S& s,std::size_t i,unsigned e,const std::vector<std::size_t>& active,SparseWork& w)const{
        const U p=primes.at(i),scale=power(p,e),m=power(p,depths.at(i)-e),phi=m-m/p;
        const U tag=atlas_.at(s.pc);U r=(tag==p?1:tag)%m;
        for(auto j:active){const U base=atlas_.at(controls_+j);if(base==p)continue;
            ++w.unitPowers;r=mul(r,modpow(base%m,exponentMod(s.lanes[j],phi,w),m),m);}
        return scale*r;
    }
public:
    SparseReadout(std::vector<std::size_t> sourceAtlas,std::size_t controls):atlas_(std::move(sourceAtlas)),controls_(controls){
        if(!controls_||controls_>atlas_.size()||atlas_.front()<2||!std::is_sorted(atlas_.begin(),atlas_.end())||std::adjacent_find(atlas_.begin(),atlas_.end())!=atlas_.end())
            throw std::invalid_argument("invalid source atlas shape");
        for(std::size_t i=0;i<15;++i){auto j=std::lower_bound(atlas_.begin(),atlas_.end(),primes[i]);positions_[i]=j!=atlas_.end()&&*j==primes[i]?static_cast<std::size_t>(j-atlas_.begin()):atlas_.size();}
    }
    template<class S> U read(const S& s,std::size_t i,SparseWork& w)const{
        shape(s);const auto e=valuation(s,i,w);++w.lanes;
        if(e>=depths.at(i)){++w.zeros;return 0;}
        return unitRead(s,i,e,support(s,w),w);
    }
    template<class S> Residues all(const S& s,SparseWork& w)const{
        shape(s);Residues out{};std::optional<std::vector<std::size_t>> active;
        for(std::size_t i=0;i<15;++i){const auto e=valuation(s,i,w);++w.lanes;
            if(e>=depths[i]){++w.zeros;continue;}
            if(!active)active=support(s,w);
            out[i]=unitRead(s,i,e,*active,w);}
        return out;
    }
};
} // namespace dashi::fractran::monster_crt
