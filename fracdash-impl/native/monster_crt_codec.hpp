#pragma once
// JMD byte-block interoperability, separate from positive FRACTRAN execution.
// Boost is confined to CRT reconstruction at the serialization boundary.
#include "monster_crt_readout.hpp"
#include <boost/multiprecision/cpp_int.hpp>
namespace dashi::fractran::monster_crt::codec {
using Big=boost::multiprecision::cpp_int;
using Bytes=std::vector<std::uint8_t>;
inline constexpr std::size_t blockBytes=22;
struct Block {
    std::size_t offset,length;
    Residues residues;
    bool operator==(const Block&) const=default;
};
inline const Big& modulus(){static const Big m=[] {Big x=1;for(std::size_t i=0;i<15;++i)x*=power(primes[i],depths[i]);return x;}();return m;}
inline Big reconstruct(const Residues& r){
    static const auto weights=[] {std::array<Big,15> w{};for(std::size_t i=0;i<w.size();++i){U p=primes[i],q=power(p,depths[i]);Big a=modulus()/q;w[i]=a*modpow((a%q).convert_to<U>(),q-q/p-1,q);}return w;}();
    Big x=0;for(std::size_t i=0;i<r.size();++i){if(r[i]>=power(primes[i],depths[i]))throw std::invalid_argument("noncanonical CRT residue");x+=weights[i]*r[i];}return x%modulus();
}
inline std::vector<Block> encode(const Bytes& bytes){
    std::vector<Block> out;for(std::size_t offset=0;offset<bytes.size();){
        Block b{offset,std::min(blockBytes,bytes.size()-offset),{}};
        for(std::size_t j=0;j<b.length;++j)for(std::size_t i=0;i<15;++i){U q=power(primes[i],depths[i]);b.residues[i]=(256*b.residues[i]+bytes[offset+j])%q;}
        out.push_back(b);offset+=b.length;
    }return out;
}
inline Bytes decode(const std::vector<Block>& blocks){
    Bytes out;for(std::size_t i=0;i<blocks.size();++i){const auto& b=blocks[i];
        if(b.offset!=out.size()||!b.length||b.length>blockBytes||(i+1<blocks.size()&&b.length!=blockBytes))throw std::invalid_argument("CRT byte extent or order");
        Big x=reconstruct(b.residues);if(x>=(Big(1)<<(8*b.length)))throw std::invalid_argument("CRT block outside byte range");
        Bytes local(b.length);for(std::size_t j=b.length;j;){local[--j]=(x&255).convert_to<unsigned>();x>>=8;}
        out.insert(out.end(),local.begin(),local.end());
    }return out;
}
} // namespace dashi::fractran::monster_crt::codec
