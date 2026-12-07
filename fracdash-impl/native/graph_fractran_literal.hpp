#pragma once
// Literal integer export/reference for the sparse graph compiler.
// Boost is confined to this boundary; native signed runtime stays separate.
#include "graph_fractran.hpp"
#include <boost/multiprecision/cpp_int.hpp>
namespace dashi::fractran::graph::literal {
using Integer=boost::multiprecision::cpp_int;
using Fraction=std::pair<Integer,Integer>;
inline std::vector<std::size_t> atlas(std::size_t n){
    std::vector<std::size_t> p;
    for(std::size_t x=2;p.size()<n;){
        bool prime=true;
        for(auto q:p){
            if(q>x/q)break;
            if(x%q==0){prime=false;break;}
        }
        if(prime)p.push_back(x);
        if(p.size()==n)break;
        if(x==std::numeric_limits<std::size_t>::max())throw std::length_error("prime atlas exhausted");
        ++x;
    }
    return p;
}
inline Integer power(Integer b,unsigned n){
    Integer x=1;while(n){if(n&1u)x*=b;n>>=1u;if(n)b*=b;}return x;
}
struct Realization {
    std::vector<std::size_t> primes;
    std::vector<Fraction> fractions;
    std::size_t controls;
    static std::vector<std::size_t> checkedAtlas(const Compiled& c){
        validateLiteralTable(c);return atlas(c.controls+c.scratch+1);
    }
    explicit Realization(const Compiled& c):primes(checkedAtlas(c)),controls(c.controls){
        for(const auto& r:c.rules){
            Integer a=primes.at(r.target),b=primes.at(r.source);
            for(auto d:r.delta){
                auto w=power(Integer(primes.at(controls+d.lane)),d.count);
                if(d.consume)b*=w;else a*=w;
            }
            fractions.emplace_back(std::move(a),std::move(b));
        }
    }
    Integer encode(const State& s)const{
        if(s.pc>=controls||s.lanes.size()!=primes.size()-controls)
            throw std::invalid_argument("literal state shape");
        Integer n=primes[s.pc];
        for(std::size_t i=0;i<s.lanes.size();++i){
            auto count=s.lanes[i];
            while(!count.empty()){count.decrement();n*=primes[controls+i];}
        }
        return n;
    }
    std::pair<std::size_t,std::optional<Integer>> scan(const Integer& n)const{
        if(n<=0)throw std::invalid_argument("nonpositive FRACTRAN state");
        for(std::size_t i=0;i<fractions.size();++i){
            const auto& [a,b]=fractions[i];Integer x=n*a;
            if(x%b==0)return {i,Integer(x/b)};
        }
        return {fractions.size(),std::nullopt};
    }
};
} // namespace dashi::fractran::graph::literal
