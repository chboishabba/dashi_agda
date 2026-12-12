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

 // Prime-primary guard projection of the SAME ordered literal table.
 // Classical CRT and divisibility; JMD Monster-CRT Codec motivates the
 // representation weld. No Monster action or fixed-prime restriction.
 // This chart selects the next ordinal, not a lossless execution state:
 // division may require more precision than the guard chart retains.
struct GuardChart {
    struct Need {std::size_t axis;Integer modulus;};
    Realization literal;
    std::vector<Integer> moduli;
    std::vector<std::vector<Need>> requirements;
    explicit GuardChart(const Compiled& c):literal(c),moduli(literal.primes.size(),Integer(1)){
        for(const auto& r:c.rules){
            std::map<std::size_t,Integer> needs;
            needs.emplace(r.source,Integer(literal.primes[r.source]));
            for(const auto& d:r.delta)if(d.consume){
                const auto axis=c.controls+d.lane;
                auto [i,inserted]=needs.try_emplace(axis,Integer(1));
                (void)inserted;
                i->second*=power(Integer(literal.primes[axis]),d.count);
            }
            std::vector<Need> row;
            for(const auto& [axis,m]:needs){
                if(m>moduli[axis])moduli[axis]=m;
                row.push_back({axis,m});
            }
            requirements.push_back(std::move(row));
        }
    }
    Integer modulus()const{
        Integer result=1;for(const auto& m:moduli)result*=m;return result;
    }
    std::vector<Integer> project(const Integer& n)const{
        if(n<=0)throw std::invalid_argument("nonpositive FRACTRAN state");
        std::vector<Integer> r;for(const auto& m:moduli)r.emplace_back(n%m);return r;
    }
    // Project directly from exact sparse valuations. This reference
    // path deliberately does not form the literal prime-product integer.
    std::vector<Integer> project(const State& s)const{
        if(s.pc>=literal.controls||s.lanes.size()!=literal.primes.size()-literal.controls)
            throw std::invalid_argument("guard state shape");
        std::vector<Integer> exponents;
        for(const auto& lane:s.lanes){
            Integer e=0;for(auto i=lane.digits().rbegin();i!=lane.digits().rend();++i)e=3*e+*i;
            if(e<0)throw std::invalid_argument("negative guard exponent");
            exponents.push_back(std::move(e));
        }
        std::vector<Integer> r; r.reserve(moduli.size());
        for(const auto& m:moduli){
            if(m==1){r.emplace_back(0);continue;}
            Integer x=Integer(literal.primes[s.pc])%m;
            for(std::size_t j=0;j<exponents.size()&&x!=0;++j){
                if(exponents[j]==0)continue;
                Integer factor=boost::multiprecision::powm(
                    Integer(literal.primes[literal.controls+j]),exponents[j],m);
                x=(x*factor)%m;
            }
            r.push_back(std::move(x));
        }
        return r;
    }
    std::size_t select(const std::vector<Integer>& r)const{
        if(r.size()!=moduli.size())throw std::invalid_argument("guard residue arity");
        for(std::size_t i=0;i<r.size();++i)
            if(r[i]<0||r[i]>=moduli[i])throw std::invalid_argument("guard residue range");
        for(std::size_t i=0;i<requirements.size();++i){
            bool enabled=true;
            for(const auto& g:requirements[i])
                if(r[g.axis]%g.modulus!=0){enabled=false;break;}
            if(enabled)return i;
        }
        return requirements.size();
    }
};
} // namespace dashi::fractran::graph::literal
