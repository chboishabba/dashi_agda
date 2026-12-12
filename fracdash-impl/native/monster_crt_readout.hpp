#pragma once
// JMD Monster-CRT codec; Conway FRACTRAN; existing native affine-history consumer.
// CM2 literal tag atlas matches check_signed_fractran.cpp, not graph/CFG atlas.
#include "affine_history.hpp"
#include <array>
namespace dashi::fractran::monster_crt {
using U=std::uint64_t;
inline constexpr std::array<U,15> primes{2,3,5,7,11,13,17,19,23,29,31,41,47,59,71};
inline constexpr std::array<unsigned,15> depths{46,20,9,6,2,3,1,1,1,1,1,1,1,1,1};
inline U power(U p,unsigned k){U n=1;while(k--)n*=p;return n;}
inline U mul(U a,U b,U m){return static_cast<U>(static_cast<unsigned __int128>(a)*b%m);}
inline U modpow(U a,U e,U m){U r=1%m;while(e){if(e&1)r=mul(r,a,m);e>>=1;if(e)a=mul(a,a,m);}return r;}
struct Work {U lanes=0,zeros=0,digits=0,unitPowers=0;};
// Exact bounded read: minimum positive value of a 6-trit counter is 122.
inline unsigned clipped(const Counter& c,unsigned cap,Work& w){
    if(c.digits().size()>5)return cap;
    int n=0;for(auto i=c.digits().rbegin();i!=c.digits().rend();++i){n=3*n+*i;++w.digits;}
    return std::min(static_cast<unsigned>(n),cap);
}
inline U exponentMod(const Counter& c,U m,Work& w){
    U n=0;for(auto i=c.digits().rbegin();i!=c.digits().rend();++i){
        n=(3*n+m+*i)%m;++w.digits;
    }return n;
}
inline U tag(const State& s){
    static const auto atlas=[] {std::array<U,128> a{};std::size_t k=0;
        for(U p=5;k<a.size();p+=2){bool ok=true;for(U d=3;d<=p/d;d+=2)if(p%d==0){ok=false;break;}if(ok)a[k++]=p;}return a;}();
    auto ph=static_cast<unsigned>(s.phase);
    if(ph>2||s.pc>(atlas.size()-1-ph)/3)throw std::invalid_argument("CM2 literal tag outside atlas");
    return atlas.at(3*s.pc+ph);
}
inline U lane(const State& s,std::size_t i,Work& w){
    const U p=primes.at(i),t=tag(s);const unsigned k=depths.at(i);
    ++w.lanes;
    unsigned e=(p==2?clipped(s.a,k,w):p==3?clipped(s.b,k,w):static_cast<unsigned>(p==t));
    if(e>=k){++w.zeros;return 0;}
    U scale=power(p,e),m=power(p,k-e),phi=m-m/p;
    U r=(p==t?1:t)%m;
    if(p!=2&&!s.a.empty()){++w.unitPowers;r=mul(r,modpow(2,exponentMod(s.a,phi,w),m),m);}
    if(p!=3&&!s.b.empty()){++w.unitPowers;r=mul(r,modpow(3,exponentMod(s.b,phi,w),m),m);}
    return scale*r;
}
using Residues=std::array<U,15>;
inline Residues all(const State& s,Work& w){Residues r{};for(std::size_t i=0;i<r.size();++i)r[i]=lane(s,i,w);return r;}
// Own a verified snapshot, so mutable external history cannot invalidate it.
// The original clock includes a halt observation; this leaves the value unchanged.
class VerifiedHistory {
    const affine::History h_;
public:
    explicit VerifiedHistory(const affine::History& h):h_(h){if(!h_.verify())throw std::invalid_argument("invalid affine history");}
    State at(std::size_t clock)const{
        if(clock==h_.clock)return h_.current;
        auto s=h_.point(clock);if(!s)throw std::out_of_range("history clock");return *s;
    }
    U read(std::size_t clock,std::size_t i,Work& w)const{return lane(at(clock),i,w);}
    Residues readAll(std::size_t clock,Work& w)const{return all(at(clock),w);}
};
} // namespace dashi::fractran::monster_crt
