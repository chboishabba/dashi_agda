#include "monster_crt_readout.hpp"
#include <boost/multiprecision/cpp_int.hpp>
#include <iostream>
#include <chrono>
using namespace dashi::fractran;
namespace C=monster_crt;
using Big=boost::multiprecision::cpp_int;
static void need(bool b){if(!b)throw std::runtime_error("CRT mismatch");}
static Big val(const Counter& c){Big x=0;for(auto i=c.digits().rbegin();i!=c.digits().rend();++i)x=3*x+*i;return x;}
static Counter counter(unsigned n){return Counter(affine::countDigits(n));}
static Big raw(const State& s){return Big(C::tag(s))*(Big(1)<<val(s.a).convert_to<unsigned>())*boost::multiprecision::pow(Big(3),val(s.b).convert_to<unsigned>());}
static Big modulus(){Big m=1;for(std::size_t i=0;i<15;++i)m*=C::power(C::primes[i],C::depths[i]);return m;}
static Big join(const C::Residues& r){Big x=0,m=modulus();for(std::size_t i=0;i<15;++i){auto p=C::primes[i],q=C::power(p,C::depths[i]);need(r[i]<q);Big a=m/q;auto inv=C::modpow((a%q).convert_to<C::U>(),q-q/p-1,q);x+=a*inv*r[i];}return x%m;}
static C::Residues encode(Big x){C::Residues r{};need(x>=0);for(std::size_t i=0;i<15;++i)r[i]=(x%C::power(C::primes[i],C::depths[i])).convert_to<C::U>();return r;}
static std::vector<unsigned char> bytes(Big n,unsigned len){need(len>0&&len<=22&&n>=0&&n<(Big(1)<<(8*len)));std::vector<unsigned char> out(len);while(len){out[--len]=(n&255).convert_to<unsigned>();n>>=8;}return out;}
static Big pack(const std::vector<unsigned char>& v){Big n=0;for(auto b:v)n=(n<<8)+b;return n;}
int main(){
    C::Work per{},deferred{},selective{};std::size_t steps=0,segments=0,points=0;
    for(unsigned a=0;a<128;++a){auto p=compile({{Op::decA,0,1},{Op::incB,2},{Op::stop}});State seed{0,Phase::boundary,counter(a),counter(a%37)};
        affine::History h(p,seed);h.observe(2*a+5);need(h.stopped&&h.verify());C::VerifiedHistory v(h);segments+=h.segments.size();
        State s=seed;Big n=raw(s);for(std::size_t k=0;k<=h.clock;++k){
            auto r=C::all(s,per);need(r==encode(n)&&join(r)==n%modulus());++points;
            need(v.readAll(k,deferred)==r);need(v.read(k,1,selective)==r[1]);
            if(k==h.clock)break;
            auto event=scan(p,s);std::size_t j=0;for(;j<p.size();++j){const auto& f=p[j];State from{f.source,f.from,{},{}},to{f.target,f.to,{},{}};Big num=C::tag(to),den=C::tag(from);
                if(f.effect==Effect::growA)num*=2;
                if(f.effect==Effect::growB)num*=3;
                if(f.effect==Effect::takeA)den*=2;
                if(f.effect==Effect::takeB)den*=3;
                if(n*num%den==0){n=n*num/den;break;}}
            need(j==event.blocked_prefix);if(event.after){s=*event.after;++steps;}else need(k+1==h.clock);
        }
        auto bad=h;++bad.clock;try{C::VerifiedHistory rejected(bad);need(false);}catch(const std::invalid_argument&){}
    }
    // Huge original affine growth history; compare to modular exponentiation, not materialization.
    auto p=compile({{Op::incA,0}});affine::History h(p,{});h.observe(2000000000ULL);need(h.verify()&&h.segments.size()==1);
    C::VerifiedHistory v(h);C::Work big{};auto r=v.readAll(h.clock,big);for(std::size_t i=0;i<15;++i){auto q=C::power(C::primes[i],C::depths[i]);need(r[i]==C::mul(5,C::modpow(2,1000000000ULL,q),q));}
    // Outside-Ogg control tag must remain a factor.
    State outside{8,Phase::boundary,counter(4),counter(3)};need(C::tag(outside)>71);need(C::all(outside,big)==encode(raw(outside)));
    // Arbitrarily large counter (not machine-word exponent), independent big exponent referee.
    State huge{0,Phase::boundary,Counter(std::vector<std::int8_t>(257,1)),counter(0)};auto rr=C::all(huge,big);for(std::size_t i=0;i<15;++i){Big q=C::power(C::primes[i],C::depths[i]);Big z=boost::multiprecision::powm(Big(2),val(huge.a),q);need(rr[i]==(5*z)%q);}
    const C::Residues fixture{35486787858286ULL,794130935,1863234,77816,71,609,7,5,13,3,19,25,35,3,50};auto b=bytes(join(fixture),22);need(std::string(b.begin(),b.end())=="// fast-doubling Fibon");
    unsigned roundtrips=0;for(unsigned len=1;len<=22;++len){for(unsigned kind=0;kind<3;++kind){std::vector<unsigned char> z(len,kind==2?255:0);if(kind==1)z.back()=1;need(bytes(join(encode(pack(z))),len)==z);++roundtrips;}}
    bool refused=false;try{(void)bytes(Big(1)<<176,22);}catch(const std::runtime_error&){refused=true;}need(refused);
    std::cout<<"points="<<points<<" steps="<<steps<<" segments="<<segments<<" per_lanes="<<per.lanes<<" per_zeros="<<per.zeros<<" byte_roundtrips="<<roundtrips<<" huge_clock="<<h.clock<<" huge_segments="<<h.segments.size()<<"\n";
}
