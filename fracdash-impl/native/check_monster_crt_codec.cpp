#include "monster_crt_codec.hpp"
#include <iostream>
#include <random>
namespace C=dashi::fractran::monster_crt;
namespace B=C::codec;
static void need(bool b){if(!b)throw std::runtime_error("byte codec mismatch");}
int main(){
    const std::vector<B::Block> fixture{
        {0,22,{35486787858286ULL,794130935,1863234,77816,71,609,7,5,13,3,19,25,35,3,50}},
        {22,22,{35624226793521ULL,170779804,1952324,108718,59,855,3,16,22,4,25,18,18,44,51}},
        {44,22,{42285805040745ULL,894878404,1574839,113808,7,844,11,18,1,27,6,1,42,57,24}},
        {66,22,{51004689706862ULL,2647574415ULL,1800163,83521,58,1384,12,14,9,17,12,33,39,50,55}},
        {88,22,{44440567495997ULL,1065116612,1614746,17770,88,1569,7,3,20,22,13,2,45,28,3}},
        {110,22,{35396677090058ULL,2784741989ULL,801833,73774,27,1280,15,15,7,5,21,34,42,11,57}},
        {132,22,{35446908675112ULL,18299571,1859023,5694,50,517,3,11,17,21,16,8,14,23,20}},
        {154,22,{51073404396320ULL,304852592,512611,15022,77,974,12,12,14,2,5,13,28,1,56}}
    };
    auto source=B::decode(fixture);need(source.size()==176&&B::encode(source)==fixture);
    const std::string prefix="// fast-doubling Fibonacci";need(std::equal(prefix.begin(),prefix.end(),source.begin()));
    std::mt19937 rng(369);unsigned cases=0;
    for(unsigned len=0;len<=256;++len)for(unsigned kind=0;kind<4;++kind){
        B::Bytes v(len);for(auto& x:v)x=kind==0?0:kind==1?255:static_cast<std::uint8_t>(rng());if(kind==3&&!v.empty())v.front()=0;
        need(B::decode(B::encode(v))==v);++cases;
    }
    unsigned refused=0;auto reject=[&](std::vector<B::Block> x){try{(void)B::decode(x);}catch(const std::invalid_argument&){++refused;return;}need(false);};
    auto x=fixture;x[0].offset=1;reject(x);x=fixture;x[0].length=0;reject(x);x=fixture;x[0].length=21;reject(x);x=fixture;x[0].length=23;reject(x);
    x=fixture;x[0].residues[0]=C::power(2,46);reject(x);
    x={{0,22,{}}};for(std::size_t i=0;i<15;++i)x[0].residues[i]=C::modpow(2,176,C::power(C::primes[i],C::depths[i]));reject(x);
    need(refused==6);
    // A canonical in-range alteration remains decodable: no authentication claim.
    auto a=B::encode({1}),b=B::encode({2});need(a!=b&&B::decode(b)==B::Bytes{2});
    std::cout<<"fixture_blocks="<<fixture.size()<<" fixture_bytes="<<source.size()<<" roundtrips="<<cases<<" refused="<<refused<<"\n";
}
