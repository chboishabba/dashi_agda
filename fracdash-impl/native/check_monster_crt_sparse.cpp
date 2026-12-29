#include "monster_crt_sparse.hpp"
#include <boost/multiprecision/cpp_int.hpp>
#include <iostream>
#include <random>
using namespace dashi::fractran;
namespace C=monster_crt;
using Big=boost::multiprecision::cpp_int;
struct SparseState {std::size_t pc;std::vector<Counter> lanes;};
static void need(bool b){if(!b)throw std::runtime_error("sparse CRT mismatch");}
static Big value(const Counter& c){Big n=0;for(auto i=c.digits().rbegin();i!=c.digits().rend();++i)n=3*n+*i;return n;}
static Big oracle(const std::vector<std::size_t>& atlas,std::size_t controls,const SparseState& s,Big q){
    Big r=atlas.at(s.pc)%q;for(std::size_t j=0;j<s.lanes.size();++j){Big z=boost::multiprecision::powm(Big(atlas.at(controls+j)),value(s.lanes[j]),q);r=r*z%q;}return r;
}
int main(){
    // Independent finite prime list, including factors outside SSP15. This
    // tests the sparse arithmetic core, not graph/checkpoint authority.
    const std::vector<std::size_t> atlas{2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97};
    std::mt19937 rng(369);std::size_t cases=0,checks=0;C::SparseWork work{};
    for(std::size_t controls=1;controls<=20;++controls){C::SparseReadout r(atlas,controls);
        for(unsigned trial=0;trial<64;++trial){SparseState s{rng()%controls,std::vector<Counter>(atlas.size()-controls)};
            for(auto& lane:s.lanes)if(rng()%3==0)lane=Counter(affine::countDigits(rng()%256));
            if(trial%8==0)s.lanes.back()=Counter(std::vector<std::int8_t>(257,1));
            auto all=r.all(s,work);for(std::size_t i=0;i<15;++i){Big q=C::power(C::primes[i],C::depths[i]);need(all[i]==oracle(atlas,controls,s,q));need(r.read(s,i,work)==all[i]);checks+=2;}++cases;
        }
    }
    C::SparseReadout r(atlas,1);SparseState s{0,std::vector<Counter>(atlas.size()-1)};
    s.lanes[0]=Counter(affine::countDigits(20));C::SparseWork sat{};need(r.read(s,1,sat)==0&&sat.inspected==0&&sat.unitPowers==0);
    s.lanes[0].decrement();need(r.read(s,1,sat)==2*C::power(3,19)&&sat.inspected==s.lanes.size());
    bool refused=false;try{(void)r.read(SparseState{1,{}},0,sat);}catch(const std::invalid_argument&){refused=true;}need(refused);
    std::cout<<"states="<<cases<<" comparisons="<<checks<<" zeros="<<work.zeros<<" inspected="<<work.inspected<<" active="<<work.active<<" digits="<<work.digits<<" unit_powers="<<work.unitPowers<<"\n";
}
