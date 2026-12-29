#include "compact_frame_tape.hpp"
#include <cassert>
#include <iostream>
namespace C=dashi::fractran::continuation;
int main(){
    std::size_t words=0,frames=0,refused=0,read=0;
    for(std::size_t i=0;i<65536;++i){
        assert(C::siteValue(C::siteDigits(i))==i);++words;
    }
    const auto max=std::numeric_limits<std::size_t>::max();
    assert(C::siteValue(C::siteDigits(max))==max);
    C::Tape t;std::vector<C::Frame> reference;
    for(std::size_t i=0;i<4096;++i){
        C::Frame f;f.site=i%2?i:max-i;
        for(std::size_t j=0;j<8;++j)f.saved.push_back(C::siteDigits((i*17+j*37)%256));
        const auto p=C::prefix(f);const auto before=t.cells();
        t.push(f);assert(t.cells()==before+p.size());reference.push_back(f);
    }
    const auto cells=t.cells();
    auto reopened=C::Tape::reopen(t.physical(),8,[](const C::Frame& f){return f.saved.size()==8;});
    assert(reopened.physical()==t.physical());
    for(auto i=reference.rbegin();i!=reference.rend();++i){
        const auto n=t.cells();assert(t.peek(8)==*i);assert(t.pop(8)==*i);
        assert(reopened.pop(8)==*i);
        read+=n-t.cells();++frames;
    }
    assert(t.empty()&&reopened.empty()&&read+2==cells);
    auto reject=[&](auto f){try{f();}catch(const std::invalid_argument&){++refused;return;}throw std::logic_error("expected refusal");};
    reject([&]{t.pop(8);});
    t.push(reference.front());const auto raw=t.physical();
    reject([&]{t.pop(7);});assert(t.physical()==raw);
    reject([&]{t.pop(9);});assert(t.physical()==raw);
    reject([&]{C::Tape::reopen(raw,8,[](const auto&){return false;});});
    auto bad=raw;bad.pop_back();reject([&]{C::Tape::reopen(bad,8,[](const auto&){return true;});});
    bad=raw;bad.back()=2;reject([&]{C::Tape::reopen(bad,8,[](const auto&){return true;});});
    bad=raw;bad[0]=1;reject([&]{C::Tape::reopen(bad,8,[](const auto&){return true;});});
    C::Digits noncanonical{0};reject([&]{C::word(bad,noncanonical);});
    C::Digits oversized(100,1);reject([&]{C::siteValue(oversized);});
    std::cout<<"words="<<words<<" frames="<<frames<<" cells="<<cells
             <<" prefix_cells="<<read<<" refused="<<refused<<"\n";
}
