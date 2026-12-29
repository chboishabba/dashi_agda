// Compiler frontend weld: use the existing native runtime, not a second interpreter.
// Restricted counter-loop adapter; Conway FRACTRAN, LLVM/Clang prior art.
// JMD/SFM executable-vector direction; DASHI/FRACDASH application weld.
#include "../../fracdash-impl/native/signed_fractran.hpp"
#include <cassert>
#include <iostream>
#include <string>
using namespace dashi::fractran;
int main(int argc,char** argv) {
    if(argc!=4) return 2;
    auto k=std::stoul(argv[1]), a=std::stoul(argv[2]), b=std::stoul(argv[3]);
    if(k!=1 && k!=2) return 2;
    if(a>1024 || b>1024) return 2;
    std::vector<Instruction> code{{Op::decA,1,k+1}};
    for(std::size_t i=1;i<=k;++i) code.push_back({Op::incB,i==k?0:i+1,0});
    code.push_back({Op::stop});
    State seed;
    for(std::size_t i=0;i<a;++i) seed.a.increment();
    for(std::size_t i=0;i<b;++i) seed.b.increment();
    History h(compile(code),seed);
    const auto budget=2*(a*(k+1)+1)+1;
    h.observe(budget);
    if(!h.stopped()) return 3;
    State current=seed;
    for(const auto& event:h.events()){
        if(event.before!=current || !replay(h.program(),event)) return 4;
        if(event.after) current=*event.after;
    }
    if(current!=h.current() || !current.a.empty() || current.pc!=k+1 || current.phase!=Phase::boundary) return 5;
    long long value=0;
    for(auto it=current.b.digits().rbegin();it!=current.b.digits().rend();++it) value=3*value+*it;
    std::cout<<value<<" "<<h.events().size()<<"\n";
}
