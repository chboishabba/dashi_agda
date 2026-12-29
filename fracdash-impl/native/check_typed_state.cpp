// Independent unsigned referee of the signed u8 runtime, not Agda extraction.
#include "typed_state.hpp"
#include <iostream>
using namespace dashi::fractran::typed;
static void require(bool ok) {if(!ok) throw std::runtime_error("typed state mismatch");}
static unsigned read(const Word& w){
    int n=0;
    for(auto i=w.digits().digits().rbegin();i!=w.digits().digits().rend();++i)n=3*n+*i;
    require(n>=0&&n<=255);return static_cast<unsigned>(n);
}
static Row row(Op op,std::size_t d=0,std::size_t a=0,std::size_t b=0,
               unsigned literal=0,Edge yes={},Edge no={}){
    Row r{};r.op=op;r.dst=d;r.a=a;r.b=b;r.literal=literal;r.yes=std::move(yes);r.no=std::move(no);return r;
}
int main(){
    std::size_t adds=0,wraps=0,steps=0,histories=0,traps=0,tamper=0,zero=0,nonzero=0;
    for(unsigned a=0;a<256;++a)for(unsigned b=0;b<256;++b){
        Word x(a);bool w=x.add(Word(b));
        require(read(x)==(a+b)%256 && w==((a+b)>=256));
        ++adds;if(w)++wraps;
    }
    // Caller: add, store, load, simultaneous swap, call, branch, emit.
    // Callee: add one and return; nested call preserves separate frames.
    const Program p{
        row(Op::add,2,0,1,0,{1,{}}),
        row(Op::store,0,2,0,0,{2,{}}),
        row(Op::load,3,0,0,0,{3,{}}),
        row(Op::jump,0,0,0,0,{4,{{0,1},{1,0}}}),
        row(Op::call,2,3,0,0,{9,{}},{5,{}}),
        row(Op::branchZero,0,2,0,0,{6,{}},{7,{}}),
        row(Op::emit,0,2,0,0,{8,{}}),
        row(Op::emit,0,2,0,0,{8,{}}),
        row(Op::halt),
        row(Op::call,1,0,0,0,{11,{}},{10,{}}),
        row(Op::ret,0,1),
        row(Op::constant,1,0,0,1,{12,{}}),
        row(Op::add,0,0,1,0,{13,{}}),
        row(Op::ret,0,0)
    };
    for(unsigned a=0;a<256;a+=17)for(unsigned b=0;b<256;++b){
        State seed{};seed.regs={Word(a),Word(b),Word(),Word()};seed.memory={Word()};
        const unsigned sum=(a+b)%256,result=(sum+1)%256;
        const std::vector<std::size_t> path{0,1,2,3,4,9,11,12,13,10,5,result==0?6u:7u,8};
        History h(p,seed);
        for(auto q:path){
            require(h.current.status==Status::live&&h.current.pc==q);
            h.observe(1);++steps;
        }
        require(h.current.status==Status::halted && h.current.stack.empty());
        require(h.current.regs==std::vector<Word>{Word(b),Word(a),Word(result),Word(sum)});
        require(h.current.memory==std::vector<Word>{Word(sum)});
        require(h.current.effects==std::vector<Word>{Word(result)});
        require(h.current.wraps==std::vector<bool>{a+b>=256,sum==255});
        require(h.path==path&&h.replay());++histories;
        if(result==0)++zero;else ++nonzero;
        h.path[0]=p.size();require(!h.replay());++tamper;
    }
    auto atomicTrap=[&](Program bad,Fault expected){
        State seed{};seed.regs={Word(7),Word(8)};seed.memory={Word(9)};
        State got=step(bad,seed);seed.status=Status::trapped;seed.fault=expected;
        require(got==seed);require(step(bad,got)==got);++traps;
    };
    atomicTrap({row(Op::store,0,0,0,0,{9,{}})},Fault::pc);
    atomicTrap({row(Op::emit,0,0,0,0,{9,{}})},Fault::pc);
    atomicTrap({row(Op::add,0,0,1,0,{9,{}})},Fault::pc);
    atomicTrap({row(Op::jump,0,0,0,0,{0,{{0,1},{0,0}}})},Fault::phiDuplicate);
    atomicTrap({row(Op::load,0,2)},Fault::memoryIndex);
    atomicTrap({row(Op::ret,0,0)},Fault::stack);
    atomicTrap({row(Op::constant,0,0,0,256)},Fault::literal);
    atomicTrap({row(Op::jump,0,0,0,0,{0,{{0,2}}})},Fault::registerIndex);
    State seed{};History live({row(Op::jump)},seed);live.observe(1000);
    require(live.current.status==Status::live&&live.path.size()==1000&&live.replay());
    require(zero>0&&nonzero>0);
    std::cout<<"adds="<<adds<<" wraps="<<wraps<<" histories="<<histories
             <<" steps="<<steps<<" zero="<<zero<<" nonzero="<<nonzero
             <<" atomic_traps="<<traps<<" tamper="<<tamper<<" live_prefix=1000\n";
}
