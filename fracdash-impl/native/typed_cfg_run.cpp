#include "typed_cfg_fractran.hpp"
#include <fstream>
#include <iostream>
#include <string>

namespace C=dashi::fractran::cfg;
namespace T=dashi::fractran::typed;

static void need(bool b,const char* m){if(!b)throw std::runtime_error(m);}
static T::Op op(const std::string& s){
    if(s=="constant") return T::Op::constant;
    if(s=="add") return T::Op::add;
    if(s=="load") return T::Op::load;
    if(s=="store") return T::Op::store;
    if(s=="jump") return T::Op::jump;
    if(s=="branchZero") return T::Op::branchZero;
    if(s=="emit") return T::Op::emit;
    if(s=="halt") return T::Op::halt;
    throw std::runtime_error("unknown CFG opcode");
}
static T::Edge edge(std::istream& in){
    T::Edge e;std::size_t n=0;in>>e.target>>n;need(bool(in),"edge");
    for(std::size_t i=0;i<n;++i){T::Copy c;in>>c.dst>>c.src;need(bool(in),"phi");e.phi.push_back(c);}
    return e;
}
static T::Program readProgram(const std::string& file,std::size_t& regs,std::size_t& mem,std::size_t& args){
    std::ifstream in(file);need(bool(in),"program open");std::size_t entry=0,n=0;in>>regs>>mem>>args>>entry>>n;need(bool(in)&&entry==0,"program header");
    T::Program p;p.reserve(n);
    for(std::size_t i=0;i<n;++i){std::string name;T::Row r{};in>>name>>r.dst>>r.a>>r.b>>r.literal;need(bool(in),"row");r.op=op(name);r.yes=edge(in);r.no=edge(in);p.push_back(r);}
    return p;
}
static unsigned word(const T::Word& w){return C::readWord(w.digits());}
int main(int argc,char** argv){try{
    need(argc>=3,"usage: typed_cfg_run program budget [u8 inputs]");
    std::size_t regs=0,mem=0,args=0;auto p=readProgram(argv[1],regs,mem,args);auto budget=std::stoull(argv[2]);need(argc==3+static_cast<int>(args),"input arity");
    T::State ref;ref.regs.resize(regs);ref.memory.resize(mem);for(std::size_t i=0;i<args;++i){auto v=std::stoul(argv[3+i]);need(v<=255,"u8 input");ref.regs[i+1]=T::Word(static_cast<unsigned>(v));}
    auto c=C::compile(p,regs,mem);auto state=C::seed(c,ref);auto observed=ref;std::size_t source=0,micro=0;bool verified=true;
    while(source<budget&&ref.status==T::Status::live){
        auto before=state;auto expected=T::step(p,ref);auto result=C::step(c,state,100000,true);need(result.has_value(),"internal CFG prefix");
        auto after=std::move(result->first);auto receipt=std::move(result->second);verified=verified&&C::verify(c,before,after,receipt);
        need(verified,"literal receipt replay mismatch");
        // The independently stepped source is a referee, not the producer
        // of the reported output. Compare the actual decoded compiled state.
        auto actual=C::observe(c,after,observed,receipt);
        need(actual==expected,"typed/valuation commuting failure");
        ref=std::move(expected);observed=std::move(actual);state=std::move(after);micro+=receipt.ordinals.size();++source;
    }
    C::boundary(c,state);std::cout<<"{\"status\":\""<<(observed.status==T::Status::halted?"halted":"live_prefix")<<"\",\"source_steps\":"<<source<<",\"microclock\":"<<micro<<",\"segments\":"<<source<<",\"verified\":"<<(verified?"true":"false")<<",\"source_observation_verified\":"<<(verified?"true":"false")<<",\"pc\":"<<observed.pc<<",\"registers\":[";
    for(std::size_t i=0;i<observed.regs.size();++i){if(i)std::cout<<',';std::cout<<word(observed.regs[i]);}
    std::cout<<"],\"memory\":[";for(std::size_t i=0;i<observed.memory.size();++i){if(i)std::cout<<',';std::cout<<word(observed.memory[i]);}
    std::cout<<"],\"effects\":[";for(std::size_t i=0;i<observed.effects.size();++i){if(i)std::cout<<',';std::cout<<word(observed.effects[i]);}
    std::cout<<"],\"wraps\":[";for(std::size_t i=0;i<observed.wraps.size();++i){if(i)std::cout<<',';std::cout<<(observed.wraps[i]?1:0);}std::cout<<"]}\n";
}catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}}
