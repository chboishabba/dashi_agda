// Bounded observations and durable continuation; never a total halt decider.
#include "indexed_checkpoint.hpp"
#include "compiler_graph_checkpoint.hpp"
#include "typed_cfg_checkpoint.hpp"
#include "wide_cfg_cli.hpp"
#include <chrono>
#include <iostream>
namespace N=dashi::native;
namespace F=dashi::fractran;
using Clock=std::chrono::steady_clock;
std::size_t parse(const char* s){std::size_t n=0;std::string_view v(s);auto r=std::from_chars(v.data(),v.data()+v.size(),n);N::require(!v.empty()&&r.ec==std::errc{}&&r.ptr==v.data()+v.size(),"invalid step budget");return n;}
std::filesystem::path tempFor(const std::filesystem::path& path){return path.string()+".tmp."+std::to_string(::getpid());}
void report(std::size_t clock,bool stopped,std::size_t added,Clock::time_point start){
    double sec=std::chrono::duration<double>(Clock::now()-start).count();
    std::cout<<"{\"observation_clock\":"<<clock<<",\"status\":\""<<(stopped?"halted":"live_prefix")<<"\",\"added\":"<<added<<",\"elapsed_s\":"<<sec<<",\"observations_per_s\":"<<(sec>0?added/sec:0)<<"}\n";
}
void graphReport(const N::compiler::Session& h,std::size_t old,Clock::time_point start){
    double sec=std::chrono::duration<double>(Clock::now()-start).count();
    const auto& v=h.history();
    std::cout<<"{\"source_adds\":"<<h.completed()<<",\"total_adds\":"<<h.compiled().addNodes.size()
      <<",\"microclock\":"<<v.clock<<",\"segments\":"<<v.segments.size()
      <<",\"status\":\""<<(v.stopped?"halted":"live_prefix")<<"\",\"added\":"<<h.completed()-old
      <<",\"elapsed_s\":"<<sec<<",\"adds_per_s\":"<<(sec>0?(h.completed()-old)/sec:0);
    if(v.stopped)std::cout<<",\"output\":"<<h.output();
    std::cout<<"}\n";
}
int graphRun(int argc,char** argv,Clock::time_point start){
    std::string_view cmd(argv[1]);std::filesystem::path path(argv[3]);auto temp=tempFor(path);
    if(cmd=="init"){
        N::require(argc>=5,"init graph requires wire file and inputs");
        N::require(!std::filesystem::exists(path),"checkpoint already exists");
        std::vector<unsigned> inputs;
        for(int i=5;i<argc;++i){auto x=parse(argv[i]);N::require(x<=255,"u8 input");inputs.push_back(static_cast<unsigned>(x));}
        N::compiler::Session h(N::compiler::readWireFile(argv[4]),std::move(inputs));h.publish(path,temp);graphReport(h,0,start);return 0;
    }
    N::require(cmd=="resume"||cmd=="verify"||cmd=="point","invalid graph operation");
    N::require(argc==(cmd=="verify"?4:5),"graph argument count");
    std::ifstream in(path);N::require(bool(in),"checkpoint open failed");
    auto h=N::compiler::Session::read(in);auto old=h.completed();
    if(cmd=="point"){
        auto k=parse(argv[4]);auto p=h.history().point(h.compiled(),k);N::require(bool(p),"point outside verified prefix");
        std::cout<<"{\"microclock\":"<<k<<",\"pc\":"<<p->pc<<",\"lanes\":[";
        for(std::size_t i=0;i<p->lanes.size();++i){
            if(i)std::cout<<',';
            std::cout<<'[';const auto& d=p->lanes[i].digits();
            for(std::size_t j=0;j<d.size();++j){if(j)std::cout<<',';std::cout<<static_cast<int>(d[j]);}
            std::cout<<']';
        }
        std::cout<<"]}\n";return 0;
    }
    if(cmd=="resume"){h.observe(parse(argv[4]));h.publish(path,temp);}
    graphReport(h,old,start);return 0;
}
// Shared source fields for current observation and historical source point.
void cfgSourceFields(const F::typed::State& s){
    auto words=[](const auto& v){
        std::cout<<'[';
        for(std::size_t i=0;i<v.size();++i){if(i)std::cout<<',';std::cout<<F::cfg::readWord(v[i].digits());}
        std::cout<<']';
    };
    std::cout<<",\"registers\":";words(s.regs);
    std::cout<<",\"memory\":";words(s.memory);
    std::cout<<",\"effects\":";words(s.effects);
    std::cout<<",\"wraps\":[";
    for(std::size_t i=0;i<s.wraps.size();++i){if(i)std::cout<<',';std::cout<<(s.wraps[i]?1:0);}
    std::cout<<']';
}
void cfgReport(const N::typed_cfg::Session& h,std::size_t old,Clock::time_point start,bool complete){
    const double sec=std::chrono::duration<double>(Clock::now()-start).count();
    const auto& s=h.observed();
    std::cout<<"{\"source_steps\":"<<h.path().size()<<",\"microclock\":"<<h.clock()
      <<",\"segments\":"<<h.segments()<<",\"status\":\""<<(h.stopped()?"halted":complete?"live_prefix":"macro_budget")
      <<"\",\"pc\":"<<s.pc<<",\"added\":"<<h.path().size()-old
      <<",\"elapsed_s\":"<<sec<<",\"steps_per_s\":"<<(sec>0?(h.path().size()-old)/sec:0);
    cfgSourceFields(s);std::cout<<"}\n";
}
int cfgRun(int argc,char** argv,Clock::time_point start){
    std::string_view cmd(argv[1]);std::filesystem::path path(argv[3]);auto tmp=tempFor(path);
    if(cmd=="init"){
        N::require(argc==5&&!std::filesystem::exists(path),"init cfg requires fresh checkpoint and wire");
        N::typed_cfg::Session h(N::compiler::readWireFile(argv[4]));h.publish(path,tmp);cfgReport(h,0,start,true);return 0;
    }
    N::require(cmd=="resume"||cmd=="verify"||cmd=="point"||cmd=="source-point","invalid cfg operation");
    N::require(argc==(cmd=="verify"?4:5)||(cmd=="resume"&&argc==6),"cfg argument count");
    std::ifstream in(path);N::require(bool(in),"checkpoint open failed");
    auto h=N::typed_cfg::Session::read(in);auto old=h.path().size();
    if(cmd=="source-point"){
        const auto k=parse(argv[4]);auto s=h.sourcePoint(k);N::require(bool(s),"source point outside verified prefix");
        std::cout<<"{\"source_steps\":"<<k<<",\"status\":\""<<(s->status==F::typed::Status::halted?"halted":"live_prefix")
          <<"\",\"pc\":"<<s->pc;
        cfgSourceFields(*s);std::cout<<"}\n";return 0;
    }
    if(cmd=="point"){
        auto k=parse(argv[4]);auto p=h.point(k);N::require(bool(p),"point outside verified prefix");
        std::cout<<"{\"microclock\":"<<k<<",\"pc\":"<<p->pc<<",\"lanes\":[";
        for(std::size_t i=0;i<p->lanes.size();++i){
            if(i)std::cout<<',';
            std::cout<<'[';const auto& d=p->lanes[i].digits();
            for(std::size_t j=0;j<d.size();++j){if(j)std::cout<<',';std::cout<<static_cast<int>(d[j]);}
            std::cout<<']';
        }
        std::cout<<"]}\n";return 0;
    }
    bool complete=true;
    if(cmd=="resume"){
        auto cap=argc==6?parse(argv[5]):200000;
        N::require(cap<=200000,"CFG micro budget cap");
        complete=h.observe(parse(argv[4]),cap);h.publish(path,tmp);
    }
    cfgReport(h,old,start,complete);return 0;
}
int main(int argc,char** argv){try{
    N::require(argc>=4,"usage: hf_run init|resume|verify|point|source-point tape|frac|graph|cfg|widecfg checkpoint [seed-file|budget|wire inputs...]");
    std::string_view command(argv[1]),kind(argv[2]);std::filesystem::path path(argv[3]);auto tmp=tempFor(path);auto start=Clock::now();
    if(kind=="graph")return graphRun(argc,argv,start);
    if(kind=="cfg")return cfgRun(argc,argv,start);
    if(kind=="widecfg")return N::wide_cfg::cli::run(argc,argv);
    N::require(kind=="tape"||kind=="frac","invalid machine kind");
    if(command=="init"){
        N::require(argc==5,"init requires seed-file");N::require(!std::filesystem::exists(path),"checkpoint already exists");std::ifstream in(argv[4]);N::require(bool(in),"seed file open failed");N::Reader r{in};
        if(kind=="tape"){auto p=N::readTapeProgram(r);auto s=N::readTape(r);r.end();N::publish(path,tmp,N::Snapshot<N::TapePolicy>(std::move(p),std::move(s)));}
        else {auto p=N::readFractionProgram(r);auto s=N::readFraction(r);r.end();N::publishIndexed(path,tmp,F::cfg::CompactHistory(std::move(p),std::move(s)));}
        report(0,false,0,start);return 0;
    }
    N::require(command=="resume"||command=="verify","invalid operation");N::require(argc==(command=="resume"?5:4),"wrong argument count");std::ifstream in(path);N::require(bool(in),"checkpoint open failed");
    auto budget=command=="resume"?parse(argv[4]):0;
    if(kind=="tape"){
        auto h=N::read<N::TapePolicy>(in);auto old=h.path.size();h.observe(budget);if(command=="resume")N::publish(path,tmp,h);report(h.path.size(),h.stopped,h.path.size()-old,start);
    }else{
        auto h=N::readIndexed(in);auto old=h.ordinals().size();h.observe(budget);if(command=="resume")N::publishIndexed(path,tmp,h);report(h.ordinals().size(),h.stopped(),h.ordinals().size()-old,start);
    }
    return 0;
}catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}}
