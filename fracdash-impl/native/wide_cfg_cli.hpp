#pragma once
// One shared CLI implementation for hf_run and the native acceptance driver.
#include "wide_cfg_checkpoint.hpp"
#include <iostream>
namespace dashi::native::wide_cfg::cli {
inline Nat parseWide(std::string_view s){
    require(!s.empty()&&s.size()<=5000&&(s.size()==1||s.front()!='0'),"wide decimal coordinate");
    Nat n=0;for(char c:s){require(c>='0'&&c<='9',"wide decimal digit");n=10*n+(c-'0');}
    require(width(n),"wide decimal width");return n;
}
inline std::size_t parseSmall(std::string_view s){
    auto n=parseWide(s);require(n<=maxMacros,"source macro budget");return n.convert_to<std::size_t>();
}
inline const char* status(T::Status s){
    return s==T::Status::live?"live_prefix":s==T::Status::halted?"halted":"trapped";
}
inline void words(const std::vector<T::Word>& ws){
    std::cout<<'[';
    for(std::size_t i=0;i<ws.size();++i){if(i)std::cout<<',';std::cout<<L::C::readWord(ws[i].digits());}
    std::cout<<']';
}
inline void source(const T::State& s){
    std::cout<<"\"pc\":"<<s.pc<<",\"status\":\""<<status(s.status)<<"\",\"fault\":"<<static_cast<unsigned>(s.fault)
      <<",\"registers\":";words(s.regs);std::cout<<",\"memory\":";words(s.memory);
    std::cout<<",\"effects\":";words(s.effects);std::cout<<",\"wraps\":[";
    for(std::size_t i=0;i<s.wraps.size();++i){if(i)std::cout<<',';std::cout<<(s.wraps[i]?1:0);}
    std::cout<<"],\"stack\":[";
    for(std::size_t i=0;i<s.stack.size();++i){
        if(i)std::cout<<',';
        const auto& f=s.stack[i];std::cout<<"{\"target\":"<<f.resume.target<<",\"dst\":"<<f.dst<<",\"phi\":[";
        for(std::size_t j=0;j<f.resume.phi.size();++j){
            if(j)std::cout<<',';
            std::cout<<'['<<f.resume.phi[j].dst<<','<<f.resume.phi[j].src<<']';
        }
        std::cout<<"],\"saved\":";words(f.saved);
        if(!f.savedMemory.empty()){std::cout<<",\"saved_memory\":";words(f.savedMemory);}
        std::cout<<'}';
    }
    std::cout<<']';
}
inline void epochFields(const L::EpochHistory& e){
    std::cout<<"\"current_generation\":\""<<e.current<<"\",\"next_generation\":\""<<e.next<<"\",\"suspended_generations\":[";
    for(std::size_t i=0;i<e.suspended.size();++i){
        if(i)std::cout<<',';
        std::cout<<'\"'<<e.suspended[i]<<'\"';
    }
    std::cout<<']';
}
inline void report(const Session& s,std::size_t old,bool complete){
    std::cout<<"{\"source_steps\":"<<s.records().size()<<",\"microclock\":\""<<s.clock()
      <<"\",\"segments\":"<<s.segments()<<",\"added\":"<<s.records().size()-old
      <<",\"budget_complete\":"<<(complete?"true":"false")<<",\"packing\":\""
      <<(s.layout().packing==L::Packing::dense?"dense":"padded")<<"\",";
    source(s.observed());if(s.layout().epochs){std::cout<<',';epochFields(s.epochs());}std::cout<<"}\n";
}
inline W::Bytes sourceFile(const std::filesystem::path& path){
    std::ifstream in(path,std::ios::binary);require(bool(in),"source wire open");
    W::Bytes bytes;char c;while(in.get(c)){require(bytes.size()<250004,"source file size");bytes.push_back(static_cast<std::uint8_t>(c));}
    require(in.eof()&&!in.bad(),"source file read");return bytes;
}
inline int run(int argc,char** argv){
    require(argc>=4&&std::string_view(argv[2])=="widecfg","widecfg argument count");
    std::string_view cmd(argv[1]);std::filesystem::path path(argv[3]),tmp(path.string()+".tmp."+std::to_string(::getpid()));
    if(cmd=="init"){
        require((argc==5||argc==6)&&!std::filesystem::exists(path),"fresh widecfg init");
        auto packing=L::Packing::dense;bool epochs=false;
        if(argc==6){
            const std::string_view policy(argv[5]);
            require(policy=="padded"||policy=="epochs"||policy=="padded-epochs","packing policy");
            if(policy=="padded"||policy=="padded-epochs")packing=L::Packing::padded;
            epochs=policy=="epochs"||policy=="padded-epochs";
        }
        Session h(sourceFile(argv[4]),packing,epochs);h.publish(path,tmp);report(h,0,true);return 0;
    }
    require(cmd=="resume"||cmd=="verify"||cmd=="point"||cmd=="source-point","widecfg command");
    require(argc==(cmd=="verify"?4:5)||(cmd=="resume"&&argc==6),"widecfg argument count");
    auto h=Session::read(path);
    if(cmd=="point"){
        const auto k=parseWide(argv[4]);auto s=h.point(k);require(bool(s),"point outside prefix");
        std::cout<<"{\"microclock\":\""<<k<<"\",\"pc\":"<<s->pc<<",\"lanes\":[";
        for(std::size_t i=0;i<s->lanes.size();++i){
            if(i)std::cout<<',';
            const auto& d=s->lanes[i].digits();std::cout<<'[';
            for(std::size_t j=0;j<d.size();++j){if(j)std::cout<<',';std::cout<<static_cast<int>(d[j]);}
            std::cout<<']';
        }
        std::cout<<"]}\n";return 0;
    }
    if(cmd=="source-point"){
        auto k=parseSmall(argv[4]);auto s=h.sourcePoint(k);require(bool(s),"source point outside prefix");
        std::cout<<"{\"source_steps\":"<<k<<',';source(*s);
        if(h.layout().epochs){auto e=h.epochPoint(k);require(bool(e),"epoch point");std::cout<<',';epochFields(*e);}
        std::cout<<"}\n";return 0;
    }
    const auto old=h.records().size();bool complete=true;
    if(cmd=="resume"){
        auto cap=argc==6?parseWide(argv[5]):Nat(1)<<4096;
        complete=h.observe(parseSmall(argv[4]),cap);h.publish(path,tmp);
    }
    report(h,old,complete);return 0;
}
} // namespace dashi::native::wide_cfg::cli
