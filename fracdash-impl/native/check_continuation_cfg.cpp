#include "continuation_cfg.hpp"
#include <cassert>
#include <iostream>
#include <cstdlib>
namespace H=dashi::native::continuation_cfg;
namespace T=H::T;
T::Row row(T::Op op,std::size_t dst=0,std::size_t a=0,std::size_t b=0,
           unsigned literal=0,T::Edge yes={},T::Edge no={}){
    return {op,dst,a,b,literal,std::move(yes),std::move(no)};
}
int main(){
    using enum T::Op;
    H::Input x;
    // Main calls recursive countdown. The return result passes through a
    // simultaneous resume phi; saved caller registers must remain exact.
    x.program={
        row(call,2,0,0,0,{2,{}},{1,{{1,2},{2,1}}}),
        row(halt),
        row(branchZero,0,0,0,0,{8,{}},{3,{}}),
        row(constant,1,0,0,255,{4,{}}),
        row(add,0,0,1,0,{5,{}}),
        row(call,2,0,0,0,{2,{}},{6,{}}),
        row(emit,0,2,0,0,{7,{}}),
        row(ret,0,2),
        row(constant,0,0,0,42,{9,{}}),
        row(ret,0,0)
    };
    std::size_t cases=0,steps=0,calls=0,returns=0,clocks=0,cells=0,refusals=0,reopens=0,points=0,disk=0;
    for(unsigned depth:{0u,1u,3u,8u,16u,32u,64u}){
        x.seed.regs={T::Word(depth),T::Word(17),T::Word(9)};
        auto bytes=dashi::native::typed_cfg::encode(x); // same immutable typed CFG wire
        H::Session s(bytes);auto ref=x.seed;
        std::vector<T::State> sourceHistory{ref};
        assert(!s.advance(0));assert(s.machine().observed()==ref);
        assert(!s.advance(200000,0));assert(s.machine().observed()==ref);
        while(ref.status==T::Status::live){
            auto next=T::step(x.program,ref);
            if(x.program[ref.pc].op==ret){
                assert(!s.advance(0));assert(s.machine().observed()==ref);++refusals;
                assert(!s.advance(200000,0));assert(s.machine().observed()==ref);++refusals;
            }
            assert(s.advance());const auto& tr=s.path().back();
            assert(s.machine().observed()==next);
            if(tr.kind==H::Kind::call){++calls;assert(tr.cells>0&&!tr.ordinals.empty());}
            if(tr.kind==H::Kind::ret){++returns;assert(tr.cells>0&&!tr.ordinals.empty());}
            ++steps;ref=std::move(next);sourceHistory.push_back(ref);
        }
        assert(ref.status==T::Status::halted&&ref.regs[1]==T::Word(42)&&ref.regs[2]==T::Word(17));
        assert(s.machine().tape().empty());assert(ref.effects.size()==depth);
        std::ostringstream out;s.write(out);const auto saved=out.str();
        std::istringstream in(saved);auto reopened=H::Session::read(in);
        assert(reopened.machine().observed()==ref&&reopened.path()==s.path());
        assert(reopened.clock()==s.clock()&&reopened.tapeCells()==s.tapeCells());++reopens;
        for(auto k:{std::size_t(0),std::size_t(1),s.path().size()/2,s.path().size()}){
            assert(reopened.point(k)==sourceHistory.at(k));++points;
        }
        assert(!reopened.point(s.path().size()+1));
        if(depth==8){
            auto pattern=(std::filesystem::temp_directory_path()/"hf-continuation.XXXXXX").string();
            auto* dir=::mkdtemp(pattern.data());assert(dir);
            const auto root=std::filesystem::path(dir);
            try{
                auto target=root/"state",temp=root/"state.tmp";
                s.publish(target,temp);
                std::ifstream file(target);auto persisted=H::Session::read(file);
                assert(persisted.machine().observed()==ref&&persisted.path()==s.path());
                ++disk;
            }catch(...){std::filesystem::remove_all(root);throw;}
            std::filesystem::remove_all(root);
        }
        auto reject=[&](const std::string& bad){
            try{std::istringstream corrupted(bad);(void)H::Session::read(corrupted);}
            catch(const std::exception&){++refusals;return;}throw std::logic_error("tamper accepted");
        };
        reject(saved+"junk");
        auto bad=saved;auto k=bad.find_last_not_of(" \n");bad[k]='1';reject(bad);
        clocks+=s.clock();cells+=s.tapeCells();++cases;
    }
    // Empty return and nonempty-stack halt must trap, not halt or mutate.
    for(bool inside:{false,true}){
        H::Input y;y.seed.regs={T::Word(7)};
        y.program=inside?T::Program{row(call,0,0,0,0,{1,{}},{1,{}}),row(halt)}:
                         T::Program{row(ret,0,0)};
        H::Session s(dashi::native::typed_cfg::encode(y));auto ref=y.seed;
        while(ref.status==T::Status::live){assert(s.advance());ref=T::step(y.program,ref);assert(s.machine().observed()==ref);}
        assert(ref.status==T::Status::trapped&&ref.fault==T::Fault::stack);
        std::ostringstream out;s.write(out);std::istringstream in(out.str());auto reopened=H::Session::read(in);
        assert(reopened.machine().observed()==ref);++reopens;
    }
    std::cout<<"cases="<<cases<<" steps="<<steps<<" calls="<<calls<<" returns="<<returns
             <<" fractions="<<clocks<<" tape_cells="<<cells<<" reopens="<<reopens
             <<" refusals="<<refusals<<" points="<<points<<" disk="<<disk<<" traps=2\n";
}
