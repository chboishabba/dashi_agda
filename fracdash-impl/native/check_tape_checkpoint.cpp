#include "tape_checkpoint.hpp"
#include <map>
#include <sstream>
#include <iostream>
#include <random>
using namespace dashi::native;
Counter enc(unsigned n){Counter c;while(n--)c.increment();return c;}
unsigned dec(const Counter& c){int n=0;for(auto i=c.digits().rbegin();i!=c.digits().rend();++i)n=3*n+*i;return static_cast<unsigned>(n);}
struct Ref {unsigned q=0;int head=0;std::map<int,Trit> cells;};
Trit at(const Ref& r,int x){auto i=r.cells.find(x);return i==r.cells.end()?0:i->second;}
int main(int argc,char** argv){try{
    require(argc==2,"supply private checkpoint directory");auto dir=std::filesystem::path(argv[1]);std::mt19937 rng(369);std::size_t steps=0,halts=0,reads=0,resumes=0,tamper=0,bytes=0;
    for(unsigned k=0;k<256;++k){TapeProgram p(1+rng()%5);for(auto& row:p)for(auto& t:row)if(rng()%5)t=Transition{enc(rng()%(p.size()+1)),static_cast<Trit>(int(rng()%3)-1),static_cast<Move>(rng()%3)};
        for(unsigned w=0;w<27;++w){Digits word;auto x=w;for(unsigned i=0;i<3;++i){word.push_back(static_cast<Trit>(int(x%3)-1));x/=3;}Snapshot<TapePolicy> h(p,input(word));Ref r;for(int i=0;i<3;++i)if(word[i])r.cells[i]=word[i];
            for(unsigned n=0;n<40&&!h.stopped;++n){auto a=at(r,r.head);std::optional<Transition> t;if(r.q<p.size())t=p[r.q][a+1];h.observe(1);++steps;require(h.stopped==!t,"halt parity");if(!t){++halts;break;}r.cells.erase(r.head);if(t->write)r.cells[r.head]=t->write;r.q=dec(t->target);r.head+=t->move==Move::left?-1:t->move==Move::right?1:0;auto& s=h.current;require(dec(s.pc)==r.q&&s.scanned==at(r,r.head),"control/head");for(int i=-48;i<=48;++i){auto j=static_cast<std::size_t>(i<0?-i:i);auto b=i==0?s.scanned:i<0?(j<=s.left.size()?s.left[s.left.size()-j]:0):(j<=s.right.size()?s.right[s.right.size()-j]:0);require(b==at(r,r.head+i),"cell mismatch");++reads;}}
            std::stringstream buf;write(buf,h);bytes+=buf.str().size();auto reopened=read<TapePolicy>(buf);require(reopened.current==h.current&&reopened.path==h.path&&reopened.stopped==h.stopped,"reopen");h.observe(7);reopened.observe(7);require(h.path==reopened.path&&h.current==reopened.current,"continuation");++resumes;
            if(!reopened.path.empty()){reopened.path[0]=std::numeric_limits<std::size_t>::max();require(!reopened.verify(),"tamper accepted");++tamper;}
        }
    }
    TapeProgram grow(1);for(auto& t:grow[0])t=Transition{Counter{},1,Move::right};Snapshot<TapePolicy> t(grow,input({}));t.observe(513);publish(dir/"tape.hf",dir/"tape.tmp",t);{std::ofstream occupied(dir/"tape.tmp");occupied<<"keep";}bool occupiedRefused=false;try{publish(dir/"tape.hf",dir/"tape.tmp",t);}catch(const std::exception&){occupiedRefused=true;}require(occupiedRefused,"occupied temp accepted");std::ifstream occupied(dir/"tape.tmp");std::string sentinel;occupied>>sentinel;require(sentinel=="keep","occupied temp modified");std::filesystem::remove(dir/"tape.tmp");++tamper;std::ifstream ti(dir/"tape.hf");auto tr=read<TapePolicy>(ti);tr.observe(511);require(tr.current.left.size()==1024&&!tr.stopped&&tr.verify(),"tape disk resume");
    Snapshot<FractionPolicy> f(dashi::fractran::compile({{dashi::fractran::Op::incA,0}}),{});f.observe(127);publish(dir/"frac.hf",dir/"frac.tmp",f);std::ifstream fi(dir/"frac.hf");auto fr=read<FractionPolicy>(fi);fr.observe(897);f.observe(897);require(fr.current==f.current&&fr.path==f.path&&fr.verify()&&!fr.stopped,"fraction disk resume");
    Snapshot<FractionPolicy> stop({},{});stop.observe(1);std::stringstream ss;write(ss,stop);auto text=ss.str();require(read<FractionPolicy>(ss).stopped,"stop roundtrip");for(auto bad:{text+"x",std::string("36900 ")+text.substr(6),text.substr(0,text.size()-4)}){bool refused=false;try{std::stringstream b(bad);(void)read<FractionPolicy>(b);}catch(const std::exception&){refused=true;}require(refused,"malformed file accepted");++tamper;}
    std::cout<<"{\"tape_programs\":256,\"seeds\":6912,\"step_attempts\":"<<steps<<",\"halts\":"<<halts<<",\"cell_checks\":"<<reads<<",\"resume_checks\":"<<resumes<<",\"tamper_refusals\":"<<tamper<<",\"serialized_bytes\":"<<bytes<<",\"disk_tape_steps\":1024,\"disk_fraction_steps\":1024}\n";
}catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}}
