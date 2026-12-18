#pragma once
// Classical single-tape TM; DASHI HyperfabricBalancedTapeUniversalityExact.
// Reuse signed Counter and FRACTRAN scan; exact compact histories, not oracles.
#include "signed_fractran.hpp"
#include <array>
#include <charconv>
#include <istream>
#include <ostream>
#include <string>
#include <string_view>
#include <filesystem>
#include <fstream>
#include <type_traits>
#include <sstream>
#include <cerrno>
#include <fcntl.h>
#include <unistd.h>

namespace dashi::native {
using fractran::Counter;
using Trit = std::int8_t;
using Digits = std::vector<Trit>;
inline void require(bool b, const char* why) { if (!b) throw std::runtime_error(why); }
inline bool valid(Trit t) { return t >= -1 && t <= 1; }
enum class Move { left, stay, right };
struct Transition {
    Counter target; Trit write=0; Move move=Move::stay;
    bool operator==(const Transition&) const = default;
};
using Row = std::array<std::optional<Transition>,3>;
using TapeProgram = std::vector<Row>;
struct TapeState {
    Counter pc; Digits left; Trit scanned=0; Digits right;
    bool operator==(const TapeState&) const = default;
};
inline TapeState input(const Digits& word) {
    for(auto t:word) require(valid(t),"invalid input trit");
    TapeState s;
    if(!word.empty()) { s.scanned=word.front(); s.right.assign(word.rbegin(),word.rend()-1); }
    return s;
}
inline Trit pop(Digits& v) { if(v.empty()) return 0; auto t=v.back(); v.pop_back(); return t; }
inline std::size_t haltOrdinal(const TapeProgram& p) {
    require(p.size()<=std::numeric_limits<std::size_t>::max()/3,"table too large"); return 3*p.size();
}
inline std::pair<std::size_t,std::optional<TapeState>> tapeStep(const TapeProgram& p,const TapeState& s) {
    auto end=haltOrdinal(p); require(valid(s.scanned),"invalid scanned trit");
    auto q=s.pc; std::size_t i=0;
    while(i<p.size()&&!q.empty()){ q.decrement(); ++i; }
    if(i==p.size())return {end,std::nullopt};
    const auto slot=static_cast<std::size_t>(s.scanned+1);
    const auto& t=p[i][slot]; if(!t)return {end,std::nullopt};
    require(valid(t->write),"invalid write trit");
    TapeState out=s; out.pc=t->target;
    switch(t->move){
      case Move::left: out.right.push_back(t->write); out.scanned=pop(out.left); break;
      case Move::right: out.left.push_back(t->write); out.scanned=pop(out.right); break;
      case Move::stay: out.scanned=t->write; break;
      default: throw std::runtime_error("invalid direction");
    }
    return {3*i+slot,std::move(out)};
}
// Same seed/program/path/endpoint structure as cfg::CompactHistory.
// Policy invokes the existing FRACTRAN scan or the direct tape transport.
struct TapePolicy {
    using Program=TapeProgram; using State=TapeState;
    static auto step(const Program& p,const State& s){return tapeStep(p,s);}
};
struct FractionPolicy {
    using Program=fractran::Program; using State=fractran::State;
    static auto step(const Program& p,const State& s){auto r=fractran::scan(p,s); return std::pair{r.blocked_prefix,std::move(r.after)};}
};
template<class Policy> struct Snapshot {
    using Program=typename Policy::Program; using State=typename Policy::State;
    Program program; State seed,current; std::vector<std::size_t> path; bool stopped=false;
    Snapshot(Program p,State s):program(std::move(p)),seed(s),current(std::move(s)){}
    void observe(std::size_t budget){
        while(budget--&&!stopped){auto [i,t]=Policy::step(program,current);path.push_back(i);if(t)current=std::move(*t);else stopped=true;}
    }
    bool verify()const{
        State s=seed; bool end=false;
        for(auto i:path){if(end)return false;auto [j,t]=Policy::step(program,s);if(i!=j)return false;if(t)s=std::move(*t);else end=true;}
        return end==stopped&&s==current;
    }
};
// Versioned strict decimal-token format. Bounded reader admission is a
// physical resource policy; no mathematical width bound is introduced.
struct Reader {
    std::istream& in; std::size_t remaining=10000000;
    std::size_t number(){
        std::string s; char c;
        in>>std::ws;
        while(in.get(c)){
            if(c==' '||c=='\n'||c=='\r'||c=='\t')break;
            require(s.size()<32,"oversize token");s+=c;
        }
        std::size_t n=0;auto r=std::from_chars(s.data(),s.data()+s.size(),n);
        require(!s.empty()&&r.ec==std::errc{}&&r.ptr==s.data()+s.size(),"invalid unsigned token");return n;
    }
    std::size_t size(){auto n=number();require(n<=remaining,"checkpoint resource limit");remaining-=n;return n;}
    Trit trit(){auto n=number();require(n<=2,"invalid trit token");return static_cast<Trit>(static_cast<int>(n)-1);}
    Digits digits(){Digits v;auto n=size();v.reserve(n);while(n--)v.push_back(trit());return v;}
    Counter counter(){return Counter(digits());}
    bool flag(){auto n=number();require(n<=1,"invalid flag");return n==1;}
    void end(){require(!in.bad(),"checkpoint read failed");in.clear();in>>std::ws;require(in.peek()==std::char_traits<char>::eof()&&!in.bad(),"trailing checkpoint content or read failure");}
};
inline void put(std::ostream& o,std::size_t n){o<<n<<' ';}
inline void putTrit(std::ostream& o,Trit t){require(valid(t),"invalid trit");put(o,static_cast<std::size_t>(t+1));}
inline void putDigits(std::ostream& o,const Digits& v){put(o,v.size());for(auto t:v)putTrit(o,t);}
inline void putCounter(std::ostream& o,const Counter& c){putDigits(o,c.digits());}
inline void writeState(std::ostream& o,const TapeState& s){putCounter(o,s.pc);putDigits(o,s.left);putTrit(o,s.scanned);putDigits(o,s.right);}
inline TapeState readTape(Reader& r){return {r.counter(),r.digits(),r.trit(),r.digits()};}
inline void writeState(std::ostream& o,const fractran::State& s){put(o,s.pc);put(o,static_cast<unsigned>(s.phase));putCounter(o,s.a);putCounter(o,s.b);}
inline fractran::Phase phase(Reader& r){auto n=r.number();require(n<=2,"invalid phase");return static_cast<fractran::Phase>(n);}
inline fractran::State readFraction(Reader& r){return {r.number(),phase(r),r.counter(),r.counter()};}
inline void writeProgram(std::ostream& o,const TapeProgram& p){put(o,p.size());for(auto& row:p)for(auto& t:row){put(o,bool(t));if(t){putCounter(o,t->target);putTrit(o,t->write);put(o,static_cast<unsigned>(t->move));}}}
inline TapeProgram readTapeProgram(Reader& r){TapeProgram p(r.size());for(auto& row:p)for(auto& t:row)if(r.flag()){auto q=r.counter();auto b=r.trit();auto d=r.number();require(d<=2,"invalid direction");t=Transition{std::move(q),b,static_cast<Move>(d)};}return p;}
inline void writeProgram(std::ostream& o,const fractran::Program& p){put(o,p.size());for(auto& t:p){put(o,t.source);put(o,t.target);put(o,static_cast<unsigned>(t.from));put(o,static_cast<unsigned>(t.to));put(o,static_cast<unsigned>(t.effect));}}
inline fractran::Program readFractionProgram(Reader& r){fractran::Program p;auto n=r.size();p.reserve(n);while(n--){auto s=r.number(),t=r.number();auto f=phase(r),g=phase(r);auto e=r.number();require(e<=4,"invalid effect");p.push_back({s,t,f,g,static_cast<fractran::Effect>(e)});}return p;}
template<class Policy> void write(std::ostream& o,const Snapshot<Policy>& h){
    require(h.verify(),"inconsistent snapshot");put(o,36901);put(o,std::is_same_v<Policy,TapePolicy>?1:2);writeProgram(o,h.program);writeState(o,h.seed);put(o,h.path.size());for(auto i:h.path)put(o,i);writeState(o,h.current);put(o,h.stopped);o<<'\n';require(bool(o),"checkpoint write failed");
}
template<class Policy> Snapshot<Policy> read(std::istream& in){
    Reader r{in};require(r.number()==36901,"wrong checkpoint version");require(r.number()==(std::is_same_v<Policy,TapePolicy>?1:2),"wrong checkpoint kind");
    auto p=[&](){if constexpr(std::is_same_v<Policy,TapePolicy>)return readTapeProgram(r);else return readFractionProgram(r);}();
    auto state=[&](){if constexpr(std::is_same_v<Policy,TapePolicy>)return readTape(r);else return readFraction(r);};
    Snapshot<Policy> h(std::move(p),state());auto n=r.size();h.path.reserve(n);while(n--)h.path.push_back(r.number());h.current=state();h.stopped=r.flag();r.end();require(h.verify(),"checkpoint replay mismatch");return h;
}
// Linux durable publication: exclusive temp, file sync, rename, directory sync.
// Use a private checkpoint directory and a temp path in the same directory.
// On directory-sync failure the new file may already be visible; report error.
inline void publishBytes(const std::filesystem::path& path,const std::filesystem::path& temp,const std::string& bytes){
    require(path!=temp&&path.parent_path()==temp.parent_path(),"temp must be distinct and in destination directory");
    int fd=::open(temp.c_str(),O_WRONLY|O_CREAT|O_EXCL|O_CLOEXEC,0600);
    require(fd>=0,"exclusive checkpoint temp open failed");
    bool renamed=false;
    try {
        std::size_t done=0;
        while(done<bytes.size()){
            auto n=::write(fd,bytes.data()+done,bytes.size()-done);
            if(n<0&&errno==EINTR)continue;
            require(n>0,"checkpoint write failed");done+=static_cast<std::size_t>(n);
        }
        require(::fsync(fd)==0,"checkpoint file sync failed");
        int closeResult=::close(fd);fd=-1;require(closeResult==0,"checkpoint close failed");
        std::filesystem::rename(temp,path);renamed=true;
        auto dir=path.parent_path();if(dir.empty())dir=".";
        fd=::open(dir.c_str(),O_RDONLY|O_DIRECTORY|O_CLOEXEC);
        require(fd>=0,"checkpoint directory open failed");
        require(::fsync(fd)==0,"checkpoint directory sync failed");
        closeResult=::close(fd);fd=-1;require(closeResult==0,"checkpoint directory close failed");
    }catch(...){if(fd>=0)::close(fd);if(!renamed)::unlink(temp.c_str());throw;}
}
template<class Policy> void publish(const std::filesystem::path& path,const std::filesystem::path& temp,const Snapshot<Policy>& h){
    std::ostringstream o;write(o,h);publishBytes(path,temp,o.str());
}
} // namespace dashi::native
