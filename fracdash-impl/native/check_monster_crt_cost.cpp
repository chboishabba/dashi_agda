// Matched bounded CM2 workloads; compare original fraction clock, not CPU/GPU throughput.
#include "monster_crt_readout.hpp"
#include <boost/multiprecision/cpp_int.hpp>
#include <chrono>
#include <iostream>
using namespace dashi::fractran;
namespace C=monster_crt;
using Big=boost::multiprecision::cpp_int;
using Clock=std::chrono::steady_clock;
struct Result {C::Residues residues{};std::size_t clock=0,segments=0;bool stopped=false;C::Work work{};};
static void need(bool b){if(!b)throw std::runtime_error("matched cost parity");}
static C::Residues literalRead(const Big& n){C::Residues r{};for(std::size_t i=0;i<15;++i)r[i]=(n%C::power(C::primes[i],C::depths[i])).convert_to<C::U>();return r;}
static Result literal(const Program& p,const State& seed,unsigned a,unsigned b,std::size_t budget){
    std::vector<std::pair<Big,Big>> f;for(const auto& r:p){Big x=C::tag({r.target,r.to,{},{}}),y=C::tag({r.source,r.from,{},{}});
        if(r.effect==Effect::growA)x*=2;
        if(r.effect==Effect::growB)x*=3;
        if(r.effect==Effect::takeA)y*=2;
        if(r.effect==Effect::takeB)y*=3;
        f.emplace_back(x,y);}
    Big n=Big(C::tag(seed))*boost::multiprecision::pow(Big(2),a)*boost::multiprecision::pow(Big(3),b);Result out;
    while(out.clock<budget&&!out.stopped){++out.clock;bool fired=false;for(const auto& [x,y]:f){Big z=n*x;if(z%y==0){n=z/y;fired=true;break;}}out.stopped=!fired;}
    out.residues=literalRead(n);return out;
}
static Result eager(const Program& p,State s,std::size_t budget){
    Result out;out.residues=C::all(s,out.work);
    while(out.clock<budget&&!out.stopped){auto r=scan(p,s);++out.clock;if(r.after)s=*r.after;else out.stopped=true;out.residues=C::all(s,out.work);}return out;
}
static Result deferred(const Program& p,const State& s,std::size_t budget,bool single){
    affine::History h(p,s);h.observe(budget);C::VerifiedHistory v(h);Result out;out.clock=h.clock;out.stopped=h.stopped;out.segments=h.segments.size();
    if(single)out.residues[1]=v.read(h.clock,1,out.work);else out.residues=v.readAll(h.clock,out.work);return out;
}
template<class F> static auto measure(F f){std::array<long long,5> times{};Result r;for(auto& t:times){auto start=Clock::now();r=f();t=std::chrono::duration_cast<std::chrono::nanoseconds>(Clock::now()-start).count();}std::sort(times.begin(),times.end());return std::pair{r,times[2]};}
int main(){
    for(bool drain:{false,true}){unsigned a=drain?4096:0,b=0;std::size_t budget=drain?8200:8192;
        State s{0,Phase::boundary,Counter(affine::countDigits(a)),Counter{}};
        auto p=drain?compile({{Op::decA,0,1},{Op::stop}}):compile({{Op::incA,0}});
        auto ref=literal(p,s,a,b,budget); // warm atlas and establish answer
        auto [l,lt]=measure([&]{return literal(p,s,a,b,budget);});auto [e,et]=measure([&]{return eager(p,s,budget);});
        auto [d,dt]=measure([&]{return deferred(p,s,budget,false);});auto [q,qt]=measure([&]{return deferred(p,s,budget,true);});
        for(auto r:{l,e,d,q})need(r.clock==ref.clock&&r.stopped==ref.stopped);
        need(l.residues==ref.residues&&e.residues==ref.residues&&d.residues==ref.residues&&q.residues[1]==ref.residues[1]);
        std::cout<<(drain?"drain":"growth")<<" clock="<<ref.clock<<" segments="<<d.segments<<" literal_ns="<<lt<<" eager_ns="<<et<<" deferred_ns="<<dt<<" single_ns="<<qt<<" eager_lanes="<<e.work.lanes<<" deferred_lanes="<<d.work.lanes<<" single_lanes="<<q.work.lanes<<" eager_digits="<<e.work.digits<<" deferred_digits="<<d.work.digits<<" single_digits="<<q.work.digits<<'\n';
    }
}
