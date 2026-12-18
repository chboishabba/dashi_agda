#include "affine_checkpoint.hpp"
#include <chrono>
#include <iostream>
#include <random>
#include <sstream>
using namespace dashi::fractran;
namespace A=dashi::fractran::affine;
using Clock=std::chrono::steady_clock;
void require(bool b,const char* msg){if(!b)throw std::runtime_error(msg);}
Counter counter(std::size_t n){return Counter(A::countDigits(n));}
struct Result {double ms;std::size_t words;State end;};
Result baseline(const Program& p,State s,std::size_t n,bool indexed){
    auto start=Clock::now();cfg::Indexed e(p);std::vector<std::size_t> path;path.reserve(n);
    for(std::size_t i=0;i<n;++i){auto r=indexed?e.step(s):scan(p,s);path.push_back(r.blocked_prefix);if(!r.after)break;s=std::move(*r.after);}
    return {std::chrono::duration<double,std::milli>(Clock::now()-start).count(),path.size(),s};
}
int main(int argc,char**){try{
    const bool quick=argc>1; const unsigned graphs=quick?64:1000;
    std::mt19937 rng(369);std::size_t points=0,segments=0,clocks=0,halts=0;
    for(unsigned g=0;g<graphs;++g){std::vector<Instruction> code;auto len=1+rng()%7;for(unsigned i=0;i<len;++i)code.push_back({static_cast<Op>(rng()%6),rng()%(len+1),rng()%(len+1)});auto p=compile(code);
      for(unsigned j=0;j<8;++j){State seed{rng()%len,Phase::boundary,counter(rng()%20),counter(rng()%20)};A::History h(p,seed);auto budget=1+rng()%(quick?64:256);auto split=rng()%budget;h.observe(split);h.observe(budget-split);require(h.verify(),"certificate");State s=seed;std::size_t clock=0;bool stopped=false;
        require(h.point(0)==s,"initial point");++points;
        while(clock<budget&&!stopped){auto r=scan(p,s);require(A::ordinalAt(h,clock)==r.blocked_prefix,"ordinal mismatch");++clock;if(r.after)s=std::move(*r.after);else stopped=true;require(h.point(clock)==(stopped?std::optional<State>{}:std::optional<State>{s}),"point mismatch");++points;}
        require(h.clock==clock&&h.current==s&&h.stopped==stopped,"endpoint");clocks+=clock;segments+=h.segments.size();halts+=stopped;
      }
    }
    // Earlier decrement blocks on zero: fallback may not be repeated after growth.
    Program p{{0,0,Phase::boundary,Phase::first,Effect::takeA},{0,0,Phase::boundary,Phase::first,Effect::growA},{0,0,Phase::first,Phase::boundary,Effect::keep}};
    cfg::Indexed e(p);require(!A::certify(e,{},{{1,2},2}),"crossed zero guard");
    auto d=compile({{Op::decA,0,1},{Op::stop}});cfg::Indexed de(d);State start{0,Phase::boundary,counter(3),{}};require(!A::certify(de,start,{{0,1},4}),"negative counter");
    A::History dh(d,start);dh.observe(100);require(dh.stopped&&dh.clock==9&&dh.current.a.empty(),"decrement boundary");
    // Billion-clock enclosure; every requested point uses affine signed digits.
    auto grow=compile({{Op::incA,0}});A::History huge(grow,{});huge.observe(1000000000);require(huge.verify()&&huge.segments.size()==1&&huge.current.a==counter(500000000),"billion growth");for(std::size_t t:{0,1,2,127,999999999,1000000000}){auto s=huge.point(t);require(s&&s->a==counter((t+1)/2)&&s->phase==(t%2?Phase::first:Phase::boundary),"billion reopen");}
    std::stringstream hs;A::write(hs,huge);auto hugeBytes=hs.str().size();auto restored=A::read(hs);require(restored.verify()&&restored.clock==huge.clock&&restored.current==huge.current,"billion checkpoint reopen");restored.observe(2);require(restored.current.a==counter(500000001),"billion checkpoint continuation");
    auto bad=huge;bad.segments.front().repeats++;require(!bad.verify(),"tampered repeat accepted");auto bad2=huge;bad2.segments.front().word[0]=1;require(!bad2.verify(),"tampered ordinal accepted");
    const std::size_t amount=1000000000;
    auto transfer=compile({{Op::decA,1,2},{Op::incB,0},{Op::stop}});
    A::History th(transfer,{0,Phase::boundary,counter(amount),{}});th.observe(4*amount+3);
    require(th.verify()&&th.stopped&&th.clock==4*amount+3&&th.current.a.empty()&&th.current.b==counter(amount),"large transfer endpoint");
    auto middle=th.point(4*(amount-1));require(middle&&middle->a==counter(1)&&middle->b==counter(amount-1),"large transfer reopen");
    require(th.point(4*amount)&&!th.point(4*amount+3),"large transfer halt clock");
    if(quick){std::cout<<"{\"quick\":true,\"programs\":"<<graphs<<",\"point_checks\":"<<points<<",\"observations\":"<<clocks<<",\"transfer_segments\":"<<th.segments.size()<<"}\n";return 0;}
    // Matched one-million-clock growth fixture, active fibre after 1023 dead rows.
    std::vector<Instruction> rows(1024,{Op::incB,0});rows.back()={Op::incA,1023};auto wide=compile(rows);State seed{1023,Phase::boundary,{},{}};constexpr std::size_t n=1000000;
    std::vector<double> global,indexed,affine;std::size_t stored=0;
    for(int trial=0;trial<3;++trial){for(int offset=0;offset<3;++offset){int mode=(trial+offset)%3;if(mode<2){auto r=baseline(wide,seed,n,mode==1);require(r.end.a==counter(n/2)&&r.words==n,"baseline endpoint");(mode==0?global:indexed).push_back(r.ms);}else{auto st=Clock::now();A::History h(wide,seed);h.observe(n);require(h.verify(),"benchmark verify");affine.push_back(std::chrono::duration<double,std::milli>(Clock::now()-st).count());require(h.current.a==counter(n/2)&&h.clock==n,"affine endpoint");stored=h.segments[0].word.size();}}}
    auto median=[](std::vector<double> v){std::sort(v.begin(),v.end());return v[1];};
    std::cout<<"{\"programs\":1000,\"seeds\":8000,\"point_checks\":"<<points<<",\"observations\":"<<clocks<<",\"segments\":"<<segments<<",\"halts\":"<<halts<<",\"billion_clock_segments\":"<<huge.segments.size()<<",\"billion_checkpoint_bytes\":"<<hugeBytes<<",\"transfer_clock\":"<<th.clock<<",\"transfer_segments\":"<<th.segments.size()<<",\"benchmark_clock\":"<<n<<",\"stored_ordinals\":"<<stored<<",\"global_ms\":"<<median(global)<<",\"indexed_ms\":"<<median(indexed)<<",\"affine_ms\":"<<median(affine)<<"}\n";
}catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}}
