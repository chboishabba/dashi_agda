// Independent exact integer FRACTRAN and source-machine referee.
// Runtime header itself never uses boost or a materialized prime product.
#include "signed_fractran.hpp"
#include <boost/multiprecision/cpp_int.hpp>
#include <iostream>
#include <array>
#include <algorithm>
#include <string>
using namespace dashi::fractran;
using boost::multiprecision::cpp_int;
using Big = cpp_int;
static void check(bool ok, const char* message) { if (!ok) throw std::runtime_error(message); }
static Big value(const Counter& c) {
    Big n = 0;
    for (auto it = c.digits().rbegin(); it != c.digits().rend(); ++it) n = n * 3 + *it;
    return n;
}
static Counter encode(Big n) {
    std::vector<std::int8_t> ds;
    while (n != 0) {
        auto d = (n % 3).convert_to<int>(); if (d == 2) d = -1;
        ds.push_back(static_cast<std::int8_t>(d)); n = (n - d) / 3;
    }
    return Counter(std::move(ds));
}
static Big int_pow(Big x, unsigned n) { Big a=1; while(n){if(n&1U)a*=x; x*=x; n>>=1U;} return a; }
static std::vector<unsigned> primes(unsigned n) {
    std::vector<unsigned> out;
    for(unsigned p=5;out.size()<n;p+=2){bool prime=true; for(unsigned d=3;d<=p/d;d+=2) if(p%d==0){prime=false;break;} if(prime)out.push_back(p);}
    return out;
}
static const auto tags=primes(128);
static unsigned tag(std::size_t q, Phase ph) { return tags.at(3*q+static_cast<unsigned>(ph)); }
static Big raw(const State& s) { return tag(s.pc,s.phase)*int_pow(2,value(s.a).convert_to<unsigned>())*int_pow(3,value(s.b).convert_to<unsigned>()); }
struct Frac { Big n,d; };
static std::vector<Frac> emit(const Program& p) {
    std::vector<Frac> out;
    for(auto& r:p) {
        Big n=tag(r.target,r.to),d=tag(r.source,r.from);
        if(r.effect==Effect::growA)n*=2;
        if(r.effect==Effect::growB)n*=3;
        if(r.effect==Effect::takeA)d*=2;
        if(r.effect==Effect::takeB)d*=3;
        out.push_back({n,d});
    }
    return out;
}
struct Source { std::size_t pc; unsigned a,b; };
static std::optional<Source> reference(const std::vector<Instruction>& p,Source s) {
    if(s.pc>=p.size())return {};
    auto i=p[s.pc]; switch(i.op){
      case Op::incA:return Source{i.yes,s.a+1,s.b};
      case Op::incB:return Source{i.yes,s.a,s.b+1};
      case Op::jump:return Source{i.yes,s.a,s.b};
      case Op::decA:return s.a?Source{i.yes,s.a-1,s.b}:Source{i.no,s.a,s.b};
      case Op::decB:return s.b?Source{i.yes,s.a,s.b-1}:Source{i.no,s.a,s.b};
      case Op::stop:return {};
    } return {};
}
struct Stats {std::uint64_t counters=0,large=0,programs=0,macro=0,micro=0,halt=0,blocked=0,outputs=0,resume=0;};
static std::optional<State> micro(const Program& p,const std::vector<Frac>& f,const State& s,Stats& st){
    auto receipt=scan(p,s); check(replay(p,receipt),"receipt replay"); ++st.micro;
    const Big n=raw(s);std::size_t i=0;
    for(;i<f.size();++i){if((n*f[i].n)%f[i].d==0)break;++st.blocked;}
    check(i==receipt.blocked_prefix,"first-applicable index");
    if(i==f.size()){check(!receipt.after,"false live");++st.halt;return {};}
    check(bool(receipt.after),"false halt");check(raw(*receipt.after)==(n*f[i].n)/f[i].d,"literal integer mismatch");++st.outputs;
    return receipt.after;
}
static std::optional<Source> macro(const std::vector<Instruction>& src,const Program& p,const std::vector<Frac>& f,Source s,Stats& st){
    ++st.macro;State start{s.pc,Phase::boundary,encode(s.a),encode(s.b)};auto want=reference(src,s); auto first=micro(p,f,start,st);
    if(!want){check(!first,"source halt mismatch");return {};}
    check(first&&first->phase!=Phase::boundary,"missing intermediate");auto second=micro(p,f,*first,st);
    check(second&&second->phase==Phase::boundary&&second->pc==want->pc&&value(second->a)==want->a&&value(second->b)==want->b,"macro mismatch");return want;
}
int main(){try{
    Stats st;Counter c;for(unsigned n=0;n<=65536;++n){check(value(c)==n&&c==encode(n),"counter roundtrip");auto next=c;next.increment();check(value(next)==n+1,"carry");auto back=next;back.decrement();check(back==c,"borrow");c=std::move(next);++st.counters;}
    for(unsigned k=1;k<=256;++k){Big p=int_pow(3,k);std::array<Big,4> cases{(p-1)/2,p-1,p,p+1};for(const auto& n:cases){auto d=encode(n),e=d;e.increment();check(value(e)==n+1,"large carry");e.decrement();check(e==d,"large borrow");++st.large;}}
    std::vector<Instruction> isa{{Op::incA},{Op::incB}};for(unsigned q=0;q<=3;++q){isa.push_back({Op::decA,q});isa.push_back({Op::decB,q});}
    for(auto i:isa)for(auto j:isa)for(auto k:isa){std::vector<Instruction> src{i,j,k};for(std::size_t q=0;q<3;++q){if(src[q].op==Op::incA||src[q].op==Op::incB)src[q].yes=q+1;else src[q].no=q+1;}auto p=compile(src);auto f=emit(p);++st.programs;
       for(unsigned q=0;q<=3;++q)for(unsigned a=0;a<=4;++a)for(unsigned b=0;b<=4;++b)macro(src,p,f,{q,a,b},st);
       for(Source seed: {Source{0,0,0},Source{0,2,3},Source{0,257,129}}){std::optional<Source> s=seed;for(unsigned t=0;t<24&&s;++t)s=macro(src,p,f,*s,st);}
    }
    // Unbounded growth and exact pause/resume: no conversion to integer.
    auto p=compile({{Op::incA,0}});History h(p,{}),whole(p,{});h.observe(127);check(!h.stopped(),"budget classified halt");h.observe(897);whole.observe(1024);check(h.events()==whole.events()&&h.current()==whole.current()&&value(h.current().a)==512,"resume");st.resume=h.events().size();
    for(const auto& e:h.events())check(replay(h.program(),e),"growth replay");
    auto bad=h.events().front();bad.blocked_prefix=p.size();check(!replay(p,bad),"tampered receipt accepted");
    History stop({},{});stop.observe(1);check(stop.stopped()&&!stop.events().back().after,"actual no-rule halt");
    std::cout<<"{\"counter_roundtrips\":"<<st.counters<<",\"large_boundary_checks\":"<<st.large<<",\"programs\":"<<st.programs<<",\"macro_checks\":"<<st.macro<<",\"micro_checks\":"<<st.micro<<",\"halt_checks\":"<<st.halt<<",\"blocked_prefix_checks\":"<<st.blocked<<",\"integer_outputs\":"<<st.outputs<<",\"resumed_receipts\":"<<st.resume<<"}\n";
    return 0;
}catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}}
