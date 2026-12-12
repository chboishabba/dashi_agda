// Independent block interpreter vs existing ISA/FRACTRAN runtime.
// No kernel acceptance; no timing claim.
#include "cfg_network.hpp"
#include <iostream>
#include <random>
using namespace dashi::fractran;
using namespace dashi::fractran::cfg;
static void require(bool ok) {if(!ok) throw std::runtime_error("CFG comparison");}
static Counter counter(unsigned n) {Counter c;while(n--)c.increment();return c;}
int main() {
    std::mt19937 gen(369);
    std::size_t programs=0,blocksChecked=0,micros=0,halts=0,reopens=0;
    for(unsigned trial=0;trial<500;++trial) {
        std::vector<Block> blocks;
        auto n=1+gen()%5;
        for(unsigned j=0;j<n;++j) {
            Block b{std::to_string(j),{},Op::stop,"",""};
            auto len=gen()%4;
            for(unsigned k=0;k<len;++k)b.body.push_back(gen()%2?Increment::a:Increment::b);
            switch(gen()%4) {
                case 0:break;
                case 1:b.terminator=Op::jump;b.yes=std::to_string(gen()%n);break;
                case 2:case 3:b.terminator=gen()%2?Op::decA:Op::decB;
                    b.yes=std::to_string(gen()%n);b.no=std::to_string(gen()%n);break;
            }
            blocks.push_back(b);
        }
        auto l=lower(blocks); auto p=compile(l.code); Indexed index(p);++programs;
        for(unsigned a0=0;a0<4;++a0)for(unsigned b0=0;b0<4;++b0) {
            unsigned a=a0,b=b0,block=0;
            State seed{0,Phase::boundary,counter(a),counter(b)}, s=seed;
            CompactHistory h(p,seed);
            bool ended=false;
            for(unsigned t=0;t<24;++t) {
                const auto& x=blocks[block];
                require(s.pc==l.entries.at(x.label) && s.phase==Phase::boundary);
                for(auto op:x.body) {if(op==Increment::a)++a;else ++b;}
                unsigned budget=2*x.body.size()+(x.terminator==Op::stop?1:2);
                if(x.terminator==Op::stop) ended=true;
                else if(x.terminator==Op::jump)block=std::stoul(x.yes);
                else {auto& c=x.terminator==Op::decA?a:b;
                    if(c){--c;block=std::stoul(x.yes);}else block=std::stoul(x.no);}
                for(unsigned i=0;i<budget;++i) {
                    auto ref=scan(p,s),got=index.step(s);
                    require(ref==got && replay(p,got));++micros;
                    if(got.after)s=*got.after;else require(ended && i+1==budget);
                }
                h.observe(budget);require(h.current()==s && h.stopped()==ended);
                require(s.a==counter(a) && s.b==counter(b));++blocksChecked;
                if(ended){++halts;break;}
                require(s.pc==l.entries.at(std::to_string(block)) && s.phase==Phase::boundary);
            }
            require(h.verify());++reopens;
            auto tampered=h.ordinals();
            if(!tampered.empty()) {tampered[0]=p.size()+1;
                require(!CompactHistory::reopen(p,seed,tampered,s,ended));}
        }
    }
    unsigned refused=0;
    for(auto bad:std::vector<std::vector<Block>>{
        {},{{"a",{},Op::jump,"missing",""}},{{"a",{},Op::stop,"",""},{"a",{},Op::stop,"",""}},
        {{"a",{},Op::incA,"",""}}}) {
        try { (void)lower(bad); } catch(const std::invalid_argument&) {++refused;}
    }
    require(refused==4);
    std::cout<<"programs="<<programs<<" blocks="<<blocksChecked<<" micros="<<micros
             <<" halts="<<halts<<" reopens="<<reopens<<" refused="<<refused<<"\n";
}
