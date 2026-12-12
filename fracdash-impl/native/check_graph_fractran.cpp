// Native graph, typed interpreter, and literal integer FRACTRAN referee.
#include "graph_fractran_literal.hpp"
#include "graph_fractran_affine.hpp"
#include <iostream>
#include <random>
namespace G=dashi::fractran::graph;
namespace T=dashi::fractran::typed;
static void need(bool x){if(!x)throw std::runtime_error("graph FRACTRAN mismatch");}
struct Counts {std::size_t graphs=0,nodes=0,adds=0,steps=0,literal=0,wraps=0,reopens=0,tamper=0,segments=0,points=0;};
static void check(const G::Graph& g,const std::vector<unsigned>& input,Counts& stats,bool literal){
    auto c=G::compile(g,input.size());auto seed=G::seed(c,input);auto s=seed;
    T::History typed(G::typedProgram(c),G::typedSeed(c,input));
    typed.observe(c.addNodes.size()+1);need(typed.current.status==T::Status::halted&&typed.replay());
    std::vector<unsigned> values,wraps;
    for(auto x:g){
        unsigned sum=0;
        switch(x.kind){
          case G::Kind::input:sum=input.at(x.a);break;
          case G::Kind::constant:sum=static_cast<unsigned>(x.a);break;
          case G::Kind::add:sum=values.at(x.a)+values.at(x.b);break;
        }
        values.push_back(sum%256);wraps.push_back(sum>=256);
    }
    std::optional<G::literal::Realization> ref;
    G::literal::Integer n=1;
    if(literal){ref.emplace(c);n=ref->encode(seed);}
    std::vector<std::size_t> path;
    for(;;){
        auto a=G::scan(c,s),b=G::indexed(c,s);need(a==b);
        if(ref){
            auto z=ref->scan(n);need(z.first==a.first&&bool(z.second)==bool(a.second));
            if(z.second){n=std::move(*z.second);++stats.literal;}
        }
        if(!a.second){need(s.pc==c.halt);break;}
        auto old=s.pc;path.push_back(a.first);s=std::move(*a.second);++stats.steps;
        need(path.size()<200000);
        if(s.pc>0&&s.pc<=c.halt&&s.pc%5==0&&old>c.halt&&path.size()>=2&&c.rules[path[path.size()-2]].source==s.pc-1){
            auto i=c.addNodes[s.pc/5-1];
            need(s.lanes[i]==G::word(values[i])&&s.lanes[g.size()+i]==G::word(wraps[i]));
            need(s.lanes[c.scratch].empty());
            for(std::size_t k=0;k<=s.pc/5-1;++k){
                auto j=c.addNodes[k];need(s.lanes[j]==G::word(values[j]));
            }
        }
    }
    for(std::size_t i=0;i<g.size();++i){
        need(s.lanes[i]==G::word(values[i])&&typed.current.regs[i].digits()==s.lanes[i]);
        need(s.lanes[g.size()+i]==G::word(wraps[i]));stats.wraps+=wraps[i];
    }
    need(s.lanes[c.scratch].empty());
    if(ref)need(n==ref->encode(s));
    auto replay=[&](const std::vector<std::size_t>& p){
        auto t=seed;for(auto i:p){auto e=G::scan(c,t);if(e.first!=i||!e.second)return false;t=std::move(*e.second);}
        return t==s&&!G::scan(c,t).second;
    };
    need(replay(path));++stats.reopens;
    auto fast=G::affine_graph::run(c,input);
    need(fast.verify(c)&&fast.endpoint==s&&fast.clock==path.size());
    stats.segments+=fast.segments.size();
    for(auto k:std::vector<std::size_t>{0,path.size()/2,path.size()}){
        auto t=seed;
        for(std::size_t j=0;j<k;++j)t=*G::scan(c,t).second;
        auto u=fast.point(c,k);need(u&&*u==t);++stats.points;
    }
    if(!fast.segments.empty()){
        auto broken=fast;++broken.segments.front().repeats;
        need(!broken.verify(c));
    }
    std::vector<bool> typedWraps;
    for(auto i:c.addNodes)typedWraps.push_back(wraps[i]!=0);
    need(typed.current.wraps==typedWraps);
    if(!path.empty()){path[0]=c.rules.size();need(!replay(path));++stats.tamper;}
    ++stats.graphs;stats.nodes+=g.size();stats.adds+=c.addNodes.size();
}
int main(){
    Counts stats;
    using K=G::Kind;
    const G::Graph diamond{{K::input,0},{K::input,1},{K::add,0,1},{K::add,2,2}};
    for(auto x:std::vector<std::pair<unsigned,unsigned>>{{0,0},{0,255},{1,255},{127,128},{128,128},{250,98},{255,255}})
        check(diamond,{x.first,x.second},stats,true);
    std::mt19937 gen(369);
    for(unsigned k=0;k<24;++k){
        G::Graph g{{K::input,0},{K::constant,gen()%12}};
        for(std::size_t i=2;i<6;++i)g.push_back({K::add,gen()%i,gen()%i});
        check(g,{static_cast<unsigned>(gen()%12)},stats,true);
    }
    G::Graph shared{{K::constant,1}};
    for(std::size_t i=1;i<=256;++i)shared.push_back({K::add,i-1,i-1});
    check(shared,{},stats,false);
    unsigned refused=0;
    for(auto bad:std::vector<G::Graph>{{},{{K::add,0,0}},{{K::constant,256}},{{K::input,1}}}){
        try{(void)G::compile(bad,1);}catch(const std::invalid_argument&){++refused;}
    }
    need(refused==4&&stats.wraps&&stats.literal&&stats.reopens==32);
    std::cout<<"graphs="<<stats.graphs<<" nodes="<<stats.nodes<<" adds="<<stats.adds
      <<" steps="<<stats.steps<<" literal="<<stats.literal<<" wraps="<<stats.wraps
      <<" reopens="<<stats.reopens<<" tamper="<<stats.tamper<<" refused="<<refused
      <<" segments="<<stats.segments<<" points="<<stats.points<<"\n";
}
