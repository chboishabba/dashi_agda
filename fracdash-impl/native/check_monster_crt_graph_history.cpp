#include "monster_crt_graph_history.hpp"
#include <iostream>
namespace G=dashi::fractran::graph;
namespace C=dashi::fractran::monster_crt;
using Big=G::literal::Integer;
static void need(bool x){if(!x)throw std::runtime_error("graph history CRT mismatch");}
int main(){
    std::size_t transitions=0,points=0,refusals=0;C::SparseWork work{};
    using K=G::Kind;
    G::Graph graph{{K::input,0},{K::input,1},{K::add,0,1},{K::add,2,2}};
    auto c=G::compile(graph,2);G::literal::Realization literal(c);
    for(unsigned a:{0u,1u,7u,127u,255u})for(unsigned b:{0u,1u,9u,128u,255u}){
        auto h=G::affine_graph::run(c,{a,b});C::GraphHistoryReadout reader(c,h);
        auto s=h.seed;Big n=literal.encode(s);
        for(std::size_t k=0;;++k){
            auto actual=reader.readAll(k,work);
            for(std::size_t i=0;i<15;++i){auto q=C::power(C::primes[i],C::depths[i]);need(actual[i]==n%q);}
            need(reader.at(k)==s);++points;
            auto e=G::scan(c,s);auto r=literal.scan(n);need(e.first==r.first&&bool(e.second)==bool(r.second));
            if(!e.second){need(k==h.clock&&s==h.endpoint);break;}
            s=std::move(*e.second);n=std::move(*r.second);++transitions;
        }
        auto bad=h;++bad.clock;try{C::GraphHistoryReadout x(c,bad);need(false);}catch(const std::invalid_argument&){++refusals;}
        try{(void)reader.at(h.clock+1);need(false);}catch(const std::out_of_range&){++refusals;}
    }
    need(refusals==50);
    std::cout<<"transitions="<<transitions<<" points="<<points<<" lanes="<<work.lanes<<" refused="<<refusals<<"\n";
}
