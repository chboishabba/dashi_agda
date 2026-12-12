#include "monster_crt_graph_history.hpp"
#include "wide_affine_transfer.hpp"
#include <iostream>
namespace G=dashi::fractran::graph;
namespace C=dashi::fractran::monster_crt;
namespace W=dashi::fractran::wide;
using dashi::fractran::Counter;
using W::Nat;
static void need(bool x){if(!x)throw std::runtime_error("wide segment CRT mismatch");}
int main(){
    using K=G::Kind;
    auto c=G::compile({{K::input,0},{K::input,1},{K::add,0,1}},2);
    auto reader=C::graphReader(c);auto atlas=G::literal::Realization::checkedAtlas(c);
    std::size_t points=0,checks=0,refused=0;C::SparseWork work{};
    for(unsigned bits:{65u,128u,256u,512u,1024u}){
        Nat n=(Nat(1)<<bits)+7;auto seed=G::seed(c,{0,3});seed.lanes[0]=W::counter<Counter>(n);
        W::Segment w{{0,1},n};auto end=W::certify(c,seed,w,G::scan);need(bool(end));
        need(end->lanes[0].empty()&&W::value(end->lanes[2])==n&&W::value(end->lanes[c.scratch])==n);
        for(const Nat& k:std::vector<Nat>{0,1,2,n,n+1,2*n-1,2*n}){
            auto s=W::reopen(c,seed,w,k,G::scan);need(bool(s));
            Nat moved=(k+1)/2;
            need(W::value(s->lanes[0])==n-moved&&W::value(s->lanes[2])==moved&&W::value(s->lanes[c.scratch])==moved);
            auto a=reader.all(*s,work);
            for(std::size_t i=0;i<15;++i){Nat q=C::power(C::primes[i],C::depths[i]);Nat r=atlas[s->pc]%q;
                for(std::size_t j=0;j<s->lanes.size();++j){Nat z=boost::multiprecision::powm(Nat(atlas[c.controls+j]),W::value(s->lanes[j]),q);r=r*z%q;}
                need(a[i]==r&&reader.read(*s,i,work)==a[i]);checks+=2;
            }
            if(k<2*n)need(G::scan(c,*s).second==W::reopen(c,seed,w,k+1,G::scan));
            ++points;
        }
        need(!W::reopen(c,seed,w,2*n+1,G::scan));++refused;
        ++w.repeats;need(!W::certify(c,seed,w,G::scan));++refused;
    }
    std::cout<<"wide_points="<<points<<" comparisons="<<checks<<" refused="<<refused<<" max_repeat_bits=1025\n";
}
