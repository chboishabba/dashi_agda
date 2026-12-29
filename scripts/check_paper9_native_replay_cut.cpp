#include "paper9_native_replay_cut.hpp"
#include <iostream>
#include <random>
#include <vector>
int main(){using namespace paper9_replay_cut;std::mt19937_64 rng(369);size_t count=0,refused=0;
 auto randomZ=[&](unsigned words){Z v=0;for(unsigned i=0;i<words;++i){v<<=32;v+=static_cast<unsigned long>(rng()&0xffffffffu);}return v;};
 for(unsigned i=0;i<12000;++i){Z g= i%13?randomZ(1+i%12)+2:Z(1),p=randomZ(1+i%32),q=randomZ(1+i%29)+1;if(i&1)p=-p;if(i%17==0)p=0;
  Z a=p*g,b=q*g,c=a,d=b;divide(a,b,g,false);divide(c,d,g,true);need(a==p&&b==q&&a==c&&b==d,"parity");
  if(g==1)auditFactor(nullptr,0,g);else{std::vector<unsigned char> bytes((mpz_sizeinbase(g.get_mpz_t(),2)+7)/8);size_t n=0;mpz_export(bytes.data(),&n,1,1,1,0,g.get_mpz_t());need(n==bytes.size(),"byte size");auditFactor(bytes.data(),n,g);}
  ++count;
 }
 auto refuse=[&](auto f){try{f();}catch(const std::runtime_error&){++refused;return;}throw std::runtime_error("missing refusal");};
 refuse([]{Z p=-7,q=14;divide(p,q,Z(2),true);});
 refuse([]{Z p=-8,q=13;divide(p,q,Z(2),true);});
 refuse([]{Z p=0,q=0;divide(p,q,Z(0),true);});
 refuse([]{const unsigned char b[]={0,2};auditFactor(b,2,Z(2));});
 refuse([]{const unsigned char b[]={1};auditFactor(b,1,Z(1));});
 refuse([]{const unsigned char b[]={2};auditFactor(b,1,Z(3));});
 refuse([]{auditFactor(nullptr,0,Z(2));});
 std::cout<<"P9_CUT_NATIVE_PASS cases="<<count<<" refused="<<refused<<'\n';
}
