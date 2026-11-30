#include "pi_p0_certified_prefix_batch.hpp"
#include <gmpxx.h>
#include <iostream>
int main(){
 using namespace paper9_prefix_batch;
 std::string text="3";mpz_class z=3;unsigned cases=0;
 for(unsigned depth=0;depth<=256;++depth){
   mpz_class p=1;
   for(unsigned k=0;k<=depth;++k){
     unsigned j=depth-k;mpz_class q=z/p;
     auto v=prefix(text,depth,j);
     if(v!=q.get_str()||digest(v)!=digest(q.get_str()))return 1;
     ++cases;p*=10;
   }
   unsigned digit=(depth*7+3)%10;text+=char('0'+digit);z=z*10+digit;
 }
 for(unsigned request: {4u,8u}){
   try{prefix("3141",3,request);return 1;}catch(const std::invalid_argument&){}
 }
 try{prefix("314",3,1);return 1;}catch(const std::invalid_argument&){}
 std::cout<<"batch_cases="<<cases<<" refused=3\n";
}
