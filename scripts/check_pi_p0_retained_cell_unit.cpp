#include "pi_p0_retained_cell.hpp"
#include <iostream>
#include <cstdint>
using namespace paper9_retained_cell;
int main(){
 uint64_t cases=0,same=0,successor=0,miss=0;
 for(unsigned d=1;d<=10;++d)for(unsigned e=1;e<=10;++e)
 for(unsigned a=0;a<=40;++a)for(unsigned b=0;b<=40;++b){
   if(a*e>b*d)continue;
   Z low=a,ld=d,high=b,hd=e;
   Z q=low/ld;
   bool good=high<(q+1)*hd;
   for(unsigned p=0;p<=12;++p){
     Z out=-1;
     auto res=tryCell(Z(p),low,ld,high,hd,out);
     bool expected=good&&(q==p||q==p+1);
     if((res!=Result::Miss)!=expected||(expected&&out!=q)||(!expected&&out!=-1))return 1;
     if(res==Result::Same)++same;
     else if(res==Result::Successor)++successor;
     else ++miss;
     ++cases;
   }
 }
 std::cout<<"cases="<<cases<<" same="<<same<<" successor="<<successor<<" miss="<<miss<<"\n";
}
