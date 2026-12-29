// Matched original COMP5c source, retry-only quotient reuse experiment.
// This is not the suffix-only COMP5t/COMP6e production candidate.
#define main paper9_original_benchmark_main
#include "check_pi_gmp_quotient_residual.cpp"
#undef main
#include "pi_p0_retained_cell.hpp"
#include <limits>
struct Trial {string digest;unsigned tries=0,divs=0,hits=0,misses=0,wideSkips=0;double cellMs=0,totalMs=0;};
static Trial trial(unsigned digits,int guard,bool probe){
 Trial t;auto start=Clock::now();unsigned n=digits/14+2;
 auto initial=static_cast<long long>(ceil(digits*log2(10.0)))+guard;
 unsigned bits=static_cast<unsigned>(max(1LL,initial));
 Z decimal;mpz_ui_pow_ui(decimal.get_mpz_t(),10,digits);
 Z previous;bool havePrevious=false;
 for(unsigned attempt=0;attempt<16;++attempt){
   ++t.tries;
   Triple s=split(0,n,1000000000u);
   Z scale=Z(1)<<bits,r,rad=10005*scale*scale;
   mpz_sqrt(r.get_mpz_t(),rad.get_mpz_t());
   Z pn=Z(-24)*(2*n-1)*(6*n-5)*(6*n-1),qn=C*Z(n)*n*n;
   Z lo=s.t,loD=s.q,hi=s.t*qn+s.p*pn*(A+B*n),hiD=s.q*qn;
   if(lo<=0||hi<=0)throw runtime_error("nonpositive source");
   if(hi*loD<lo*hiD){swap(lo,hi);swap(loD,hiD);}
   Z lowN=Z(426880)*r*decimal*hiD,lowD=scale*hi;
   Z highN=Z(426880)*(r+1)*decimal*loD,highD=scale*lo;
   auto cell=Clock::now();Z x;bool admitted=false;
   if(probe&&havePrevious){
     auto res=paper9_retained_cell::tryCell(previous,lowN,lowD,highN,highD,x);
     admitted=res!=paper9_retained_cell::Result::Miss;
     if(admitted)++t.hits;else ++t.misses;
   }
   if(!admitted){
     x=floor_div(lowN,lowD);++t.divs;
     Z threshold=(x+1)*highD;
     admitted=highN<threshold;
     if(!admitted&&probe){
       // Test the two-cell frontier using the already-computed product.
       // A wide enclosure must not trigger an expensive stale-cell probe.
       threshold+=highD;
       havePrevious=highN<threshold;
       if(havePrevious)previous=x;else ++t.wideSkips;
     }
   }
   t.cellMs+=elapsed(cell);
   if(admitted){t.digest=sha(x.get_str());t.totalMs=elapsed(start);return t;}
   unsigned dn=max(1u,n/16),db=max(32u,bits/16);
   if(n>numeric_limits<unsigned>::max()/6-dn||bits>numeric_limits<unsigned>::max()/2-db)
     throw overflow_error("retry limit");
   n+=dn;bits+=db;
 }
 throw runtime_error("unadmitted bounded experiment");
}
int main(int argc,char**argv){
 if(argc!=4){cerr<<"usage: retained_cell_retry digits guard repetitions\n";return 2;}
 auto d=stoull(argv[1]);int guard=stoi(argv[2]);auto reps=stoull(argv[3]);
 if(d<1||d>10000000||guard< -64||guard>64||reps<1||reps>9)return 2;
 string digest;unsigned tries=0;
 for(unsigned i=0;i<reps;++i)for(unsigned k=0;k<2;++k){
   bool probe=(i+k)%2;
   auto t=trial(static_cast<unsigned>(d),guard,probe);
   if(digest.empty()){digest=t.digest;tries=t.tries;}
   if(t.digest!=digest||t.tries!=tries)throw runtime_error("matched schedule mismatch");
   cout<<fixed<<setprecision(3)<<"RETRY digits="<<d<<" guard="<<guard<<" rep="<<i
       <<" mode="<<(probe?"retained":"division")<<" attempts="<<t.tries
       <<" divisions="<<t.divs<<" hits="<<t.hits<<" misses="<<t.misses<<" wide_skips="<<t.wideSkips
       <<" cell_ms="<<t.cellMs<<" total_ms="<<t.totalMs<<" sha="<<t.digest<<endl;
 }
}
