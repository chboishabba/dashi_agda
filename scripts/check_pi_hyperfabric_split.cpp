// Paper 9 / hyperfabric cross-pollination: classical Chudnovsky ordered
// binary splitting, existing COMP5c source and COMP5r selective valuation.
// Exact projective products, signed orientation and strict floor admission.
// DASHI application under Johl Brown's direction. No kernel/SOTA claim.
#define main paper9_original_benchmark_main
#include "check_pi_gmp_quotient_residual.cpp"
#undef main
#include <future>
#include <cstdint>
#include <fstream>
#include <limits>
#include <sys/resource.h>
struct Factor {unsigned p,e;};
using Factors=vector<Factor>;
struct Node {Triple x;Factors p,q;};
static void addFactor(Factors& f,unsigned p,unsigned e){if(e)f.push_back({p,e});}
static void normalize(Factors& f){sort(f.begin(),f.end(),[](auto a,auto b){return a.p<b.p;});size_t k=0;for(auto v:f){if(k&&f[k-1].p==v.p)f[k-1].e+=v.e;else f[k++]=v;}f.resize(k);}
struct Atlas {vector<unsigned> spf;explicit Atlas(unsigned n):spf(n+1){for(unsigned i=2;i<=n;++i)if(!spf[i]){spf[i]=i;if(i<=n/i)for(unsigned j=i*i;j<=n;j+=i)if(!spf[j])spf[j]=i;}}void factor(Factors& f,unsigned n,unsigned mul=1)const{while(n>1){unsigned p=spf[n],e=0;do{n/=p;++e;}while(n>1&&spf[n]==p);addFactor(f,p,e*mul);}}};
static Factors sumFactors(const Factors&a,const Factors&b){Factors out;out.reserve(a.size()+b.size());size_t i=0,j=0;while(i<a.size()||j<b.size()){if(j==b.size()||(i<a.size()&&a[i].p<b[j].p))out.push_back(a[i++]);else if(i==a.size()||b[j].p<a[i].p)out.push_back(b[j++]);else{out.push_back({a[i].p,a[i].e+b[j].e});++i;++j;}}return out;}
static Factors intersectRemove(Factors&a,Factors&b){Factors g;size_t i=0,j=0;while(i<a.size()&&j<b.size()){if(a[i].p<b[j].p)++i;else if(b[j].p<a[i].p)++j;else{auto e=min(a[i].e,b[j].e);g.push_back({a[i].p,e});a[i++].e-=e;b[j++].e-=e;}}auto zero=[](Factor x){return x.e==0;};a.erase(remove_if(a.begin(),a.end(),zero),a.end());b.erase(remove_if(b.begin(),b.end(),zero),b.end());return g;}
static Z product(const Factors& f,size_t a,size_t b){if(a==b)return 1;if(b-a==1){Z v;mpz_ui_pow_ui(v.get_mpz_t(),f[a].p,f[a].e);return v;}auto m=a+(b-a)/2;return product(f,a,m)*product(f,m,b);}
static void divide(Z& x,const Z& g){if(g!=1){if(!mpz_divisible_p(x.get_mpz_t(),g.get_mpz_t()))throw runtime_error("nonexact factor");mpz_divexact(x.get_mpz_t(),x.get_mpz_t(),g.get_mpz_t());}}
static Triple merge(Triple l,Triple r){mpz_mul(l.t.get_mpz_t(),l.t.get_mpz_t(),r.q.get_mpz_t());mpz_addmul(l.t.get_mpz_t(),l.p.get_mpz_t(),r.t.get_mpz_t());mpz_mul(l.p.get_mpz_t(),l.p.get_mpz_t(),r.p.get_mpz_t());mpz_mul(l.q.get_mpz_t(),l.q.get_mpz_t(),r.q.get_mpz_t());return l;}
// Same midpoint tree. Distinct interval subtrees commute in evaluation
// order, NOT in multiplication order. Fixed child order at every join.
static Node walk(unsigned a,unsigned b,const Atlas* atlas,unsigned threads,bool reduced){
 if(a==b)return {{1,1,0},{},{}};
 if(b-a==1){Node n{split(a,b,2),{}, {}};if(a&&atlas){atlas->factor(n.p,2*a-1);atlas->factor(n.p,6*a-5);atlas->factor(n.p,6*a-1);addFactor(n.p,2,3);addFactor(n.p,3,1);atlas->factor(n.q,a,3);for(auto f:Factors{{2,18},{3,3},{5,3},{23,3},{29,3}})n.q.push_back(f);normalize(n.p);normalize(n.q);}return n;}
 unsigned m=a+(b-a)/2;Node l,r;
 if(threads>1&&b-a>=1024){auto task=async(launch::async,[=]{return walk(a,m,atlas,threads/2,reduced);});r=walk(m,b,atlas,threads-threads/2,reduced);l=task.get();}else{l=walk(a,m,atlas,1,reduced);r=walk(m,b,atlas,1,reduced);}
 if(atlas){auto g=intersectRemove(l.p,r.q);auto v=product(g,0,g.size());divide(l.x.p,v);divide(r.x.q,v);auto pp=sumFactors(l.p,r.p),qq=sumFactors(l.q,r.q);return {merge(std::move(l.x),std::move(r.x)),std::move(pp),std::move(qq)};}
 if(reduced){Z g;mpz_gcd(g.get_mpz_t(),l.x.p.get_mpz_t(),r.x.q.get_mpz_t());divide(l.x.p,g);divide(r.x.q,g);}
 return {merge(std::move(l.x),std::move(r.x)),{}, {}};
}
// Exact original strict window consumer, unchanged formula; only producer varies.
static Receipt candidate(unsigned digits,const string& mode){
 auto start=Clock::now();Profile prof;unsigned n=digits/14+2,bits=unsigned(ceil(digits*log2(10.0)))+64;Z decimal;auto tm=Clock::now();mpz_ui_pow_ui(decimal.get_mpz_t(),10,digits);prof.decimal+=elapsed(tm);
 for(unsigned attempt=0;attempt<16;++attempt){++prof.tries;tm=Clock::now();Triple s;
 if(mode=="original-plain")s=split(0,n,1000000000u);else if(mode=="original-cross")s=split(0,n,2);else if(mode=="valuation1"||mode=="valuation4"){Atlas atlas(6*n);s=walk(0,n,&atlas,mode=="valuation4"?4:1,true).x;}else if(mode=="plain4"||mode=="cross4")s=walk(0,n,nullptr,4,mode=="cross4").x;else throw runtime_error("mode");prof.split+=elapsed(tm);
 tm=Clock::now();Z scale=Z(1)<<bits,z,radicand=10005*scale*scale;mpz_sqrt(z.get_mpz_t(),radicand.get_mpz_t());prof.sqrt+=elapsed(tm);
 tm=Clock::now();Z pn=Z(-24)*(2*n-1)*(6*n-5)*(6*n-1),qn=C*Z(n)*n*n;Z lo=s.t,loD=s.q,hi=s.t*qn+s.p*pn*(A+B*n),hiD=s.q*qn;if(lo<=0||hi<=0)throw runtime_error("nonpositive");if(hi*loD<lo*hiD){swap(lo,hi);swap(loD,hiD);}Z numLow=Z(426880)*z*decimal*hiD,denLow=scale*hi;Z numHigh=Z(426880)*(z+1)*decimal*loD,denHigh=scale*lo;prof.endpoints+=elapsed(tm);
 tm=Clock::now();Z x=floor_div(numLow,denLow);bool admitted=numHigh<(x+1)*denHigh;prof.divisions+=elapsed(tm);if(admitted){tm=Clock::now();string output=x.get_str();auto digest=sha(output);prof.serialize+=elapsed(tm);prof.total=elapsed(start);prof.bits=mpz_sizeinbase(s.q.get_mpz_t(),2)+mpz_sizeinbase(s.p.get_mpz_t(),2)+mpz_sizeinbase(s.t.get_mpz_t(),2);return {digest,prof,output.size(),n};}n+=max(1u,n/16);bits+=max(32u,bits/16);
 }throw runtime_error("bounded admission failed");
}
// Compose the existing COMP5j power-of-five dyadic consumer with the
// same valuation producer. No change to the strict interval admission.
static Receipt dyadicCandidate(unsigned digits,bool valuation){
 auto start=Clock::now();Profile prof;unsigned n=digits/14+2,bits=unsigned(ceil(digits*log2(10.0)))+64;
 Z decimal;auto tm=Clock::now();mpz_ui_pow_ui(decimal.get_mpz_t(),5,digits);prof.decimal+=elapsed(tm);
 for(unsigned attempt=0;attempt<16;++attempt){++prof.tries;tm=Clock::now();Triple s;
  if(valuation){Atlas atlas(6*n);s=walk(0,n,&atlas,4,true).x;}else s=walk(0,n,nullptr,1,false).x;
  prof.split+=elapsed(tm);prof.bits=mpz_sizeinbase(s.p.get_mpz_t(),2)+mpz_sizeinbase(s.q.get_mpz_t(),2)+mpz_sizeinbase(s.t.get_mpz_t(),2);
  tm=Clock::now();Z pn=Z(-24)*(2*n-1)*(6*n-5)*(6*n-1),qn=C*Z(n)*n*n;
  if(n<2||((s.p<0)!=((n&1u)==0))||pn>=0||qn<=0||s.q<=0)throw runtime_error("signed source cone");
  Z num2=s.t*qn+s.p*pn*(A+B*n),den2=s.q*qn,num1=std::move(s.t),den1=std::move(s.q);
  {Z dead;s.p.swap(dead);}if(num1<=0||num2<=0)throw runtime_error("nonpositive endpoint");
  if(n&1u){swap(num1,num2);swap(den1,den2);}prof.endpoints+=elapsed(tm);
  tm=Clock::now();Z root;{Z rad=Z(10005)<<(2*bits);mpz_sqrt(root.get_mpz_t(),rad.get_mpz_t());}prof.sqrt+=elapsed(tm);
  tm=Clock::now();if(bits<digits)throw runtime_error("dyadic shift");Z x;
  {Z numerator=Z(426880)*root*decimal*den2;mpz_fdiv_q_2exp(numerator.get_mpz_t(),numerator.get_mpz_t(),bits-digits);x=floor_div(numerator,num2);}
  {Z dead;num2.swap(dead);}{Z dead;den2.swap(dead);}
  Z top=Z(426880)*(root+1)*decimal*den1;mpz_fdiv_q_2exp(top.get_mpz_t(),top.get_mpz_t(),bits-digits);
  bool admitted=top<(x+1)*num1;prof.divisions+=elapsed(tm);
  if(admitted){tm=Clock::now();string output=x.get_str();auto digest=sha(output);prof.serialize+=elapsed(tm);prof.total=elapsed(start);return {digest,prof,output.size(),n};}
  n+=max(1u,n/16);bits+=max(32u,bits/16);
 }throw runtime_error("bounded dyadic admission failed");
}
int main(int argc,char**argv){try{if(argc==2&&string(argv[1])=="check"){Atlas a(6*1024);size_t count=0;for(unsigned i=0;i<64;++i)for(unsigned w:{1u,2u,3u,7u,16u,64u,257u}){auto ref=split(i,i+w,2);auto n=walk(i,i+w,&a,1,true);if(ref.p!=n.x.p||ref.q!=n.x.q||ref.t!=n.x.t||abs(n.x.p)!=product(n.p,0,n.p.size())||n.x.q!=product(n.q,0,n.q.size()))throw runtime_error("coordinate/valuation mismatch");++count;}cout<<"CHECK "<<count<<endl;return 0;}if(argc!=3)return 2;unsigned d=stoul(argv[1]);if(d>10000000)return 2;string mode=argv[2];auto r=mode=="plain-power5"?dyadicCandidate(d,false):mode=="valuation4-power5"?dyadicCandidate(d,true):candidate(d,mode);size_t rss=0;ifstream in("/proc/self/status");string l;while(getline(in,l))if(l.rfind("VmHWM:",0)==0){istringstream s(l.substr(6));s>>rss;break;}cout<<fixed<<setprecision(4)<<"RESULT digits="<<d<<" mode="<<mode<<" total_ms="<<r.profile.total<<" split_ms="<<r.profile.split<<" sqrt_ms="<<r.profile.sqrt<<" endpoints_ms="<<r.profile.endpoints<<" division_ms="<<r.profile.divisions<<" rss_kib="<<rss<<" attempts="<<r.profile.tries<<" bits="<<r.profile.bits<<" sha="<<r.digest<<endl;return 0;}catch(const exception&e){cerr<<e.what()<<endl;return 1;}}
