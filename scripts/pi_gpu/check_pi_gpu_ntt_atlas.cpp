// Independent CPU model of resident shader indexing and exact CRT admission.
// NOT actual SPIR-V or GPU execution.
#define main paper9_integer_model_main
#include "check_pi_gpu_integer_fibres.cpp"
#undef main
#include "pi_gpu_ntt_exact.hpp"
#include <chrono>
#include <iomanip>
using namespace paper9_ntt;
static void reversePairs(W& a){
 U n=a.size(),bits=0;for(U v=n;v>1;v>>=1)++bits;
 for(U i=0;i<n;++i){U j=0;for(U k=0;k<bits;++k)j=(j<<1)|((i>>k)&1u);if(i<j)std::swap(a[i],a[j]);}
}
static void stages(W& a,U p,bool inverse,U cap,const W& table){
 Montgomery m(p);U n=a.size();reversePairs(a);
 for(U half=1;half<n;half*=2){
  U base=twiddleBase(cap,p,inverse,half);
  for(U i=0;i<n/2;++i){
   U j=i%half,k=(i/half)*(2*half)+j,x=a[k],y=m.product(a[k+half],table.at(base+j)),s=x+y;
   a[k]=s>=p?s-p:s;a[k+half]=x>=y?x-y:x+p-y;
  }
 }
}
static W atlasResidue(const W& a,const W& b,U n,U p,U cap,const W& table){
 Montgomery m(p);W x(n),y(n);
 for(size_t i=0;i<a.size();++i){x[2*i]=m.encode(a[i]&65535u);x[2*i+1]=m.encode(a[i]>>16);}
 for(size_t i=0;i<b.size();++i){y[2*i]=m.encode(b[i]&65535u);y[2*i+1]=m.encode(b[i]>>16);}
 stages(x,p,false,cap,table);stages(y,p,false,cap,table);
 for(U i=0;i<n;++i)x[i]=m.product(x[i],y[i]);
 stages(x,p,true,cap,table);U inv=powmod(n,p-2,p);
 for(auto& v:x)v=m.product(v,inv);return x;
}
int main(){try{
 constexpr U cap=1u<<17;
 auto table=twiddleAtlas(cap);size_t atlasChecks=0,residueChecks=0,products=0,refusals=0;
 for(U p:{p0,p1}){Montgomery m(p);
  for(bool dir:{false,true})for(U half=1;half<cap;half*=2){
   U w=powmod(root,(p-1)/(2*half),p);if(dir)w=powmod(w,p-2,p);
   U base=twiddleBase(cap,p,dir,half);
   for(U j=0;j<half;++j){need(m.decode(table.at(base+j))==powmod(w,j,p));++atlasChecks;}
  }
 }
 std::mt19937 rng(9369);
 for(size_t n:{1,2,31,255,256,257,513,4096,32768}){
  size_t m=n==32768?16385:n==4096?4096:257;
  for(unsigned mode=0;mode<3;++mode){
   W a(n),b(m);for(auto& v:a)v=mode==0?0u:mode==1?UINT32_MAX:U(rng());
   for(auto& v:b)v=mode==0?0u:mode==1?UINT32_MAX:U(rng());
   auto s=shape(a,b);auto x=atlasResidue(a,b,s.n,p0,cap,table),y=atlasResidue(a,b,s.n,p1,cap,table);
   need(x==residue(a,b,s.n,p0)&&y==residue(a,b,s.n,p1));residueChecks+=2*s.n;
   auto out=reconstruct(s,x,y);need(readWords(out.data(),out.size())==readWords(a.data(),a.size())*readWords(b.data(),b.size()));++products;
  }
 }
 auto reject=[&](auto test){bool refused=false;try{test();}catch(const std::runtime_error&){refused=true;}need(refused);++refusals;};
 auto s=shape(W{1},W{1});
 reject([&]{auto x=W(s.n),y=x;x[0]=p0;reconstruct(s,x,y);});
 reject([&]{auto x=W(s.n),y=x;x.back()=1;reconstruct(s,x,y);});
 reject([&]{auto x=W(s.n),y=x;x[0]=1;y[0]=2;reconstruct(s,x,y);});
 reject([&]{reconstruct(s,W(1),W(s.n));});
 reject([&]{twiddleAtlas(3);});
 reject([&]{twiddleBase(cap,p0,false,3);});
 std::cout<<"ATLAS_PASS twiddles="<<atlasChecks<<" residue_words="<<residueChecks<<" products="<<products<<" refusals="<<refusals<<"\n";
 using Clock=std::chrono::steady_clock;
 auto ms=[](auto t){return std::chrono::duration<double,std::milli>(Clock::now()-t).count();};
 for(size_t n:{256,4096,32768}){
  W a(n),b(n);for(auto& v:a)v=rng();for(auto& v:b)v=rng();
  std::vector<double> nt,gt;
  // Force evaluation: GMP expression templates must not reference
  // temporary input integers or be timed before actual multiplication.
  Z exact=readWords(a.data(),n)*readWords(b.data(),n);
  for(unsigned rep=0;rep<3;++rep)for(unsigned k=0;k<2;++k){
   if((rep+k)%2==0){auto t=Clock::now();auto out=product(a,b);nt.push_back(ms(t));need(readWords(out.data(),out.size())==exact);}
   else{auto t=Clock::now();Z z=readWords(a.data(),n)*readWords(b.data(),n);W out(2*n);size_t count=0;mpz_export(out.data(),&count,-1,sizeof(U),0,0,z.get_mpz_t());gt.push_back(ms(t));need(count<=out.size()&&readWords(out.data(),out.size())==exact);}
  }
  std::sort(nt.begin(),nt.end());std::sort(gt.begin(),gt.end());
  std::cout<<std::fixed<<std::setprecision(6)<<"CPU_NTT_BENCH words="<<n<<" ntt_ms="<<nt[1]<<" gmp_ms="<<gt[1]<<"\n";
 }
 return 0;
}catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}}
