// Independent compact-trace verifier. No producer, valuation atlas, split,
// receipt writer or GPU headers. GMP is the integer arithmetic library.
#include <gmpxx.h>
#include <openssl/sha.h>
#include <algorithm>
#include <cstdint>
#include <cstring>
#include <chrono>
#include <cstdlib>
#include <limits>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
#include "paper9_native_replay_residual.hpp"
#include "paper9_native_replay_cut.hpp"
namespace {
using Z=mpz_class;
struct Triple { Z p,q,t; };
void require(bool ok,const char* msg){if(!ok)throw std::runtime_error(msg);}
std::string digest(const std::string& s){
 unsigned char h[SHA256_DIGEST_LENGTH];SHA256(reinterpret_cast<const unsigned char*>(s.data()),s.size(),h);
 std::ostringstream o;o<<std::hex<<std::setfill('0');for(auto b:h)o<<std::setw(2)<<unsigned(b);return o.str();
}
Z integer(const std::string& s){
 size_t i=!s.empty()&&s.front()=='-'?1:0;
 require(i<s.size()&&(s[i]!='0'||i+1==s.size()),"integer syntax");
 require(!(i==1&&s[i]=='0'),"negative zero syntax");
 for(size_t j=i;j<s.size();++j)require(s[j]>='0'&&s[j]<='9',"integer syntax");
 Z z;require(mpz_set_str(z.get_mpz_t(),s.c_str(),10)==0,"integer parse");return z;
}
unsigned checkedIndex(const std::string& s,unsigned limit){Z z=integer(s);require(z>=0&&z<=limit,"index bound");return static_cast<unsigned>(z.get_ui());}
Triple leaf(unsigned n){
 Z k=n,p=1,q=1;if(n){p=-24*(2*k-1)*(6*k-5)*(6*k-1);q=Z(640320)*640320*640320*k*k*k;}
 return {p,q,(13591409+Z(545140134)*k)*p};
}
Triple join(const Triple& l,const Triple& r){return {l.p*r.p,l.q*r.q,l.t*r.q+l.p*r.t};}
bool equal(const Triple& l,const Triple& r){return l.p==r.p&&l.q==r.q&&l.t==r.t;}
#include "paper9_native_replay_cache.hpp"
struct Trace {
 std::ifstream in;uint64_t remaining;uint64_t factors=0;
 ReplayCache* cache;std::string snapshot;size_t pos=0;bool cutAudit=false;uint64_t auditedCuts=0;
 explicit Trace(const char* path,ReplayCache* c=nullptr):in(path,std::ios::binary|std::ios::ate),remaining(0),cache(c){
  if(const char* flag=std::getenv("PAPER9_REPLAY_AUDIT_CUTS")){
   require(std::string(flag)=="0"||std::string(flag)=="1","cut audit flag");cutAudit=std::string(flag)=="1";
  }
  require(bool(in),"trace open");auto len=in.tellg();require(len>=0,"trace length");remaining=static_cast<uint64_t>(len);in.seekg(0);
  if(cache&&cache->budget){
   require(remaining<=512ull*1024*1024,"session trace snapshot bound");
   snapshot.resize(static_cast<size_t>(remaining));in.read(snapshot.data(),static_cast<std::streamsize>(remaining));
   require(bool(in)&&in.peek()==std::char_traits<char>::eof(),"trace snapshot read");
  }
 }
 void read(char* p,size_t n){require(n<=remaining,"truncated trace");
  if(cache&&cache->budget){std::memcpy(p,snapshot.data()+pos,n);pos+=n;}
  else{in.read(p,static_cast<std::streamsize>(n));require(bool(in),"trace read");}
  remaining-=n;
 }
 uint32_t u32(){unsigned char b[4];read(reinterpret_cast<char*>(b),4);return (uint32_t(b[0])<<24)|(uint32_t(b[1])<<16)|(uint32_t(b[2])<<8)|b[3];}
 void header(unsigned n){char h[7];read(h,7);require(std::string(h,7)=="P9GCD1\n"&&u32()==n,"compact header");require(remaining>=4ull*(n-1),"compact trace too short");}
 Triple walk(unsigned a,unsigned b){
  if(b-a==1)return leaf(a);
  size_t start=pos;ReplayCache::Key key{a,b};
  if(cache&&cache->budget){
   auto hit=cache->entries.find(key);
   if(hit!=cache->entries.end()){
    const auto& e=hit->second;auto n=e.bytes.size();
    if(n<=remaining&&std::memcmp(snapshot.data()+pos,e.bytes.data(),n)==0){
     pos+=n;remaining-=n;factors+=b-a-1;cache->reused+=b-a-1;++cache->hits;return e.value;
    }
    ++cache->mismatches;
   }
  }
  unsigned m=a+(b-a)/2;auto l=walk(a,m),r=walk(m,b);auto count=u32();Z g=1;++factors;
  if(cache)++cache->computed;
  if(count){
   auto limit=(std::min(mpz_sizeinbase(l.p.get_mpz_t(),2),mpz_sizeinbase(r.q.get_mpz_t(),2))+7)/8;
   require(count<=limit&&count<=remaining,"oversized compact factor");std::vector<unsigned char> bytes(count);
   read(reinterpret_cast<char*>(bytes.data()),count);require(bytes[0]!=0,"noncanonical factor");
   mpz_import(g.get_mpz_t(),count,1,1,1,0,bytes.data());require(g>1,"noncanonical unit factor");
   if(cutAudit)paper9_replay_cut::auditFactor(bytes.data(),count,g);
  }else if(cutAudit)paper9_replay_cut::auditFactor(nullptr,0,g);
  paper9_replay_cut::divide(l.p,r.q,g,cutAudit);if(cutAudit)++auditedCuts;
  require(r.q>0,"nonpositive quotient");auto v=join(l,r);require(v.q>0,"nonpositive denominator");
  if(cache&&cache->budget&&b-a>=256&&pos-start<=cache->budget)
   cache->retain(key,snapshot.substr(start,pos-start),v);
  return v;
 }
};
using Rows=std::map<std::string,std::vector<std::string>>;
Rows receipt(const char* path){
 const std::map<std::string,size_t> expanded={{"schema",1},{"formal_status",1},{"digits",1},{"cutoff",1},{"root_bits",1},{"prefix",3},{"next_prefix",3},{"sqrt",2},{"low",2},{"high",2},{"floor",1},{"sha",1}};
 const std::map<std::string,size_t> factorized={{"schema",1},{"formal_status",1},{"digits",1},{"cutoff",1},{"root_bits",1},{"sqrt",1},{"floor",1},{"sha",1}};
 std::ifstream in(path);require(bool(in),"receipt open");Rows rows;std::string line,key,v;
 while(std::getline(in,line)){
  std::istringstream s(line);require(bool(s>>key)&&expanded.count(key)&&!rows.count(key),"unexpected or duplicate field");
  auto& values=rows[key];while(s>>v)values.push_back(v);require(!values.empty()&&values.size()<=expanded.at(key),"field arity");
 }
 require(in.eof()&&rows.count("schema"),"receipt schema missing");
 const auto& schema=rows.at("schema")[0];
 require(schema=="paper9-gmp-native-coordinate-v1"||schema=="paper9-gmp-factorized-coordinate-v1","receipt schema");
 const auto& fields=schema=="paper9-gmp-factorized-coordinate-v1"?factorized:expanded;
 require(rows.size()==fields.size(),"receipt field set");
 for(const auto& f:fields)require(rows.count(f.first)&&rows.at(f.first).size()==f.second,"receipt field arity");
 require(rows.at("formal_status")[0]=="source_written_unaccepted","receipt status");
 if(schema=="paper9-gmp-factorized-coordinate-v1")for(const char* k:{"digits","cutoff","root_bits","sqrt","floor"})
  require(rows.at(k)[0].front()!='-',"factorized unsigned integer");
 return rows;
}
Z pow10(unsigned d){Z z;mpz_ui_pow_ui(z.get_mpz_t(),10,d);return z;}
}
std::string replay(const char* rp,const char* tp,const std::vector<std::string>& depthArgs,ReplayCache* cache){
 using Clock=std::chrono::steady_clock;
 auto phase=Clock::now();double parseSeconds=0,traceSeconds=0,coordinateSeconds=0,sqrtSeconds=0,cornerSeconds=0,residualSeconds=0,prefixSeconds=0;
 auto tick=[&](double& dest){auto now=Clock::now();dest=std::chrono::duration<double>(now-phase).count();phase=now;};
 bool shared=false,profile=false;
 if(const char* flag=std::getenv("PAPER9_REPLAY_ENDPOINT_MODE")){
  require(std::string(flag)=="direct"||std::string(flag)=="shared","endpoint mode");shared=std::string(flag)=="shared";
 }
 if(const char* flag=std::getenv("PAPER9_REPLAY_PROFILE")){
  require(std::string(flag)=="0"||std::string(flag)=="1","profile flag");profile=std::string(flag)=="1";
 }
 require(!depthArgs.empty(),"missing depths");auto rows=receipt(rp);
 bool factorized=rows.at("schema")[0]=="paper9-gmp-factorized-coordinate-v1";
 auto val=[&](const char* k,size_t i=0){return integer(rows.at(k).at(i));};
 auto triple=[&](const char* k){return Triple{val(k),val(k,1),val(k,2)};};
 unsigned d=checkedIndex(rows.at("digits")[0],100000000),n=checkedIndex(rows.at("cutoff")[0],10000000),bits=checkedIndex(rows.at("root_bits")[0],400000000);
 require(n>0&&bits>0,"positive indices");std::vector<unsigned> depths;
 for(const auto& arg:depthArgs){auto j=checkedIndex(arg,d);require(depths.empty()||depths.back()<j,"ordered distinct depths");depths.push_back(j);}
 require(depths.back()==d,"deepest depth required");tick(parseSeconds);
 Trace tr(tp,cache);tr.header(n);auto a=tr.walk(0,n);require(!tr.remaining&&tr.factors==n-1,"trace occurrence count or trailing data");
 if(cache)require(cache->computed+cache->reused==n-1,"cache occurrence count");
 if(tr.cutAudit)require(tr.auditedCuts+(cache?cache->reused:0)==n-1,"cut audit occurrence count");
 tick(traceSeconds);
 bool audit=false;
 if(const char* flag=std::getenv("PAPER9_REPLAY_AUDIT_COARSENING")){
  require(std::string(flag)=="0"||std::string(flag)=="1","coarsening audit flag");
  audit=std::string(flag)=="1";
 }
 auto next=leaf(n);Z delta=a.p*next.t;Triple b{a.p*next.p,a.q*next.q,a.t*next.q+delta};
 if(!factorized)require(equal(a,triple("prefix"))&&equal(b,triple("next_prefix")),"literal source coordinates");
 require(a.q>0&&b.q>0&&a.t>0&&b.t>0,"positive prefixes");tick(coordinateSeconds);
 Z r=val("sqrt"),s=factorized?Z(Z(1)<<bits):val("sqrt",1);require(s==(Z(1)<<bits)&&r>=0,"sqrt scale/sign");
 Z target=Z(10005)<<(2*bits),square=r*r;
 require(square<=target&&target<square+2*r+1,"sqrt witness");
 if(audit)require(target==10005*s*s&&r*r<=target&&target<(r+1)*(r+1),"sqrt direct audit");
 tick(sqrtSeconds);
 // b.t*a.q-a.t*b.q = a.p*next.t*a.q, and a.q>0.
 // Only the sign of the original signed adjacent product is needed.
 bool swapped=delta<0;
 if(audit)require(swapped==(a.t*b.q>b.t*a.q),"adjacent order direct audit");
 const Triple *lo=&a,*hi=&b;if(swapped)std::swap(lo,hi);
 Z ln,ld,un,ud;
 if(!factorized||!shared||audit){
 if(shared){
  // Literal corners share the same parent numerator. The adjacent Q
  // is a small-leaf multiple; both dyadic denominators are shifts.
  Z unit=426880*a.q,parent=r*unit,parentUpper=parent+unit;
  ln=swapped?parent:Z(parent*next.q);un=swapped?Z(parentUpper*next.q):parentUpper;
  ld=hi->t<<bits;ud=lo->t<<bits;
  if(audit)require(ln==426880*r*hi->q&&un==426880*(r+1)*lo->q&&ld==s*hi->t&&ud==s*lo->t,"shared corner direct audit");
 }else{ln=426880*r*hi->q;ld=s*hi->t;un=426880*(r+1)*lo->q;ud=s*lo->t;}
 }
 if(!factorized)require(ln==val("low")&&ld==val("low",1)&&un==val("high")&&ud==val("high",1),"window corners");
 Z x=val("floor");tick(cornerSeconds);
 // Ordered positive series views and r<=r+1 imply ordered corners.
 // Paper9NativeReplayEndpointExact.cornerCross pays the algebra.
 if(audit)require(ln*ud<=un*ld,"corner order direct audit");
 require(x>=0,"floor sign");
 if(!factorized||!shared||audit)require(ld>0&&ud>0,"corner denominator signs");
 auto direct=[&](){Z ten=pow10(d);return paper9_replay_residual::Residuals{ten*ln-x*ld,(x+1)*ud-ten*un,ld,0};};
 if(shared){
  auto z=paper9_replay_residual::shared(a.q,a.t,next.q,delta,r,x,d,bits);
  if(audit){auto v=direct();require((z.lower<<z.removedBits)==v.lower&&(z.upper<<z.removedBits)==v.upper&&(z.lowerDen<<z.removedBits)==v.lowerDen,"shared residual direct audit");}
  require(paper9_replay_residual::admitted(z),"strict floor");
 }else require(paper9_replay_residual::admitted(direct()),"strict floor");
 tick(residualSeconds);
 // integer() already checked the canonical decimal grammar and exact
 // parse; the admitted nonnegative x owns those same literal digits.
 auto text=shared?rows.at("floor")[0]:x.get_str();
 if(audit)require(text==x.get_str(),"decimal literal direct audit");
 auto sha=digest(text);require(text.size()==size_t(d)+1&&text.front()=='3'&&sha==rows.at("sha")[0],"decimal shape/digest");
 // Deepest admitted half-open bucket is contained in every coarsened
 // decimal bucket (BishopPiDecimalSourceCarryExact.receiptDropPrefix,
 // receiptUpperAllShallow). Canonical decimal prefix is the quotient.
 // The original independent cross checks remain a diagnostic comparator.
 std::ostringstream out;out<<"{\"digits\":"<<d<<",\"n\":"<<n<<",\"bits\":"<<bits<<",\"sha256\":\""<<sha<<"\",\"prefixes\":[";
 for(size_t i=0;i<depths.size();++i){auto j=depths[i];auto v=text.substr(0,size_t(j)+1);
  if(audit&&j!=d){Z y=integer(v),p=pow10(j),divisor=pow10(d-j),q;mpz_fdiv_q(q.get_mpz_t(),x.get_mpz_t(),divisor.get_mpz_t());require(q==y,"coarsened quotient");require(y*ld<=ln*p&&ln*p<(y+1)*ld&&un*p<(y+1)*ud,"coarsened floor");}
  if(i)out<<',';
  out<<"{\"depth\":"<<j<<",\"floor\":\""<<v<<"\",\"sha256\":\""<<(j==d?sha:digest(v))<<"\"}";
 }
 out<<"]}";tick(prefixSeconds);
 if(profile)std::cerr<<"P9_REPLAY_PHASE digits="<<d<<" endpoint="<<(shared?"shared":"direct")<<" audit="<<audit<<" receipt="<<(factorized?"factorized":"expanded")
  <<" parse_s="<<parseSeconds<<" trace_s="<<traceSeconds<<" coordinate_s="<<coordinateSeconds<<" sqrt_s="<<sqrtSeconds
  <<" corner_s="<<cornerSeconds<<" residual_s="<<residualSeconds<<" prefix_s="<<prefixSeconds<<"\n";
 if(tr.cutAudit)std::cerr<<"P9_CUT_AUDIT computed="<<tr.auditedCuts<<" reused="<<(cache?cache->reused:0)<<"\n";
 return out.str();
}
int main(int argc,char** argv){try{
 require(argc>=4,"usage: native_replay receipt trace depth... | --session budget receipt trace count depth... ...");
 if(std::string(argv[1])!="--session"){
  std::vector<std::string> ds(argv+3,argv+argc);std::cout<<replay(argv[1],argv[2],ds,nullptr)<<'\n';return 0;
 }
 ReplayCache cache(checkedIndex(argv[2],1073741824));int i=3;unsigned index=0;
 while(i<argc){
  require(argc-i>=4,"session request arity");const char* rp=argv[i++];const char* tp=argv[i++];
  auto count=checkedIndex(argv[i++],10000);require(count&&count<=static_cast<unsigned>(argc-i),"session depth count");
  std::vector<std::string> ds(argv+i,argv+i+count);i+=count;cache.reset();
  auto started=std::chrono::steady_clock::now();auto result=replay(rp,tp,ds,&cache);
  double seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-started).count();
  std::cout<<"{\"index\":"<<index++<<",\"result\":"<<result<<",\"computed\":"<<cache.computed<<",\"reused\":"<<cache.reused
   <<",\"hits\":"<<cache.hits<<",\"mismatches\":"<<cache.mismatches<<",\"retained\":"<<cache.retained<<",\"peak\":"<<cache.peak<<",\"seconds\":"<<std::setprecision(17)<<seconds<<"}\n";
 }
 require(index>0,"empty session");return 0;
}catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}}
