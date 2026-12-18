// Device-only resident acceptance; literal source joins and GMP oracle.
#define PAPER9_LITERAL_NO_MAIN
#include "check_pi_gpu_literal_joins.cpp"
#include "pi_gpu_resident.hpp"
#include "pi_gpu_source_tree.hpp"
int main(int argc,char** argv){try{
 if(argc!=11){std::cerr<<"usage: resident valuation partial reduce init scan emit block offset refusal device\n";return 2;}
 std::array<const char*,9> shaders{argv[1],argv[2],argv[3],argv[4],argv[5],argv[6],argv[7],argv[8],argv[9]};
 std::array<const char*,6> original{argv[1],argv[2],argv[3],argv[4],argv[5],argv[6]};
 Host h(std::stoul(argv[10]));auto start=std::chrono::steady_clock::now();
 ResidentProducts gpu(h);gpu.setup(shaders);
 size_t exact=0,partials=0,joins=0;std::mt19937 rng(369);
 for(U n:{1u,255u,256u,257u,513u,4096u}){
  std::vector<ResidentProducts::Operand> inputs;
  for(unsigned mode=0;mode<3;++mode){
   U m=n==4096?4096:257;Words a(n),b(m);
   for(auto& x:a)x=mode==0?0u:mode==1?UINT32_MAX:U(rng());
   for(auto& x:b)x=mode==0?0u:mode==1?UINT32_MAX:U(rng());
   inputs.emplace_back(std::move(a),std::move(b));
  }
  auto got=gpu.run(inputs);
  for(size_t i=0;i<inputs.size();++i){
   auto& a=inputs[i].first;auto& b=inputs[i].second;
   Z z=readWords(got[i].data(),got[i].size());need(z==readWords(a.data(),a.size())*readWords(b.data(),b.size()));
   // Keep the original stage-by-stage comparator for representative sizes.
   if(n<=257&&i==2)need(z==deviceProductWords(h,original,a,b,partials));++exact;
  }
  std::cout<<"RESIDENT_BATCH n="<<n<<" exact_products="<<exact<<" submissions="<<gpu.submissions<<"\n"<<std::flush;
 }
 // Actual status injection into the final member of a multi-product batch.
 bool refused=false;try{(void)gpu.run({{{1},{1}},{{2},{3}}},true);}
 catch(const std::runtime_error& e){if(std::string(e.what())!="resident coefficient refusal")throw;refused=true;}
 need(refused);auto recovery=gpu.run({{{7},{9}}});need(readWords(recovery[0].data(),recovery[0].size())==63);
 P9::Atlas atlas(6*65);
 for(auto span:std::array<std::pair<unsigned,unsigned>,4>{{{0,2},{0,17},{3,19},{0,65}}}){
  unsigned a=span.first,b=span.second,m=a+(b-a)/2;
  auto l=P9::walk(a,m,&atlas,1,true),r=P9::walk(m,b,&atlas,1,true);
  auto cut=deviceCut(h,shaders[0],l,r);Z g=P9::product(cut.g,0,cut.g.size()),lp=l.x.p,rq=r.x.q;
  P9::divide(lp,g);P9::divide(rq,g);
  std::array<std::pair<Z,Z>,4> operands{{{lp,r.x.p},{l.x.q,rq},{l.x.t,rq},{lp,r.x.t}}};
  std::vector<ResidentProducts::Operand> input;
  for(auto& xy:operands)input.emplace_back(magnitude(xy.first),magnitude(xy.second));
  auto out=gpu.run(input);std::array<Z,4> z;
  for(size_t i=0;i<4;++i){z[i]=readWords(out[i].data(),out[i].size());auto& xy=operands[i];
   if((xy.first<0)!=(xy.second<0))z[i]=-z[i];need(z[i]==xy.first*xy.second);}
  Z t=z[2]+z[3];auto ref=split(a,b,2);need(z[0]==ref.p&&z[1]==ref.q&&t==ref.t);
  need(abs(z[0])==P9::product(cut.p,0,cut.p.size())&&z[1]==P9::product(cut.q,0,cut.q.size()));
  ++joins;std::cout<<"RESIDENT_LITERAL interval="<<a<<":"<<b<<" exact=1\n"<<std::flush;
 }
 size_t treeJoins=0;
 (void)paper9_gpu_tree::run(h,gpu,shaders[0],3,19,treeJoins);
 for(unsigned digits:{32u,128u,512u})paper9_gpu_tree::certifyDigits(h,gpu,shaders[0],digits,treeJoins);
 std::cout<<"RESIDENT_TREE_PASS joins="<<treeJoins<<" products="<<4*treeJoins<<" certified_cutoffs=3\n" ;
 std::cout<<"RESIDENT_GPU_PASS products="<<exact+4*joins<<" joins="<<joins<<" refusal_controls=1 recovery=1 resident_submissions="<<gpu.submissions<<" submit_fence_ms="<<gpu.submitMs<<" wall_ms="<<std::chrono::duration<double,std::milli>(std::chrono::steady_clock::now()-start).count()<<"\n";
 return 0;
}catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}}
