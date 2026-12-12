// Literal block scan under a synchronous barrier model, not Vulkan execution.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <random>
#include <stdexcept>
#include <vector>
using uint=uint32_t;
static void need(bool v){if(!v)throw std::runtime_error("hierarchical carry mismatch");}
struct uvec4{uint x=0,y=0,z=0,w=0;uvec4()=default;uvec4(uint a,uint b,uint c,uint d):x(a),y(b),z(c),w(d){} uint operator[](uint i)const{need(i<4);return i==0?x:i==1?y:i==2?z:w;}};
struct {uint x;} gl_GlobalInvocationID;
static uint uaddCarry(uint a,uint b,uint& c){uint64_t s=uint64_t(a)+b;c=uint(s>>32);return uint(s);}
#include "hierarchy_shaders.hpp"
using V=std::vector<uvec4>;
static bool equal(uvec4 a,uvec4 b){return a.x==b.x&&a.y==b.y&&a.z==b.z&&a.w==b.w;}
static void dispatch(uint n,void(*invoke)()){for(uint i=0;i<(n+63)/64*64;++i){gl_GlobalInvocationID.x=i;invoke();}}
struct Blocks{V local,summary;};
static Blocks block(const V& source){
 uint n=uint(source.size()),groups=(n+255)/256;Blocks out{V(n),V(groups)};
 for(uint q=0;q<groups;++q){std::array<uvec4,256> sh,v;
  for(uint l=0;l<256;++l){uint i=q*256+l;sh[l]=i<n?source[i]:uvec4(0,0,1,2);}
  for(uint s=1;s<256;s*=2){for(uint l=0;l<256;++l){v[l]=sh[l];if(l>=s)v[l]=compose(v[l],sh[l-s]);}sh=v;}
  for(uint l=0;l<256;++l){uint i=q*256+l;if(i<n)out.local[i]=sh[l];if(i<n&&(l==255||i==n-1))out.summary[q]=sh[l];}
 }return out;
}
static V offset(V local,V prefix){namespace O=limb_carry_offset_u32;O::localPrefix=std::move(local);O::blockPrefix=std::move(prefix);uint n=uint(O::localPrefix.size());O::fullPrefix.assign(n,{});O::pc={n};dispatch(n,O::invoke);return std::move(O::fullPrefix);}
static V hierarchical(const V& source,unsigned& stages){auto a=block(source);stages=1;if(a.summary.size()==1)return a.local;auto b=block(a.summary);++stages;if(b.summary.size()>1){auto c=block(b.summary);++stages;need(c.summary.size()==1);b.local=offset(std::move(b.local),std::move(c.local));++stages;}++stages;return offset(std::move(a.local),std::move(b.local));}
static void checkFusedEmit(const V& input,const V& full){
 auto a=block(input);auto b=block(a.summary);V summaries=b.local;
 if(b.summary.size()>1){auto c=block(b.summary);need(c.summary.size()==1);summaries=offset(std::move(summaries),std::move(c.local));}
 namespace F=limb_carry_emit_blocks_u32;namespace E=limb_carry_emit_u32;
 uint n=uint(input.size());
 F::localPrefix=a.local;F::blockPrefix=std::move(summaries);F::words.assign(n+1,0);F::pc={n};dispatch(n,F::invoke);
 E::scanned=full;E::words.assign(n+1,0);E::pc={n};dispatch(n,E::invoke);
 need(F::words==E::words);
}
// Independent ordered sequential oracle, all three incoming carries.
static void checkMaps(const V& input,const V& out){std::array<uint,3> p{0,1,2};for(size_t i=0;i<input.size();++i){auto f=input[i];for(auto& k:p){k=k==0?f.y:k==1?f.z:f.w;}need(equal(out[i],uvec4(f.x,p[0],p[1],p[2])));}}
int main(){std::mt19937 rng(369);uint64_t maps=0,columns=0,fusedColumns=0;unsigned cases=0;
 for(uint n:{1u,2u,255u,256u,257u,511u,512u,513u,8193u,65535u,65536u,65537u,1048578u}){
  V in(n);for(auto& f:in)f=uvec4(rng(),rng()%3,rng()%3,rng()%3);unsigned stages;auto out=hierarchical(in,stages);checkMaps(in,out);checkFusedEmit(in,out);fusedColumns+=n+1;need(stages==(n<=256?1u:n<=65536?3u:5u));maps+=n;
  // Actual carry initializer and emitter; random 3-word columns.
  namespace I=limb_carry_init_u32;namespace E=limb_carry_emit_u32;
  I::coefficient.assign(n,{});for(auto& f:I::coefficient)f=uvec4(rng(),rng(),rng(),0);I::pc={n};I::transition.assign(n+2,{});dispatch(n+2,I::invoke);
  auto pref=hierarchical(I::transition,stages);checkMaps(I::transition,pref);checkFusedEmit(I::transition,pref);fusedColumns+=n+3;E::scanned=std::move(pref);E::pc={n+2};E::words.assign(n+3,0);dispatch(n+2,E::invoke);
  uint64_t carry=0;for(uint i=0;i<n+2;++i){uint64_t sum=carry;if(i<n)sum+=I::coefficient[i].x;if(i&&i-1<n)sum+=I::coefficient[i-1].y;if(i>=2&&i-2<n)sum+=I::coefficient[i-2].z;need(E::words[i]==uint(sum));carry=sum>>32;need(E::scanned[i].y==carry);++columns;}need(E::words.back()==carry);++cases;
  std::cout<<"HIERARCHY_CASE n="<<n<<" stages="<<stages<<'\n';
 }
 std::cout<<"P9_LITERAL_HIERARCHY_PASS cases="<<cases<<" maps="<<maps<<" columns="<<columns<<" fused_words="<<fusedColumns<<'\n';
}
