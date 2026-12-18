#!/usr/bin/env python3
"""Literal fused shader CPU referee, not a Vulkan or SPIR-V execution test."""
import pathlib
import re
import subprocess
import tempfile

CPP = r'''
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <random>
#include <stdexcept>
#include <vector>
using uint=uint32_t;
using W=std::vector<uint>;
static void need(bool x){if(!x)throw std::runtime_error("fused literal parity");}
struct {uint x;} gl_GlobalInvocationID;
static uint uaddCarry(uint a,uint b,uint& c){uint64_t s=uint64_t(a)+b;c=uint(s>>32);return uint(s);}
static void umulExtended(uint a,uint b,uint& hi,uint& lo){uint64_t v=uint64_t(a)*b;hi=uint(v>>32);lo=uint(v);}
#include "literal.hpp"
static uint mul(uint a,uint b,uint p){return uint(uint64_t(a)*b%p);}
static uint powmod(uint a,uint n,uint p){uint z=1;for(;n;n>>=1,a=mul(a,a,p))if(n&1)z=mul(z,a,p);return z;}
static uint enc(uint a,uint p){return uint((uint64_t(a)<<32)%p);}
static uint ni(uint p){uint x=1;for(int i=0;i<5;++i)x*=2-p*x;need(p*x==1);return 0-x;}
static void dispatch(uint n,bool reverse){uint total=((n+63)/64)*64;for(uint t=0;t<total;++t){gl_GlobalInvocationID.x=reverse?total-1-t:t;invoke();}}
int main(){
 std::mt19937 rng(369);size_t cases=0,coords=0,addresses=0,wordChecks=0;
 for(uint p:{998244353u,1004535809u}){
  uint neg=ni(p),R=enc(1,p),ri=powmod(R,p-2,p);
  for(uint x:{0u,1u,p-1,p-2,R})for(uint y:{0u,1u,p-1,p-2,R}){
   pc.p=p;pc.negativeInverse=neg;need(mont(x,y)==mul(mul(x,y,p),ri,p));
   need(addmod(x,y)==(uint64_t(x)+y)%p);need(submod(x,y)==(uint64_t(x)+p-y)%p);wordChecks+=3;
  }
  for(bool inverse:{false,true})for(uint n=4;n<=16384;n*=2){
   for(uint h=1;h<=n/4;h*=2){
    uint root=powmod(3,(p-1)/(4*h),p);if(inverse)root=powmod(root,p-2,p);
    w.assign(7+3*h,0);for(uint j=0;j<h;++j)w[7+j]=enc(powmod(root,2*j,p),p);
    for(uint j=0;j<2*h;++j)w[7+h+j]=enc(powmod(root,j,p),p);
    W cover(n,0);for(uint i=0;i<n/4;++i){uint j=i%h,k=i/h*(4*h)+j;for(uint r=0;r<4;++r){uint q=k+r*h;need(q<n&&q%h==j&&(q/h)/4==i/h&&(q/h)%4==r);++cover[q];++addresses;}}
    need(std::all_of(cover.begin(),cover.end(),[](uint v){return v==1;}));
    for(uint mode=0;mode<3;++mode){
     W src(n);for(auto& x:src)x=mode==0?0:mode==1?p-1:rng()%p;
     a=src;pc={n,h,p,neg,7};dispatch(n/2,false);pc={n,2*h,p,neg,7+h};dispatch(n/2,false);W control=a;
     a=src;pc={n,h|0x80000000u,p,neg,7};dispatch(n/4,false);need(a==control);
     a=src;dispatch(n/4,true);need(a==control);
     for(uint i=0;i<n/4;++i){uint j=i%h,k=i/h*(4*h)+j;
      uint t=powmod(root,2*j,p),u=powmod(root,j,p),v=powmod(root,h+j,p);
      uint x=src[k],y=mul(src[k+h],t,p),z=src[k+2*h],b=mul(src[k+3*h],t,p);
      uint s=(x+y)%p,d=(x+p-y)%p,c=mul((z+b)%p,u,p),e=mul((z+p-b)%p,v,p);
      need(a[k]==(s+c)%p&&a[k+h]==(d+e)%p&&a[k+2*h]==(s+p-c)%p&&a[k+3*h]==(d+p-e)%p);coords+=4;
     }
     ++cases;
    }
   }
  }
 }
 std::cout<<"FUSED_LITERAL_PASS cases="<<cases<<" coordinates="<<coords<<" exclusive_addresses="<<addresses<<" word_checks="<<wordChecks<<"\n";
}
'''


def translate(path):
    text = re.sub(r'//[^\n]*', '', path.read_text())
    text, n = re.subn(r'^#version 450\s*', '', text)
    assert n == 1
    text, n = re.subn(r'layout\(local_size_x=64\) in;', '', text)
    assert n == 1
    text, n = re.subn(r'layout\(std430,set=0,binding=\d+\)\s+(?:readonly )?buffer \w+\s*\{\s*uint (\w+)\[\];\s*\};', r'W \1;', text)
    assert n == 2
    text, n = re.subn(r'layout\(push_constant\) uniform PC\s*\{([^{}]*)\}\s*pc;', r'struct PC {\1} pc;', text)
    assert n == 1
    text, n = re.subn(r'void main\(\)', 'void invoke()', text)
    assert n == 1 and not re.search(r'\b(layout|buffer|uniform|shared|barrier|inout|out)\b', text)
    return text


def main():
    root = pathlib.Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory(prefix='p9-fused-literal-') as tmp:
        p = pathlib.Path(tmp)
        (p/'literal.hpp').write_text(translate(root/'limb_ntt_butterfly_u32.comp'))
        (p/'check.cpp').write_text(CPP)
        subprocess.run(['g++','-O2','-std=c++17','-Wall','-Wextra','-Werror','-Wno-unused-variable',str(p/'check.cpp'),'-o',str(p/'check')],check=True,timeout=90)
        subprocess.run([str(p/'check')],check=True,timeout=90)


if __name__ == '__main__':
    main()
