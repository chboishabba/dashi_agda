#pragma once
// Extracted shared framing primitives, not a new bit chart.
// Donor PR #1559 modular_hyperfabric_wire.cpp at dcdc9fa64c7ab0c21de60554884c8bf6b14bb727
// blob fafc84fefc8de27014e0da797809bf780b8681cf. Classical signed radix and prefix coding; DASHI integration.
#include <boost/multiprecision/cpp_int.hpp>
#include <cstdint>
#include <vector>
#include <stdexcept>
#include <limits>
namespace dashi::native::wire {
using Z=boost::multiprecision::cpp_int;
using Word=std::vector<int>;
using Bytes=std::vector<std::uint8_t>;
inline void require(bool ok,const char* why){if(!ok)throw std::runtime_error(why);}
struct Limits {std::size_t trits=1000000,cells=100000,digits=32,value_bits=4096,table_bits=16000000;};
inline Word digits(Z n){require(n>=0,"negative counter");Word d;while(n!=0){int r=(n%3).convert_to<int>();if(r==2)r=-1;d.push_back(r);n=(n-r)/3;}return d;}
inline void putNat(Word& out,const Z& n,const Limits& l){auto d=digits(n);require(d.size()<=l.digits,"digits");out.insert(out.end(),d.size(),1);out.push_back(0);out.insert(out.end(),d.begin(),d.end());}
struct Cursor {const Word& w;const Limits& l;std::size_t p=0;
 int take(){require(p<w.size(),"truncated");return w[p++];}
 Z nat(){std::size_t k=0;while(p<w.size()&&w[p]==1){++p;require(++k<=l.digits,"digits");}require(take()==0,"delimiter");require(k<=w.size()-p,"truncated word");require(k==0||w[p+k-1]==1,"noncanonical");Z n=0;for(std::size_t i=k;i>0;--i)n=3*n+w[p+i-1];p+=k;require(n>=0,"negative");return n;}
};
inline Bytes pack(const Word& w,const Limits& l={}){require(w.size()<=l.trits,"trits");std::uint64_t n=0;for(auto t:w){require(t>=-1&&t<=1,"trit");n+=t==0?1:2;}require(n<=UINT32_MAX,"bit count");Bytes b(4+(n+7)/8);for(unsigned j=0;j<4;++j)b[j]=std::uint8_t(n>>(24-8*j));std::size_t p=0;auto put=[&](bool bit){if(bit)b[4+p/8]|=std::uint8_t(1u<<(7-p%8));++p;};for(auto t:w){put(t!=0);if(t)put(t<0);}return b;}
inline Word unpack(const Bytes& b,const Limits& l={}){require(b.size()>=4,"frame");std::uint64_t n=0;for(unsigned j=0;j<4;++j)n=(n<<8)|b[j];require(n<=2*std::uint64_t(l.trits)&&b.size()==4+(n+7)/8,"frame length");auto at=[&](std::size_t p){return (b[4+p/8]>>(7-p%8))&1;};for(auto p=n;p<8*((n+7)/8);++p)require(at(p)==0,"padding");Word w;for(std::size_t p=0;p<n;){int t=at(p++);if(t){require(p<n,"sign");t=at(p++)?-1:1;}w.push_back(t);require(w.size()<=l.trits,"trits");}return w;}

} // namespace dashi::native::wire
