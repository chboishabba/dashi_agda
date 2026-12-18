// Deterministic big-integer oracle for the shared host/device limb routines.
// No GPU, no source interpreter; arithmetic test of the exact device code.
#include "gpu_fractran_core.hpp"
#include <boost/multiprecision/cpp_int.hpp>
#include <random>
#include <stdexcept>
#include <iostream>
#include <vector>
namespace K=dashi::fractran::gpu;
using boost::multiprecision::cpp_int;
using K::U;
static void need(bool b){if(!b)throw std::logic_error("limb arithmetic mismatch");}
static cpp_int read(const std::vector<U>& a){cpp_int n=0;for(auto i=a.rbegin();i!=a.rend();++i){n<<=32;n+=*i;}return n;}
int main(){
    std::mt19937 rng(9384);unsigned count=0,refusals=0;
    for(U w:{1u,2u,4u,16u,128u})for(int trial=0;trial<1000;++trial){
        std::vector<U> a(w),k(w),q(w);for(U i=0;i<w;++i){a[i]=rng();k[i]=rng();}
        if(trial%3==0){for(auto& x:k)x=0;k[0]=rng()%10;}
        U m=rng();if(!m)m=1;if(trial%4==0)m=1;
        auto orig=a;cpp_int A=read(a),R=read(k),cap=1;
        for(U i=0;i<w;++i)cap*=4294967296ull;
        K::quotient(a.data(),w,m,q.data());need(read(q)==A/m);
        for(bool sub:{false,true}){
            a=orig;cpp_int expected=A;
            if(sub)expected-=R*m;else expected+=R*m;
            bool fit=expected>=0&&expected<cap;
            need(K::change(a.data(),k.data(),w,m,sub,false)==fit);need(a==orig);
            if(fit){need(K::change(a.data(),k.data(),w,m,sub,true));need(read(a)==expected);}
            else ++refusals;
            ++count;
        }
    }
    need(count==10000&&refusals==6170);
    std::cout<<"exact limb operations="<<count<<" width refusals="<<refusals<<" quotient cases=5000\n";
}
