// Johl Brown / DASHI; ChatGPT-assisted. Bounded residual-row exact cover.
// Classical exact cover branching. Fixed 192-row, 576-column reference.
#include <array>
#include <vector>
#include <unordered_set>
#include <iostream>
#include <fstream>
#include <cstdint>
using namespace std;
using R=array<uint64_t,3>; using B=array<uint64_t,9>;
struct Hash{size_t operator()(R const&r)const{uint64_t h=0x9e3779b97f4a7c15ULL;for(auto x:r){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;h^=x+(h<<6)+(h>>2);}return h;}};
int n,m,k,p;vector<array<int,3>> C;vector<int> bank,pins,witness;vector<R> masks;vector<B> post,conf;uint64_t nodes=0,hits=0,scans=0,edges=0,cap;unordered_set<R,Hash> memo;vector<pair<R,int>> proof;
void setb(B&b,int i){b[i/64]|=1ULL<<(i%64);} void setr(R&r,int i){r[i/64]|=1ULL<<(i%64);} bool has(R const&r,int i){return r[i/64]>>(i%64)&1;}
int solve(R const&u,B const&a){if(nodes>=cap)return -1;++nodes;if(!(u[0]|u[1]|u[2]))return 1;if(memo.count(u)){++hits;return 0;}int best=-1,sz=100;B opts{};for(int w=0;w<3&&sz;w++)for(uint64_t x=u[w];x;x&=x-1){int r=w*64+__builtin_ctzll(x),v=0;B d{};++scans;for(int i=0;i<9;i++){d[i]=a[i]&post[r][i];v+=__builtin_popcountll(d[i]);}if(v<sz){best=r;sz=v;opts=d;if(!v)break;}}for(int w=0;w<9;w++)for(uint64_t x=opts[w];x;x&=x-1){int j=w*64+__builtin_ctzll(x);++edges;R v=u;B b=a;for(int i=0;i<3;i++)v[i]&=~masks[j][i];for(int i=0;i<9;i++)b[i]&=~conf[j][i];int z=solve(v,b);if(z==1){witness.push_back(j);return 1;}if(z<0)return -1;}memo.insert(u);proof.push_back({u,best});return 0;}
int main(int argc,char**argv){if(argc!=4)return 2;int branch=stoi(argv[1]);cap=stoull(argv[2]);cin>>n>>m>>k>>p;if(n!=192||m!=576)return 3;C.resize(m);masks.resize(m);post.resize(n);conf.resize(m);for(int j=0;j<m;j++)for(int&r:C[j]){cin>>r;setr(masks[j],r);setb(post[r],j);}bank.resize(k);pins.resize(p);B a{};for(int&j:bank){cin>>j;setb(a,j);}for(int&j:pins)cin>>j;if(branch>=0)pins.push_back(branch);for(int j=0;j<m;j++)for(int r:C[j])for(int w=0;w<9;w++)conf[j][w]|=post[r][w];R u{~0ULL,~0ULL,~0ULL};for(int j:pins){for(int r:C[j])if(!has(u,r))return 4;for(int w=0;w<3;w++)u[w]&=~masks[j][w];for(int w=0;w<9;w++)a[w]&=~conf[j][w];}int z=solve(u,a);cerr<<"branch="<<branch<<" status="<<z<<" nodes="<<nodes<<" memoHits="<<hits<<" scans="<<scans<<" edges="<<edges<<" proof="<<proof.size()<<"\n";if(z==1){for(int j:pins)cout<<j<<" ";for(int j:witness)cout<<j<<" ";cout<<"\n";}if(z==0){ofstream f(argv[3],ios::binary);for(auto&[r,b]:proof){f.write(reinterpret_cast<char*>(r.data()),24);uint32_t t=b;f.write(reinterpret_cast<char*>(&t),4);}if(!f)return 5;}return 0;}
