// Johl Brown / DASHI; ChatGPT-assisted. Classical exact-cover branching,
// persistent postorder refusal DAG. Fixed 192-row/576-column reference.
#include <array>
#include <vector>
#include <unordered_set>
#include <iostream>
#include <fstream>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <algorithm>
using namespace std;
using R=array<uint64_t,3>; using B=array<uint64_t,9>;
struct Hash{size_t operator()(R const&r)const{uint64_t h=0x9e3779b97f4a7c15ULL;for(auto x:r){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;h^=x+(h<<6)+(h>>2);}return h;}};
struct Record{R u;uint32_t r;};
vector<array<int,3>> C;vector<R> masks;vector<B> post,conf;vector<int> pins,witness;B bank{};array<int64_t,576> priority{};R root{~0ULL,~0ULL,~0ULL};
unordered_set<R,Hash> memo;vector<Record> proof;
uint64_t cap,nodes=0,hits=0,scans=0,edges=0,load=0,keep=0,drop=0,loadChecks=0;
void ck(bool a,const char*b){if(!a)throw runtime_error(b);}bool has(R const&r,int i){return r[i/64]>>(i%64)&1;}bool nonzero(R const&r){return r[0]|r[1]|r[2];}bool sub(R const&a,R const&b){for(int i=0;i<3;i++)if(a[i]&~b[i])return false;return true;}R minusR(R a,R const&b){for(int i=0;i<3;i++)a[i]&=~b[i];return a;}void setb(B&b,int j){b[j/64]|=1ULL<<(j%64);}void setr(R&r,int j){r[j/64]|=1ULL<<(j%64);}bool inbank(int j){return bank[j/64]>>(j%64)&1;}
void save(R const&u,uint32_t r){if(memo.insert(u).second)proof.push_back({u,r});}
// Explicit little-endian 28-byte format, compatible with prior certificate.
uint64_t readle(unsigned char const*p,int n){uint64_t v=0;for(int i=0;i<n;i++)v|=uint64_t(p[i])<<(8*i);return v;}void writele(ostream&f,uint64_t x,int n){for(int i=0;i<n;i++)f.put(char(x>>(8*i)));}
void importProof(string const&path){ifstream f(path,ios::binary);ck(bool(f),"open checkpoint");unsigned char b[28];while(f.read((char*)b,28)){++load;R u{readle(b,8),readle(b+8,8),readle(b+16,8)};auto r=readle(b+24,4);ck(r<192&&nonzero(u)&&has(u,r),"malformed checkpoint record");if(!sub(u,root)){++drop;continue;}if(memo.count(u)){++drop;continue;}bool good=true;for(int w=0;w<9&&good;w++)for(uint64_t x=post[r][w]&bank[w];x;x&=x-1){++loadChecks;int j=w*64+__builtin_ctzll(x);if(sub(masks[j],u)&&!memo.count(minusR(u,masks[j]))){good=false;break;}}if(good){save(u,r);++keep;}else ++drop;}ck(f.eof()&&f.gcount()==0,"truncated checkpoint");}
int solve(R const&u,B const&a){if(nodes>=cap)return -1;++nodes;if(!nonzero(u))return 1;if(memo.count(u)){++hits;return 0;}int best=-1,sz=577;B opts{};for(int w=0;w<3&&sz;w++)for(uint64_t x=u[w];x;x&=x-1){int r=w*64+__builtin_ctzll(x),v=0;B d{};++scans;for(int i=0;i<9;i++){d[i]=a[i]&post[r][i];v+=__builtin_popcountll(d[i]);}if(v<sz){best=r;sz=v;opts=d;if(!v)break;}}vector<int> order;for(int w=0;w<9;w++)for(uint64_t x=opts[w];x;x&=x-1)order.push_back(w*64+__builtin_ctzll(x));stable_sort(order.begin(),order.end(),[](int j,int k){return priority[j]>priority[k];});for(int j:order){++edges;R v=minusR(u,masks[j]);B b=a;for(int i=0;i<9;i++)b[i]&=~conf[j][i];int z=solve(v,b);if(z==1){witness.push_back(j);return 1;}if(z<0)return -1;}save(u,best);return 0;}
int main(int argc,char**argv){try{ck(argc>=3,"usage: cap output [checkpoint ...]");cap=stoull(argv[1]);int n,m,k,p;ck(bool(cin>>n>>m>>k>>p)&&n==192&&m==576&&k>=0&&k<=m&&p>=0&&p<=64,"source size");C.resize(m);masks.resize(m);post.resize(n);conf.resize(m);for(int j=0;j<m;j++)for(int&r:C[j]){ck(bool(cin>>r)&&r>=0&&r<n&&!has(masks[j],r),"original triple");setr(masks[j],r);setb(post[r],j);}for(int i=0,j;i<k;i++){ck(bool(cin>>j)&&j>=0&&j<m&&!inbank(j),"bank");setb(bank,j);}B a=bank;for(int j=0;j<m;j++)for(int r:C[j])for(int w=0;w<9;w++)conf[j][w]|=post[r][w];for(int i=0,j;i<p;i++){ck(bool(cin>>j)&&j>=0&&j<m&&inbank(j)&&sub(masks[j],root),"pins");pins.push_back(j);root=minusR(root,masks[j]);for(int w=0;w<9;w++)a[w]&=~conf[j][w];}for(int i=3;i<argc;i++){string t=argv[i];if(t=="--priority"){ck(++i<argc,"priority path");ifstream pf(argv[i]);for(auto &x:priority)ck(bool(pf>>x),"priority input");}else importProof(t);}auto prior=proof.size();int z=solve(root,a);ofstream f(argv[2],ios::binary);ck(bool(f),"output");for(auto const&t:proof){for(auto x:t.u)writele(f,x,8);writele(f,t.r,4);}f.close();ck(bool(f),"write checkpoint");cerr<<"{\"status\":\""<<(z==1?"WITNESS":z==0?"REFUSED":"UNKNOWN")<<"\",\"nodes\":"<<nodes<<",\"memoHits\":"<<hits<<",\"rowScans\":"<<scans<<",\"edges\":"<<edges<<",\"loaded\":"<<load<<",\"kept\":"<<keep<<",\"dropped\":"<<drop<<",\"loadChecks\":"<<loadChecks<<",\"newProofNodes\":"<<proof.size()-prior<<",\"totalProofNodes\":"<<proof.size()<<",\"outputBytes\":"<<proof.size()*28ULL<<"}\n";if(z==1){for(int j:pins)cout<<j<<" ";for(int j:witness)cout<<j<<" ";cout<<"\n";}return 0;}catch(exception const&e){cerr<<e.what()<<"\n";return 2;}}
