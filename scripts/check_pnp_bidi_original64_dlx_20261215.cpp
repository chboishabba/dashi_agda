// Johl Brown / DASHI, agent-assisted.
// Reference diagnostic: Knuth Algorithm X with dancing links.
// Original incidence only; shuffled original column insertion order.
// WITNESS is independently replayed. Exhaustion is NOT a proof certificate.
#include <bits/stdc++.h>
using namespace std;
struct DLX {
 vector<int>L,R,U,D,C,S,J,path,answer; int n,sz; uint64_t nodes=0,cap; int md=0; bool stopped=false; mt19937 rng; chrono::steady_clock::time_point end;
 DLX(int n_,int m,unsigned seed,uint64_t lim,int ms):n(n_),sz(n_+1),cap(lim),rng(seed){int len=n+1+3*m;L.resize(len);R.resize(len);U.resize(len);D.resize(len);C.resize(len);J.resize(len);S.resize(n+1);for(int i=0;i<=n;i++){L[i]=(i+n)%(n+1);R[i]=(i+1)%(n+1);U[i]=D[i]=i;C[i]=i;}end=chrono::steady_clock::now()+chrono::milliseconds(ms);}
 void add(int j,array<int,3>a){int first=sz;for(int k=0;k<3;k++){int x=sz++,c=a[k]+1;C[x]=c;J[x]=j;U[x]=U[c];D[x]=c;D[U[c]]=x;U[c]=x;S[c]++;L[x]=first+(k+2)%3;R[x]=first+(k+1)%3;}}
 void cover(int c){R[L[c]]=R[c];L[R[c]]=L[c];for(int i=D[c];i!=c;i=D[i])for(int j=R[i];j!=i;j=R[j]){D[U[j]]=D[j];U[D[j]]=U[j];S[C[j]]--;}}
 void uncover(int c){for(int i=U[c];i!=c;i=U[i])for(int j=L[i];j!=i;j=L[j]){S[C[j]]++;D[U[j]]=j;U[D[j]]=j;}R[L[c]]=c;L[R[c]]=c;}
 bool dfs(){if(++nodes>=cap || ((nodes&16383)==0&&chrono::steady_clock::now()>=end)){stopped=true;return false;}md=max(md,(int)path.size());if(R[0]==0){answer=path;return true;}int c=R[0];for(int k=R[c];k!=0;k=R[k])if(S[k]<S[c]){c=k;if(S[c]<=1)break;}if(S[c]==0)return false;cover(c);for(int i=D[c];i!=c;i=D[i]){path.push_back(J[i]);for(int j=R[i];j!=i;j=R[j])cover(C[j]);if(dfs())return true;for(int j=L[i];j!=i;j=L[j])uncover(C[j]);path.pop_back();if(stopped)break;}uncover(c);return false;}
};
int main(int argc,char**argv){int n,m;if(!(cin>>n>>m)||n<=0||n%3||m<0||m>(INT_MAX-n-1)/3)return 2;vector<array<int,3>> C(m);for(auto &a:C){if(!(cin>>a[0]>>a[1]>>a[2]))return 2;for(int r:a)if(r<0||r>=n)return 2;if(a[0]==a[1]||a[0]==a[2]||a[1]==a[2])return 2;}unsigned seed=argc>1?stoul(argv[1]):369;int ms=argc>2?stoi(argv[2]):10000;uint64_t cap=argc>3?stoull(argv[3]):1000000000;if(ms<0||cap==0)return 2;DLX d(n,m,seed,cap,ms);vector<int> order(m);iota(order.begin(),order.end(),0);shuffle(order.begin(),order.end(),d.rng);for(int j:order)d.add(j,C[j]);auto t=chrono::steady_clock::now();bool ok=d.dfs();double seconds=chrono::duration<double>(chrono::steady_clock::now()-t).count();if(ok){vector<int>a(n);for(int j:d.answer)for(int r:C[j])a[r]++;if(!all_of(a.begin(),a.end(),[](int x){return x==1;}))return 2;}cout<<"{\"status\":\""<<(ok?"WITNESS":d.stopped?"UNKNOWN":"EXHAUSTED_UNVERIFIED")<<"\",\"seed\":"<<seed<<",\"nodes\":"<<d.nodes<<",\"maxDepth\":"<<d.md<<",\"seconds\":"<<seconds<<",\"W\":[";for(int i=0;i<(int)d.answer.size();i++){if(i)cout<<',';cout<<d.answer[i];}cout<<"]}\n";}
