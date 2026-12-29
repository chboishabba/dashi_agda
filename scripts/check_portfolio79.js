'use strict';
// Johl Brown / DASHI, ChatGPT-assisted. Literal first-Tits potential graph,
// shortest guarded distinguishing words, and exact two-resource regret controls.
const ck=(v,s)=>{if(!v)throw Error(s)};
const E=[];for(let b=0;b<3;b++)for(let i=0;i<3;i++)for(let j=0;j<3;j++)E.push([3*b+i,3*((b+1)%3)+j]);
const C=[],perms=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
for(let b=0;b<3;b++)for(let p of perms)C.push(p.map((j,i)=>9*b+3*i+j));
for(let i=0;i<3;i++)for(let j=0;j<3;j++)for(let k=0;k<3;k++)C.push([3*i+j,9+3*j+k,18+3*k+i]);
let V=Array.from({length:9},(_,i)=>Array.from({length:6},(_,j)=>Math.floor(i/3)===Math.floor(j/2)?(i%3===j%2?1:i%3===2?-1:0):0));
let A=E.map(([i,j])=>V[i].map((v,k)=>v-V[j][k]));
for(let c of C)for(let k=0;k<6;k++)ck(c.reduce((s,i)=>s+A[i][k],0)===0,'cubic');
const mod=x=>(x%101+101)%101, inv=Array(101).fill(0);for(let i=1;i<101;i++)for(let j=1;j<101;j++)if(i*j%101===1)inv[i]=j;
function rank(rows){let M=rows.map(r=>r.map(mod)),r=0;for(let j=0;j<6&&r<M.length;j++){let p=r;while(p<M.length&&!M[p][j])p++;if(p===M.length)continue;[M[r],M[p]]=[M[p],M[r]];let v=inv[M[r][j]];for(let i=r+1;i<M.length;i++)if(M[i][j]){let a=M[i][j]*v%101;for(let k=j;k<6;k++)M[i][k]=mod(M[i][k]-a*M[r][k]);}r++;}return r}
ck(rank(A)===6,'six dimensions');
function geometry(S){let p=Array.from({length:9},(_,i)=>i);function find(i){while(p[i]!==i)i=p[i];return i}for(let e of S){let [u,v]=E[e];p[find(u)]=find(v)}let B=new Map();for(let i=0;i<9;i++){let root=find(i),a=B.get(root)||[0,0];a[0]+=i<3?1:i<6?-1:0;a[1]+=i<3?0:i<6?1:-1;B.set(root,a)}let b=[...B.values()],v=b.find(x=>x[0]||x[1]),r=v?(b.some(x=>x[0]*v[1]!==x[1]*v[0])?2:1):0;return {rank:7-b.length+r,components:b.length,balanceRank:r}}
let counts={},cycles=0,total=0;
function scan(S,i){if(S.length){let g=geometry(S),r=rank(S.map(j=>A[j]));ck(g.rank===r,'rank');let k=S.length;counts[k]??={};counts[k][r]=(counts[k][r]||0)+1;total++;if(k===3&&r===2){ck(C.some(c=>c.every(j=>S.includes(j))),'original monomial');cycles++;}}if(S.length===6)return;for(let j=i;j<27;j++)scan([...S,j],j+1)}
scan([],0);ck(cycles===45,'monomial count');
let state=36979,rnd=n=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return (state>>>8)%n};
let fixtures=0,pairs=0;
for(let t=0;t<400;t++){let n=2+rnd(10),m=1+rnd(4),N=n+1,o=Array.from({length:n},()=>rnd(3)).concat(3),F=Array.from({length:m},()=>Array.from({length:n},()=>rnd(N)).concat(n));let d=Array(N*N).fill(-1),step=Array(N*N).fill(null),rev=Array.from({length:N*N},()=>[]),Q=[];
for(let x=0;x<N;x++)for(let y=0;y<N;y++){let i=x*N+y;if(o[x]!==o[y]){d[i]=0;Q.push(i)}for(let a=0;a<m;a++)rev[F[a][x]*N+F[a][y]].push([i,a])}
for(let k=0;k<Q.length;k++)for(let [p,a] of rev[Q[k]])if(d[p]<0){d[p]=d[Q[k]]+1;step[p]=a;Q.push(p)}
// Independent layer expansion, using only the previous observation partition.
let old=o.slice(),depth=Array(N*N).fill(-1);for(let k=0;k<N;k++){for(let x=0;x<N;x++)for(let y=0;y<N;y++)if(old[x]!==old[y]&&depth[x*N+y]<0)depth[x*N+y]=k;let M=new Map();old=old.map((v,x)=>{let key=[v,...F.map(a=>old[a[x]])].join(',');if(!M.has(key))M.set(key,M.size);return M.get(key)})}
for(let x=0;x<N;x++)for(let y=0;y<N;y++){let i=x*N+y;ck(d[i]===depth[i],'shortest depth');pairs++;if(d[i]<0)continue;let a=x,b=y,k=0;while(o[a]===o[b]){let h=step[a*N+b];ck(h!==null,'path');a=F[h][a];b=F[h][b];k++;ck(k<=d[i],'termination')}ck(k===d[i],'witness')}
fixtures++}
// Fixed comparator regret over a sum-constrained BOX with a partition of
// coordinates into disjoint resource groups. Greedy independently by group.
let regret=0;for(let t=0;t<400;t++){let n=4+rnd(4),group=Array.from({length:n},()=>rnd(3)),l=Array.from({length:n},()=>rnd(3)-1),u=l.map(x=>x+rnd(4)),w=l.map(()=>rnd(3)-1),S=[0,0,0];for(let i=0;i<n;i++)S[group[i]]+=l[i]+rnd(u[i]-l[i]+1);let x=l.slice(),left=S.slice();for(let i=0;i<n;i++)left[group[i]]-=l[i];for(let i of x.map((_,i)=>i).sort((i,j)=>w[j]-w[i])){let g=group[i],v=Math.min(left[g],u[i]-l[i]);x[i]+=v;left[g]-=v}ck(left.every(v=>v===0),'feasible');let best=-Infinity;
function go(i,s,v){if(i===n){if(s.every((x,j)=>x===S[j]))best=Math.max(best,v);return}for(let a=l[i];a<=u[i];a++){s[group[i]]+=a;go(i+1,s,v+a*w[i]);s[group[i]]-=a}}go(0,[0,0,0],0);ck(best===x.reduce((s,v,i)=>s+v*w[i],0),'group regret');regret++}
console.log(JSON.stringify({total,counts,cycles,fixtures,pairs,regret}));
