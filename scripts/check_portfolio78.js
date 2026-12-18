// Johl Brown / DASHI, ChatGPT-assisted. Exact finite portfolio78 controls.
'use strict';
const ck=(x,s)=>{if(!x)throw Error(s)};
let state=36978,rnd=n=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return (state>>>8)%n};
const report={};
const perms=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]], C=[];
for(let b=0;b<3;b++)for(let p of perms)C.push(p.map((j,i)=>9*b+3*i+j));
for(let i=0;i<3;i++)for(let j=0;j<3;j++)for(let k=0;k<3;k++)C.push([3*i+j,9+3*j+k,18+3*k+i]);
let G=Array.from({length:27},()=>Array(27).fill(0));
for(let c of C)for(let i of c)for(let j of c)G[i][j]++;
let K=G.map((r,i)=>r.map((x,j)=>18*Number(i===j)-3*x+1));
for(let i=0;i<27;i++)for(let j=0;j<27;j++)ck(K[i].reduce((s,v,k)=>s+v*K[k][j],0)===18*K[i][j],"projector");
for(let c of C)for(let j=0;j<27;j++)ck(c.reduce((s,i)=>s+K[i][j],0)===0,"kernel");
let pairs=0, triples=0, dependent=0, types={};
for(let i=0;i<27;i++){ck(K[i][i]===4,"single");for(let j=i+1;j<27;j++){let a=K[i][j];ck(16-a*a>0,"pair");pairs++;for(let k=j+1;k<27;k++){let b=K[i][k],c=K[j][k],d=64+2*a*b*c-4*(a*a+b*b+c*c);ck(d>=0,"PSD");triples++;dependent+=Number(d===0);types[d]=(types[d]??0)+1;}}}
report.cubic={projectorEntries:729,kernelEntries:1215,singles:27,pairs,triples,dependent,types};
// Exact conditional regret for a declared independent gain box cut by one sum equality.
for(let t=0;t<500;t++){let n=3+rnd(5),lo=Array.from({length:n},()=>rnd(5)-2),hi=lo.map(v=>v+rnd(4)),w=lo.map(()=>rnd(3)-1),S=lo.reduce((a,b)=>a+b,0)+rnd(1+hi.reduce((s,v,i)=>s+v-lo[i],0)),x=lo.slice(),left=S-lo.reduce((a,b)=>a+b,0);
for(let i of x.map((_,i)=>i).sort((i,j)=>w[j]-w[i])){let a=Math.min(left,hi[i]-x[i]);x[i]+=a;left-=a;}ck(left===0,"feasible");let score=x.reduce((s,v,i)=>s+v*w[i],0),best=-Infinity;
function go(i,sum,val){if(i===n){if(sum===S)best=Math.max(best,val);return}for(let v=lo[i];v<=hi[i];v++)go(i+1,sum+v,val+w[i]*v)}go(0,0,0);ck(score===best,"sum-constrained regret");}report.regret=500;
// Partial finite deterministic actions: explicit undefined sink. Compare refinement with pair-graph distinguishability.
for(let t=0;t<400;t++){let n=2+rnd(9),obs=Array.from({length:n},()=>rnd(3)).concat(3),A=Array.from({length:1+rnd(4)},()=>Array.from({length:n},()=>rnd(n+1)).concat(n)),p=obs.slice(),steps=0;
function eq(a,b){for(let i=0;i<=n;i++)for(let j=0;j<=n;j++)if((a[i]===a[j])!==(b[i]===b[j]))return false;return true;}
for(;;){let map=new Map(),q=p.map((v,i)=>{let k=[v,...A.map(a=>p[a[i]])].join(",");if(!map.has(k))map.set(k,map.size);return map.get(k)});if(eq(p,q)){p=q;break}p=q;steps++;ck(steps<=n+1-new Set(obs).size,"round bound");}
for(let i=0;i<=n;i++)for(let j=0;j<=n;j++){let Q=[[i,j]],seen=new Set(),bad=false;for(let k=0;k<Q.length;k++){let [u,v]=Q[k],key=u+":"+v;if(seen.has(key))continue;seen.add(key);if(obs[u]!==obs[v]){bad=true;break}for(let a of A)Q.push([a[u],a[v]])}ck(bad===(p[i]!==p[j]),"future observer");}}
report.guarded=400;
// Exact symmetric 2x2 rank-one inertia controls; integer determinant signs.
function inertia(a,b,c){let d=a*c-b*b;if(d<0)return 1;if(d>0)return a+c>0?0:2;return -1}
let admitted=0,negative=0,positive=0,singular=0;
for(let t=0;t<1200;t++){let a=rnd(11)-5,b=rnd(11)-5,c=rnd(11)-5,u=rnd(9)-4,v=rnd(9)-4,h=rnd(9)-4,d=a*c-b*b;if(!d||!h)continue;
let num=d+h*(c*u*u-2*b*u*v+a*v*v),z=inertia(a+h*u*u,b+h*u*v,c+h*v*v);ck((a+h*u*u)*(c+h*v*v)-(b+h*u*v)**2===num,"det");
if(!num){ck(z===-1,"singular");singular++;continue}
let old=inertia(a,b,c);if(num*d>0){ck(z===old,"same inertia");positive++}else{ck(z===old-Math.sign(h),"one sign flip");negative++}admitted++;}
report.inertia={admitted,positive,negative,singular};
// TG170 singlet purity upper: exp(119/100)>200/61 by positive Taylor lower bound.
let N=0n,D=1n,p=1n,q=1n;for(let j=0;j<=8;j++){if(j){p*=119n;q*=100n*BigInt(j)}N=N*q+p*D;D*=q;}ck(N*61n>D*200n,"exp bound");ck(553n*553n>305000n,"sqrt bound");ck(4096n*1000n>999n*4097n,"threshold");report.ym=3;
console.log(JSON.stringify(report));
