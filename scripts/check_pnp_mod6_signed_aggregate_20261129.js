// Section59 exact composite-modulus character and mass contraction.
function modularAggregateCampaign(kernelOnly){
"use strict";
const ck=(v,m)=>{if(!v)throw Error(m||"check")},seq=n=>Array.from({length:n},(_,i)=>i),bit=i=>1n<<BigInt(i);
const mod=x=>((x%6)+6)%6;
const phase=[[1n,0n],[0n,1n],[-1n,1n],[-1n,0n],[0n,-1n],[1n,-1n]];
function mul([a,b],[c,d]){return [a*c-b*d,a*d+b*c+b*d]}
function add([a,b],[c,d]){return [a+c,b+d]}
class Refusal extends Error{}
class Work{constructor(cap){this.cap=cap;this.left=cap}pay(v){if(!Number.isSafeInteger(v)||v<0||v>this.left)throw new Refusal();this.left-=v}}
function orig(n,G,x){let z=0;for(let {op,lits} of G){let B=lits.map(l=>Number(Boolean(x&bit(Math.abs(l)-1))===(l>0)));z+=op==="and"?Number(B.every(Boolean)):op==="or"?Number(B.some(Boolean)):Number(B.reduce((s,v)=>s+v,0)%6===0)}return z%6}
function solve(n,G,order,cap,cut=n,maxStates=Infinity){
 let B=new Work(cap),S={width:0,peak:1,transitions:0,phaseOps:0},stage="source";
 try{
 ck(Number.isSafeInteger(n)&&n>=1&&order.length===n&&new Set(order).size===n&&order.every(i=>Number.isInteger(i)&&i>=0&&i<n),"order");
 B.pay(1+n+G.reduce((s,g)=>s+1+g.lits.length,0));ck(G.every(g=>["and","or","mod6"].includes(g.op)&&g.lits.every(l=>Number.isSafeInteger(l)&&l&&Math.abs(l)<=n)),"source");
 let pos=new Map(order.map((v,i)=>[v,i])),info=G.map(({op,lits},j)=>{let a=new Map();for(let l of lits){let i=pos.get(Math.abs(l)-1);if(!a.has(i))a.set(i,[0,0]);a.get(i)[Number(l>0)]++}let p=[...a.keys()].sort((x,y)=>x-y);return {j,op,a,first:p[0],last:p.at(-1)}});
 let base=info.filter(g=>g.first===undefined&&g.op!=="or").length%6;
 let identity=g=>g.op==="and"?1:0;
 let update=(g,v,t,b)=>{let [neg,plus]=g.a.get(t)||[0,0],hits=b?plus:neg;return g.op==="mod6"?mod(v+hits):g.op==="and"?Number(v&&hits===neg+plus):Number(v||hits>0)};
 let finish=(g,v)=>g.op==="mod6"?Number(v===0):v;
 let H=()=>seq(6).map(()=>0n),W=()=>seq(6).map(()=>null),Z=()=>seq(6).map(()=>[0n,0n]);
 let h=H(),w=W();h[base]=1n;w[base]=0n;let M=new Map([["",{h,w,z:seq(6).map(j=>phase[mod(j*base)].slice())}]]),prev=[];
 stage="frontier";
 ck(Number.isInteger(cut)&&cut>=0&&cut<=n&&maxStates>=1,"cut");let t=0;
 for(;t<cut;t++){
   if(2*M.size>maxStates)break;
   B.pay(1+info.length);let next=info.filter(g=>g.first<=t&&t<g.last),touched=info.filter(g=>g.first<=t&&t<=g.last);
   S.width=Math.max(S.width,next.length);let idx=new Map(prev.map((g,i)=>[g.j,i])),N=new Map();
   for(let [key,q] of M)for(let b=0;b<=1;b++){
     B.pay(1+touched.length+6*12);let out=[],delta=0;
     for(let g of touched){let v=idx.has(g.j)?Number(key[idx.get(g.j)]):identity(g);v=update(g,v,t,b);if(g.last===t)delta+=finish(g,v);else out.push(v)}
     let k=out.join("");if(!N.has(k))N.set(k,{h:H(),w:W(),z:Z()});let a=N.get(k);
     for(let r=0;r<6;r++){let j=mod(r+delta);a.h[j]+=q.h[r];if(q.w[r]!==null&&a.w[j]===null)a.w[j]=q.w[r]|(b?bit(order[t]):0n);a.z[r]=add(a.z[r],mul(q.z[r],phase[mod(r*delta)]));S.phaseOps++}
     S.transitions++;
   }
   prev=next;M=N;S.peak=Math.max(S.peak,M.size);
 }
 if(t<n)return {status:"PREFIX",cut:t,states:[...M.entries()].map(([key,q])=>({key,h:q.h,w:q.w,z:q.z})),live:prev.map(g=>g.j),work:cap-B.left,...S};
 ck(M.size===1&&M.has(""),"terminal frontier");let R=M.get("");
 stage="replay";let inv=H();for(let r=0;r<6;r++){let z=[0n,0n];for(let j=0;j<6;j++){B.pay(1);z=add(z,mul(R.z[j],phase[mod(-j*r)]))}ck(z[1]===0n&&z[0]%6n===0n,"integral inverse");inv[r]=z[0]/6n;ck(inv[r]===R.h[r]&&inv[r]>=0n,"signed inverse");if(R.w[r]!==null){B.pay(1+G.reduce((s,g)=>s+g.lits.length+1,0));ck(orig(n,G,R.w[r])===r&&R.h[r]>0n,"original witness")}else ck(R.h[r]===0n,"missing witness")}
 ck(inv.reduce((s,v)=>s+v,0n)===bit(n),"total mass");
 return {status:"EXACT",hist:R.h.map(String),witness:R.w.map(x=>x===null?null:String(x)),characters:R.z.map(p=>p.map(String)),work:cap-B.left,...S};
 }catch(e){if(e instanceof Refusal)return {status:"UNKNOWN",stage,work:cap-B.left,...S};throw e}
}
if(kernelOnly)return {solve,orig};
let seed=5902;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n}
let S={small:0,points:0,channels:0,renamed:0,large:[],dense:[],refusals:0};
for(let k=0;k<120;k++){let n=2+rnd(8),G=seq(rnd(2*n+1)).map(()=>({op:["and","or","mod6"][rnd(3)],lits:seq(rnd(9)).map(()=>{let v=1+rnd(n);return rnd(2)?v:-v})})),order=seq(n);
for(let i=n-1;i>0;i--){let j=rnd(i+1);[order[i],order[j]]=[order[j],order[i]]}
let q=solve(n,G,order,10000000),H=seq(6).map(()=>0n);ck(q.status==="EXACT","small");for(let x=0n;x<bit(n);x++){H[orig(n,G,x)]++;S.points++}ck(H.map(String).join()===q.hist.join(),"enumerated count");S.small++;S.channels+=6;
let perm=seq(n);for(let i=n-1;i>0;i--){let j=rnd(i+1);[perm[i],perm[j]]=[perm[j],perm[i]]}
let P=G.map(g=>({...g,lits:g.lits.map(l=>Math.sign(l)*(1+perm[Math.abs(l)-1]))})),v=solve(n,P,order.map(i=>perm[i]),10000000);ck(v.status==="EXACT"&&v.hist.join()===q.hist.join(),"rename");S.renamed++;
}
for(let n of [32,64,128,256]){
let G=seq(n-1).map(i=>({op:["and","or","mod6"][i%3],lits:[i+1,-(i+2),i+1]})),q=solve(n,G,seq(n),10000000);ck(q.status==="EXACT"&&q.width===1,"chain");S.large.push({n,gates:G.length,...q});
let M=[{op:"mod6",lits:seq(n).map(i=>i+1)}],v=solve(n,M,seq(n),10000000),hist=seq(6).map(()=>0n),c=1n;
for(let j=0;j<=n;j++){hist[j%6===0?1:0]+=c;if(j<n)c=c*BigInt(n-j)/BigInt(j+1)}ck(v.hist.join()===hist.map(String).join(),"wide modulo binomial");S.large.push({n,gates:1,wide:true,...v})
}
for(let n of [12,16,20,24]){let G=seq(2*n).map(()=>{let V=new Set();while(V.size<Math.floor(n/2))V.add(1+rnd(n));return {op:"mod6",lits:[...V].map(v=>rnd(2)?v:-v)}}),q=solve(n,G,seq(n),1000000);S.dense.push({n,gates:G.length,...q});if(q.status==="UNKNOWN")S.refusals++}
ck(solve(2,[{op:"and",lits:[1,2]}],[0,1],0).status==="UNKNOWN");S.refusals++;
return {status:"PASS",stats:S,scope:"depth-two MOD6 of AND/OR/MOD6 literal gates, explicit order; exact cyclic group-ring character contraction with positive counts and original witnesses; modeled work"};
}
if(require.main===module)console.log(JSON.stringify(modularAggregateCampaign(),null,2));
module.exports=modularAggregateCampaign(true);
