// Counterexample-guided robust predecessor peeling; original tape/edge owners.
// All logical acquisitions charged, not physical heap or bit-machine proof.
"use strict";
const bits=n=>Math.max(1,Math.ceil(Math.log2(n)));
function pc(x){let n=0;while(x){x&=x-1n;n++;}return n;}
function run(g,K0,base,f,{F,maxK,descriptorCap,cap=1e8,mode="local",score=false}){
 let K=K0,P=0n,work=0,rounds=0,splits=0,probes=0,carried=0,peakBits=0,featureChecks=0,keyOps=0,edgeChecks=0,scans=0;
 const rules=[],selected=[],tick=()=>{if(work>=cap)throw "CAP";work++;};
 const feature=(i,x)=>{tick();featureChecks++;const v=f(i,x);if(v!==0&&v!==1)throw Error("feature");return v;};
 const cost=mode==="local"?2*bits(maxK+1)+bits(F+1):bits(F+1);
 const desc=()=>cost*(rules.length+selected.length);
 function space(){peakBits=Math.max(peakBits,4*K+desc()+8*bits(g.N+1)+8*bits(K+1)+4*bits(F+1)+bits(g.B+1)+64);}
 function key(x){tick();keyOps++;let k=base(x);if(mode==="local"){for(const r of rules){tick();keyOps++;if(k===r.parent&&feature(r.feature,x))k=r.child;}}
 else for(const i of selected)k=2*k+feature(i,x);
 if(!Number.isInteger(k)||k<0||k>=K)throw Error("key");return k;}
 const bit=k=>1n<<BigInt(k),marked=k=>(P&bit(k))!==0n;
 function ready(x){tick();if(g.goal(x))return true;for(let j=0;j<g.B;j++){tick();edgeChecks++;const y=g.next(x,j);if(y!==-1&&(!Number.isInteger(y)||y<0||y>=g.N))throw Error("edge");if(y>=0&&marked(key(y)))return true;}return false;}
 function scan(fn){for(let x=0;x<g.N;x++){tick();scans++;fn(x);}}
 function result(status,reason){space();return {status,reason,K,positive:P,rules:[...rules],selected:[...selected],work,rounds,splits,probes,carried,peakBits,descriptorBits:desc(),featureChecks,keyOps,edgeChecks,scans};}
 try{
 if(!Number.isFinite(maxK)||!Number.isFinite(descriptorCap)||K>maxK)throw Error("explicit budgets");
 for(;;){
 space();rounds++;let seen=0n,blocked=0n;
 scan(x=>{const k=key(x);if(marked(k))return;seen|=bit(k);if(!ready(x))blocked|=bit(k);});
 const next=P|(seen&~blocked);if(next!==P){P=next;continue;}
 let a=-1,b=-1,k=-1;
 scan(x=>{if(a>=0)return;const j=key(x);if(!marked(j)&&ready(x)){a=x;k=j;}});
 if(a<0)return result("CERTIFIED","closed-complement");
 scan(x=>{if(b<0&&key(x)===k&&!ready(x))b=x;});if(b<0)throw Error("missing blocker");
 let best=-1,bestValue=-1;
 for(let i=0;i<F;i++){tick();probes++;if(feature(i,a)===feature(i,b))continue;if(!score){best=i;break;}
 let r0=0,r1=0,b0=0,b1=0;
 scan(x=>{if(key(x)!==k)return;const v=feature(i,x),r=ready(x);if(v){if(r)r1++;else b1++;}else{if(r)r0++;else b0++;}});
 const value=(b0===0?r0:0)+(b1===0?r1:0);if(value>bestValue){best=i;bestValue=value;}
 }
 if(best<0)return result("UNKNOWN","feature-collision");
 const nextK=mode==="local"?K+1:2*K;
 if(nextK>maxK||desc()+cost>descriptorCap)return result("UNKNOWN","space-budget");
 carried+=pc(P);
 if(mode==="local"){rules.push({parent:k,child:K,feature:best});K++;}
 else{let lifted=0n;for(let j=0;j<K;j++){tick();if(marked(j))lifted|=3n<<BigInt(2*j);}P=lifted;selected.push(best);K*=2;}
 splits++;
 }
 }catch(e){if(e==="CAP")return result("UNKNOWN","budget");throw e;}
}
function finalKey(x,r,base,f){let k=base(x);for(const a of r.rules)if(k===a.parent&&f(a.feature,x))k=a.child;for(const i of r.selected)k=2*k+f(i,x);return k;}
function tapeFeatures(m){const F=m.L+m.L*(m.L-1)/2+4;
 const parity=t=>pc(BigInt(t))%2;
 const f=(i,x)=>{const {h,t}=m.decode(x);if(i<m.L)return (t>>i)&1;i-=m.L;
 for(let a=0;a<m.L;a++)for(let b=a+1;b<m.L;b++){if(i===0)return ((t>>a)^(t>>b))&1;i--;}
 return [(t>>h)&1,Number((t>>>h)!==0),parity(t>>>h),parity(t)][i];};
 return {F,f};}
function verify(P){
 let graphChecks=0,graphCases=0,negative=0,tapeChecks=0;const cases=[];
 for(let N=1;N<=3;N++)for(let e=0;e<2**(N*N);e++)for(let t=0;t<2**N;t++){
 const g={N,B:N,goal:x=>!!(t&(1<<x)),next:(x,j)=>e&(1<<(x*N+j))?j:-1},F=bits(N),f=(i,x)=>(x>>i)&1;
 const r=run(g,1,()=>0,f,{F,maxK:N,descriptorCap:100,cap:100000});
 if(r.status!=="CERTIFIED")throw Error("separating family");
 for(let x=0;x<N;x++){if(Boolean(r.positive&(1n<<BigInt(finalKey(x,r,()=>0,f))))!==P.ref(g,x))throw Error("graph exact");graphChecks++;}graphCases++;}
 for(const L of [4,6,8])for(const kind of ["left-bit","left-pair","suffix-or","suffix-parity"]){
 const m=P.tape(L,kind),{F,f}=tapeFeatures(m),base=x=>{const {q,h}=m.decode(x);return q*L+h;},modes=[];
 for(const [mode,score] of [["local",false],["local",true],["global",false]]){
 const r=run(m.g,m.Q*L,base,f,{F,maxK:32*L,descriptorCap:128*L,cap:5000000,mode,score});
 if(r.status==="CERTIFIED"){const samples=L<=4?Array.from({length:m.g.N},(_,x)=>x):[m.id(0,L-1,0),m.id(0,L-1,1),m.id(0,L-1,2),m.id(0,L-1,3),m.id(1,L-1,0),m.id(0,0,1),m.id(2,0,0),m.id(3,0,0)];
 for(const x of samples){if(Boolean(r.positive&(1n<<BigInt(finalKey(x,r,base,f))))!==P.ref(m.g,x))throw Error("tape exact");tapeChecks++;}}
 const {positive,rules,selected,...z}=r;modes.push({mode,score,...z});}
 cases.push({L,kind,N:m.g.N,modes});}
 const g={N:2,B:1,goal:x=>x===1,next:x=>x};
 for(const [o,expected] of [[{F:0,maxK:2,descriptorCap:100,cap:1000},"feature-collision"],[{F:1,maxK:1,descriptorCap:100,cap:1000},"space-budget"],[{F:1,maxK:2,descriptorCap:0,cap:1000},"space-budget"],[{F:1,maxK:2,descriptorCap:100,cap:1},"budget"]]){
 const r=run(g,1,()=>0,(i,x)=>x,o);if(r.status!=="UNKNOWN"||r.reason!==expected)throw Error("negative "+expected);negative++;}
 return {graphCases,graphChecks,tapeChecks,negative,cases};}
if(typeof module!=="undefined")module.exports={run,finalKey,verify};
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(verify(require("./check_hyperfabric_observation_peeling_20261202.js").api()),null,2));
