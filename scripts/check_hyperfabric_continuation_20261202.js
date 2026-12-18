// Classical subset determinisation, local ranking and reachability.
// DASHI continuation diagnostic: no hidden state tables in structured admission.
function campaign(){
"use strict";
const assert=(x,m)=>{if(!x)throw Error(m)};
function bits(n){return Math.max(1,Math.ceil(Math.log2(n)));}
function edge(g,x,i){const y=g.next(x,i);if(y===-1)return y;assert(Number.isInteger(y)&&y>=0&&y<g.N,"invalid edge");return y;}
function oracle(g){ // reference ONLY: dense distance array, never used by geometric admission/decision
 const d=Array.from({length:g.N},(_,x)=>g.goal(x)?0:-1);
 for(let r=1;r<g.N;r++){let change=false;for(let x=0;x<g.N;x++)if(d[x]<0){for(let i=0;i<g.B;i++){let y=edge(g,x,i);if(y>=0&&d[y]===r-1){d[x]=r;change=true;break;}}}if(!change)break;}return d;
}
function forwardReference(g,start){
 const seen=new Set([start]),queue=[start];
 for(let i=0;i<queue.length;i++){const x=queue[i];if(g.goal(x))return true;
  for(let j=0;j<g.B;j++){const y=edge(g,x,j);if(y>=0&&!seen.has(y)){seen.add(y);queue.push(y);}}
 }return false;
}
function verifyRank(g,c,cap=1e8){
 let work=0;function tick(){if(++work>cap)throw "CAP";}
 // c is a fixed evaluator, not a cached table in the structured arms.
 // Fixed register ledger: x,y,rank x,rank y,goal/mark flags, slot.
 // Diagnostic work counter excluded from simulated workspace.
 const registerBits=4*bits(g.N+1)+bits(g.B+1)+8;
 try{for(let x=0;x<g.N;x++){
  tick();const m=c.mark(x),r=c.rank(x),goal=g.goal(x);
  if(typeof m!=="boolean"||!Number.isInteger(r)||r<0||r>=g.N)return {ok:false,reason:"rank-domain",work,registerBits};
  if(goal&&!m)return {ok:false,reason:"target-negative",work,registerBits};
  let descent=goal;
  for(let i=0;i<g.B;i++){tick();const y=edge(g,x,i);if(y<0)continue;
   const my=c.mark(y);
   if(!m&&my)return {ok:false,reason:"negative-not-closed",work,registerBits};
   if(m&&my&&c.rank(y)<r)descent=true;
  }
  if(m&&!descent)return {ok:false,reason:"no-positive-descent",work,registerBits};
 }return {ok:true,work,registerBits};
 }catch(e){if(e==="CAP")return {ok:null,reason:"cap",work,registerBits};throw e;}
}
function decideRank(g,c,x,cap){const a=verifyRank(g,c,cap);return {decision:a.ok===true?c.mark(x):null,...a};}
function verifyQuotient(g,c,cap=1e8){
 let work=0;function tick(){if(++work>cap)throw "CAP";}
 function coarse(k,j){for(let s=0;s<c.B;s++){tick();if(c.next(k,s)===j)return true;}return false;}
 try{for(let x=0;x<g.N;x++){
  tick();const k=c.key(x);
  if(!Number.isInteger(k)||k<0||k>=c.N||g.goal(x)!==c.goal(k))return {ok:false,reason:"target",work};
  for(let i=0;i<g.B;i++){tick();const y=edge(g,x,i);if(y>=0&&!coarse(k,c.key(y)))return {ok:false,reason:"missing-forward",work};}
  for(let j=0;j<c.B;j++){tick();const z=c.next(k,j);if(z===-1)continue;if(!Number.isInteger(z)||z<0||z>=c.N)return {ok:false,reason:"bad-coarse-edge",work};let found=false;
   for(let i=0;i<g.B;i++){tick();const y=edge(g,x,i);if(y>=0&&c.key(y)===z){found=true;break;}}
   if(!found)return {ok:false,reason:"missing-backward",work};
  }
 }return {ok:true,work};}catch(e){if(e==="CAP")return {ok:null,reason:"cap",work};throw e;}
}
// Streaming coarse Savitch: no memo table, bounded depth on the admitted
// quotient. Fine graph/key evaluator only used for initial key and admission.
function coarseDecide(c,start,cap=1e8){
 let work=0,maxDepth=0;const k=Math.ceil(Math.log2(c.N));function tick(){if(++work>cap)throw "CAP";}
 function reach(a,b,d,depth){tick();maxDepth=Math.max(maxDepth,depth);if(!d){if(a===b)return true;for(let i=0;i<c.B;i++){tick();if(c.next(a,i)===b)return true;}return false;}
  for(let m=0;m<c.N;m++){tick();if(reach(a,m,d-1,depth+1)&&reach(m,b,d-1,depth+1))return true;}return false;
 }
 try{for(let t=0;t<c.N;t++){tick();if(c.goal(t)&&reach(start,t,k,1))return {decision:true,work,maxDepth};}return {decision:false,work,maxDepth};}catch(e){if(e==="CAP")return {decision:null,work,maxDepth};throw e;}
}
let graphChecks=0,subsetChecks=0,negativeControls=0,rankChecks=0,quotientChecks=0,capRefusals=0;
for(let N=1;N<=3;N++)for(let mask=0;mask<2**(N*N);mask++)for(let target=0;target<2**N;target++){
 const g={N,B:N,next:(x,i)=>mask&(1<<(x*N+i))?i:-1,goal:x=>!!(target&(1<<x))};
 const d=oracle(g),c={mark:x=>d[x]>=0,rank:x=>Math.max(0,d[x])}; // dense oracle candidate, expressly not a space result
 assert(verifyRank(g,c).ok===true,"rank theorem diagnostic");rankChecks++;
 for(let x=0;x<N;x++){assert(c.mark(x)===forwardReference(g,x),"independent forward reachability");graphChecks++;}
}
// Exhaustive 2-state binary NFA, all start subsets, all final subsets,
// every word through length four. Independent explicit path frontier.
for(let trans=0;trans<256;trans++)for(let start=0;start<4;start++)for(let final=0;final<4;final++)
 for(let len=0;len<=4;len++)for(let w=0;w<2**len;w++){
  let s=start,paths=[0,1].filter(q=>start&(1<<q));
  for(let i=0;i<len;i++){let a=(w>>i)&1,ns=0,ps=[];for(let q=0;q<2;q++)if(s&(1<<q))ns|=(trans>>(4*a+2*q))&3;
   for(const q of paths)for(let z=0;z<2;z++)if(trans&(1<<(4*a+2*q+z)))ps.push(z);s=ns;paths=ps;}
  assert(!!(s&final)===paths.some(q=>final&(1<<q)),"subset");subsetChecks++;
 }
function tape(L,variant){
 const W=2**L,N=3*L*W;
 const id=(q,h,t)=>(q*L+h)*W+t;
 const state=x=>({q:Math.floor(x/(L*W)),h:Math.floor(x/W)%L,t:x%W});
 const g={N,B:2,goal:x=>state(x).q===1,next:(x,i)=>{
  const {q,h,t}=state(x),b=(t>>h)&1;
  if(q!==0)return i===0?x:-1;
  if(variant==="quotient")return i===0?id(1,h,t):id(0,h,t^(1<<h));
  // Literal local nondeterministic rules. 0: write 1 and stay, or move
  // right (reject boundary). 1: accept, or branch to a closed dead control.
  if(b===0)return i===0?id(0,h,t|(1<<h)):(h+1<L?id(0,h+1,t):-1);
  return i===0?id(1,h,t):id(2,h,t);
 }};
 const c={mark:x=>state(x).q!==2,rank:x=>{const {q,h,t}=state(x);return q===0?(variant==="quotient"?1:2-((t>>h)&1)):0;}};
 const q={N:3,B:2,key:x=>state(x).q,goal:k=>k===1,next:(k,i)=>k===0?(i===0?1:0):(i===0?k:-1)};
 return {g,c,q,id,state,L};
}
const structured=[];
for(const L of [1,2,4,6,8,10])for(const variant of ["quotient","rank-only"]){
 const {g,c,q,id}=tape(L,variant),r=verifyRank(g,c),v=verifyQuotient(g,q);
 assert(r.ok===true,"literal tape rank");rankChecks++;
 assert(v.ok===(variant==="quotient"),"strong quotient boundary");quotientChecks++;
 const starts=[id(0,0,0),id(0,L-1,2**L-1),id(1,0,0),id(2,0,0)];
 for(const x of starts){
  assert(c.mark(x)=== (x<2*L*2**L),"analytic control");graphChecks++;
  if(v.ok){let z=coarseDecide(q,q.key(x));assert(z.decision===c.mark(x),"coarse solve");quotientChecks++;}
 }
 // independent dense baseline only for small L, separate from the structured
 // streaming certificate. Larger cases check all local obligations instead.
 if(L<=4){const d=oracle(g);for(let x=0;x<g.N;x++){assert(c.mark(x)===(d[x]>=0),"tape oracle");graphChecks++;}}
 structured.push({L,variant,N:g.N,rankVerificationWork:r.work,registerBits:r.registerBits,quotient:v.ok,quotientWork:v.work});
}
const dead={N:2,B:1,goal:x=>x===1,next:(x,i)=>x};
assert(verifyRank(dead,{mark:()=>true,rank:()=>0}).reason==="no-positive-descent","false accepting loop");negativeControls++;
assert(verifyRank(dead,{mark:()=>false,rank:()=>0}).reason==="target-negative","false negative goal");negativeControls++;
const link={N:2,B:1,goal:x=>x===1,next:()=>1};
assert(verifyRank(link,{mark:x=>x===1,rank:()=>0}).reason==="negative-not-closed","false rejection");negativeControls++;
assert(verifyRank(link,{mark:()=>true,rank:()=>2}).reason==="rank-domain","rank overflow");negativeControls++;
const f=tape(4,"rank-only");
assert(decideRank(f.g,f.c,0,1).decision===null,"budget refusal");capRefusals++;
assert(verifyQuotient(f.g,f.q,1).ok===null,"quotient cap");capRefusals++;
assert(coarseDecide(f.q,0,1).decision===null,"coarse cap");capRefusals++;
// Same current acceptance bit cannot stand for bounded future language.
const a={N:3,B:1,goal:x=>x===2,next:x=>x===0?2:x};
const d=oracle(a);assert(a.goal(0)===a.goal(1)&&d[0]!==d[1],"current observation collision");negativeControls++;
// Same eventual verdict is weaker than stepwise quotient or bounded horizon.
const b={N:4,B:1,goal:x=>x===3,next:x=>x===3?3:x+1};
const bd=oracle(b);assert(bd[0]===3&&bd[2]===1,"different horizons both accept");negativeControls++;
// Actual finite candidate acquisition: only a fixed-size descriptor and
// reusable verifier registers. No oracle or per-state truth table.
function discover(model,cap=1e8){
 const {g,state,L}=model;let work=0,trials=0;
 for(let mask=0;mask<8;mask++)for(let a=0;a<=3;a++)
  for(let b=-1;b<=1;b++)for(let h=0;h<=2;h++){
   if(work>=cap)return {status:"UNKNOWN",reason:"budget",work,trials};
   trials++;
   const c={mark:x=>!!(mask&(1<<state(x).q)),
    rank:x=>{const z=state(x);return z.q===0&&!!(mask&1)?a+b*((z.t>>z.h)&1)+h*(L-1-z.h):0;}};
   const v=verifyRank(g,c,cap-work);work+=v.work;
   if(v.ok===null)return {status:"UNKNOWN",reason:"budget",work,trials};
   if(v.ok)return {status:"CERTIFIED",work,trials,descriptor:{mask,a,b,h},candidate:c,
    registerBits:v.registerBits+9}; // mask 3, a/b/h two bits each
  }
 return {status:"UNKNOWN",reason:"family-exhausted",work,trials};
}
function sweep(L,blocked){
 const base=tape(L,"rank-only"),{id,state,g}=base;
 g.next=(x,i)=>{const {q,h,t}=state(x),b=(t>>h)&1;
  if(q!==0)return i===0?x:-1;
  if(blocked)return i===0?(b?id(1,h,t):x):-1;
  if(b===0)return i===0?id(0,h,t|(1<<h)):id(2,h,t);
  return i===0?(h+1<L?id(0,h+1,t):id(1,h,t)):id(2,h,t);
 };
 return base;
}
let acquisitionChecks=0;const acquisitions=[];
for(const L of [2,4,8,10])for(const [name,model] of [["quotient",tape(L,"quotient")],["rank-only",tape(L,"rank-only")],["head-sweep",sweep(L,false)]]){
 const r=discover(model);assert(r.status==="CERTIFIED","discovery "+name);
 const {candidate,...receipt}=r;
 assert(verifyRank(model.g,candidate).ok===true,"discovery independent recheck");
 for(const x of [model.id(0,0,0),model.id(0,L-1,2**L-1),model.id(1,0,0),model.id(2,0,0)]){
  assert(candidate.mark(x)===forwardReference(model.g,x),"discovery reference");acquisitionChecks++;
 }
 acquisitions.push({L,name,N:model.g.N,...receipt});
}
const miss=discover(sweep(4,true));
assert(miss.status==="UNKNOWN"&&miss.reason==="family-exhausted","family refusal");negativeControls++;
const low=discover(sweep(4,false),1);assert(low.status==="UNKNOWN"&&low.reason==="budget","acquisition cap");capRefusals++;
return {graphChecks,rankChecks,subsetChecks,quotientChecks,negativeControls,capRefusals,structured,acquisitionChecks,acquisitions,familyRefusal:miss,budgetRefusal:low};
}
console.log(JSON.stringify(campaign(),null,2));
