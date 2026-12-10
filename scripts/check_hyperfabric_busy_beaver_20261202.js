// Standard binary blank-tape Busy Beaver convention:
// n working states; one normalized halting instruction writes 1,
// moves R, enters H and counts as one transition. Other 4n choices.
// Classical state relabeling/reflection, exact translated ray recurrence.
// No promotion of finite timeout to divergence.
"use strict";
function decode(v,n){if(v===4*n)return [1,1,n];return [v&1,(v&2)?1:-1,v>>2];}
function snap(q,h,tape){return {q,h,ones:[...tape].sort((a,b)=>a-b)};}
function same(a,b){return a.length===b.length&&a.every((x,i)=>x===b[i]);}
function ray(s,bound,d){return s.ones.filter(x=>d>0?x>=bound:x<=bound).map(x=>x-s.h);}
function period(hist,i,j){
 const a=hist[i],b=hist[j];if(a.q!==b.q)return null;const d=b.h-a.h;
 if(!d)return same(a.ones,b.ones)?{kind:"cycle",i,j,d}:null;
 let cut=a.h;for(let k=i;k<=j;k++)cut=d>0?Math.min(cut,hist[k].h):Math.max(cut,hist[k].h);
 return same(ray(a,cut,d),ray(b,cut+d,d))?{kind:"ray",i,j,d,cut}:null;
}
function classify(table,n,cap){
 if(table.every(v=>v<4*n))return {kind:"total-table"};
 let q=0,h=0,l=[],r=[],scan=0,hist=[],ones=new Set();
 for(let t=0;t<=cap;t++){
  const a=snap(q,h,ones);hist.push(a);
  if(q===n)return {kind:"halt",steps:t,ones:a.ones.length};
  for(let i=0;i<t;i++){const c=period(hist,i,t);if(c)return c;}
  if(t===cap)break;
  const [b,d,j]=decode(table[2*q+scan],n);if(b)ones.add(h);else ones.delete(h);
  if(d===1){l.push(b);scan=r.pop()??0;}else{r.push(b);scan=l.pop()??0;}
  h+=d;q=j;
 }
 return {kind:"unresolved",through:cap};
}
// Independent sparse absolute-position checker. No zipper, classifier
// search, or repeated-state key is trusted. Replays receipt endpoints.
function replay(table,n,c){
 if(c.kind==="total-table")return table.length===2*n&&table.every(v=>Number.isInteger(v)&&v>=0&&v<4*n);
 const last=c.kind==="halt"?c.steps:c.kind==="unresolved"?c.through:c.j;
 if(!Number.isSafeInteger(last)||last<0)return false;
 let q=0,h=0,tape=new Set(),start=null,cut=0;
 for(let t=0;t<=last;t++){
  if(c.kind==="ray"||c.kind==="cycle"){
   if(t===c.i){start={q,h,tape:new Set(tape)};cut=h;}
   if(start)cut=c.d>0?Math.min(cut,h):Math.max(cut,h);
  }
  if(q===n)return c.kind==="halt"&&t===last&&tape.size===c.ones;
  if(t===last)break;
  const a=tape.has(h)?1:0,v=table[2*q+a],w=v===4*n?1:v%2,dir=v===4*n?1:Math.floor(v/2)%2?1:-1,next=v===4*n?n:Math.floor(v/4);
  if(w)tape.add(h);else tape.delete(h);h+=dir;q=next;
 }
 if(c.kind==="unresolved")return true;
 if(c.kind==="halt"||!start||c.i>=last||q!==start.q||h-start.h!==c.d)return false;
 if(c.kind==="cycle")return c.d===0&&tape.size===start.tape.size&&[...tape].every(x=>start.tape.has(x));
 if(c.kind!=="ray"||!c.d||cut!==c.cut)return false;
 const inRay=(x,b)=>c.d>0?x>=b:x<=b;
 for(const x of start.tape)if(inRay(x,cut)&&!tape.has(x+c.d))return false;
 for(const x of tape)if(inRay(x,cut+c.d)&&!start.tape.has(x-c.d))return false;
 return true;
}
function reflect(table,n){return table.map(v=>v===4*n?v:v^2);}
function verify(){
 const rows=[];let reflectionChecks=0,mutations=0;
 for(const n of [1,2]){
  const radix=4*n+1,total=radix**(2*n),kinds={halt:0,cycle:0,ray:0,"total-table":0,unresolved:0},raw={halt:0,cycle:0,ray:0,"total-table":0,unresolved:0};
  let reps=0,maxSteps=0,maxOnes=0,maxProof=0,stepChampion=null,onesChampion=null;
  // All labelled tables covered, no state-renaming or unused-state
  // assumption needed. Reflection is a bijection on nonhalt first moves.
  for(let id=0;id<total;id++){
   let z=id,table=[];for(let i=0;i<2*n;i++){table.push(z%radix);z=Math.floor(z/radix);}
   if(table[0]!==4*n&&!(table[0]&2))continue;
   const c=classify(table,n,128);if(!replay(table,n,c))throw Error("receipt");reps++;kinds[c.kind]++;
   const weight=table[0]===4*n?1:2;raw[c.kind]+=weight;
   if(weight===2){const r=reflect(table,n),d=classify(r,n,128);if(d.kind!==c.kind||!replay(r,n,d)||c.kind==="halt"&&(d.steps!==c.steps||d.ones!==c.ones))throw Error("reflection");reflectionChecks++;}
   if(c.kind==="halt"){
    if(c.steps>maxSteps){maxSteps=c.steps;stepChampion={table,c};}
    if(c.ones>maxOnes){maxOnes=c.ones;onesChampion={table,c};}
   }else if(c.kind==="cycle"||c.kind==="ray")maxProof=Math.max(maxProof,c.j);
  }
  if(Object.values(raw).reduce((a,b)=>a+b,0)!==total)throw Error("coverage");
  rows.push({n,total,reps,kinds,raw,maxSteps,maxOnes,maxProof,stepChampion,onesChampion,certified:raw.unresolved===0});
 }
 const controls=[
  {n:1,t:[3,4]}, // translated ray with unreachable halt
  {n:2,t:[6,8,0,8]}, // exact cycle with unreachable halt
  {n:1,t:[3,3]}, // write1 moveR forever, growing wake
  {n:1,t:[4,0]}, // immediate halt
  {n:2,t:[7,7,1,1]} // two states, move right then left
 ];
 for(const {n,t} of controls){const c=classify(t,n,32);if(!replay(t,n,c))throw Error("control");
  const bad=c.kind==="halt"?{...c,ones:c.ones+1}:{...c,d:c.d+1};
  if(c.kind==="total-table"?replay([4*n,...t.slice(1)],n,c):replay(t,n,bad))throw Error("mutation accepted");mutations++;
 }
 const capped=classify([3,4],1,0);if(capped.kind!=="unresolved"||!replay([3,4],1,capped))throw Error("cap");
 return {rows,reflectionChecks,mutations,capControl:capped.kind};
}
if(typeof module!=="undefined")module.exports={classify,replay,verify};
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(verify(),null,2));
