'use strict';
// Johl Brown / DASHI agent-assisted; differential control for the
// original Lean MCSP Machine (two-way integer work head, one-way
// input cursor, arbitrary consume bit). No SAT/MCSP threshold claim.
function campaign(){
 const ck=(x,m)=>{if(!x)throw Error(m)},N=8,T=24,Q=4,A=3,records={machines:0,runs:0,pairs:0,compatible:0,overlap:0,splices:0,negative:0,cursorStay:0,charged:0,maxCross:0};
 let seed=903681,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 const bit=(x,i)=>x>>i&1;
 function run(D,x){
  let q=0,h=0,p=0,tape=new Map(),trace=[];
  for(let t=0;t<=T;t++){
   trace.push({q,h,p});if(t===T||q<0)continue;
   let [r,w,d,c]=D[q][tape.get(h)??2][p<N?bit(x,p):2];tape.set(h,w);q=r;h+=d;p+=+(c&&p<N);
  }return {x,trace,accept:q===-1}
 }
 function receipt(R,cut){
  let out=[],left=new Set(),right=new Set(),guard=[];
  for(let t=0;t<T;t++){
   const u=R.trace[t],v=R.trace[t+1],l=u.h<=cut;
   if(u.p<N)(l?left:right).add(u.p);
   if(l!==(v.h<=cut)){out.push([t,v.q,v.h,v.p]);guard.push(v.p===N?2:bit(R.x,v.p))}
  }return {out,left,right,guard,key:JSON.stringify([out,guard])}
 }
 function test(D){
  const runs=Array.from({length:1<<N},(_,x)=>run(D,x));records.machines++;records.runs+=runs.length;
  for(let R of runs){
   let sum=0;for(let cut=-T;cut<T;cut++)sum+=receipt(R,cut).out.length;
   let movement=R.trace.slice(1).reduce((s,v,i)=>s+Math.abs(v.h-R.trace[i].h),0);
   ck(sum===movement&&sum<=T,"disjoint physical charge");records.charged++;
   records.cursorStay+=R.trace.slice(1).filter((v,i)=>R.trace[i].q>=0&&v.p===R.trace[i].p).length;
  }
  for(let cut=-3;cut<=3;cut++){
   const groups=new Map();
   for(let R of runs){let r=receipt(R,cut);records.maxCross=Math.max(records.maxCross,r.out.length);
    if(!R.accept)continue;let k=JSON.stringify(r.out);if(!groups.has(k))groups.set(k,[]);groups.get(k).push([R,r])}
   for(let G of groups.values())for(let i=0;i<G.length;i++)for(let j=0;j<G.length;j++){
    const [X,L]=G[i],[Y,R]=G[j];records.pairs++;
    let overlap=[...L.left].filter(p=>R.right.has(p));
    ck(overlap.every(p=>L.out.some(e=>e[3]===p)),"overlap not at crossing cursor");records.overlap+=overlap.length;
    if(L.key!==R.key){records.negative++;continue}records.compatible++;
    let z=Y.x;for(let p of L.left)z=(z&~(1<<p))|(bit(X.x,p)<<p);
    ck(overlap.every(p=>bit(X.x,p)===bit(Y.x,p)),"guard overlap");
    const Z=run(D,z);ck(Z.accept,"actual hybrid acceptance");
    ck(JSON.stringify(receipt(Z,cut).out)===JSON.stringify(L.out),"actual hybrid receipt");
    records.splices++;
   }
  }
 }
 // deterministic alternating side read/stay schedule, then accept.
 const alternating=Array.from({length:Q},(_,q)=>Array.from({length:A},()=>Array.from({length:A},(_,x)=>q===3?[-1,0,0,false]:x===2?[-1,0,0,false]:[q===0?1:q===1?2:0,x,q===1?1:-1,q!==0])));
 // Dedicated crossing/stay guard: reads same input on opposite sides.
 const guard=Array.from({length:Q},(_,q)=>Array.from({length:A},()=>Array.from({length:A},(_,x)=>q===0?[1,x,1,false]:q===1?[2,x,-1,true]:[-1,x,0,true])));
 test(alternating);test(guard);
 for(let k=0;k<10;k++){let D=Array.from({length:Q},()=>Array.from({length:A},()=>Array.from({length:A},()=>[rnd(Q+2)-2,rnd(A),rnd(3)-1,!!rnd(2)])));test(D)}
 ck(records.overlap>0&&records.negative>0&&records.splices>0,"nonvacuous controls");return records
}
module.exports={campaign};
if(require.main===module)console.log(JSON.stringify(campaign(),null,2));
