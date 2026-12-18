"use strict";
// §156: interval-colour source row lifetimes; reuse §155's identical finite table.
// Standard interval partitioning and live-range allocation (linear scan).
// Original row/column identities and owner order retained; no archive reconstruction.
// Host preparation and output verification are NOT original single-tape transitions.
const M=require("./check_pnp_fixed_owner_tape_20261210.js");
const ck=(x,m)=>{if(!x)throw Error(m)},bit=i=>1n<<BigInt(i);
function supportsFromMasks(rows,cols){
 return cols.map(c=>{let s=[];for(let r=0;r<rows;r++)if(c&bit(r))s.push(r);ck(c>0n&&c<(1n<<BigInt(rows)),"mask");return s});
}
function prepareSparse(rows,supports){
 ck(Number.isSafeInteger(rows)&&rows>0,"rows");
 const byOwner=new Map(),cols=[],first=Array(rows).fill(Infinity),last=Array(rows).fill(-1);
 for(let v=0;v<supports.length;v++){
  const s=supports[v];ck(s.length>0&&s.every((r,i)=>Number.isSafeInteger(r)&&r>=0&&r<rows&&(!i||r>s[i-1])),"sorted original support");
  cols.push(s.reduce((m,r)=>m|bit(r),0n));
  if(!byOwner.has(s[0]))byOwner.set(s[0],[]);byOwner.get(s[0]).push(v);
 }
 const groups=[...byOwner.keys()].sort((a,b)=>a-b).map(j=>({j,vs:byOwner.get(j)}));
 for(let g=0;g<groups.length;g++)for(const v of groups[g].vs)for(const r of supports[v]){first[r]=Math.min(first[r],g);last[r]=g;}
 if(last.some(x=>x<0))return {status:"UNSUPPORTED",reason:"uncovered row"};
 const births=groups.map(()=>[]),deaths=groups.map(()=>[]);
 for(let r=0;r<rows;r++){births[first[r]].push(r);deaths[last[r]].push(r)}
 const slot=Array(rows).fill(-1),free=[],active=new Map(),fibres=[];let width=0;
 for(let g=0;g<groups.length;g++){
  for(const r of births[g]){let k=free.length?free.pop():width++;slot[r]=k;active.set(k,r)}
  fibres.push([...active.entries()].sort((a,b)=>a[0]-b[0]));
  for(const r of deaths[g]){active.delete(slot[r]);free.push(slot[r])}
 }
 ck(width===Math.max(...fibres.map(f=>f.length)),"interval width");
 const tape=["H"],slots=[];
 for(let g=0;g<groups.length;g++){
  const {j,vs}=groups[g],f=new Map(fibres[g]);
  tape.push("G0","M0",...Array(width).fill("B/0/0/0"),"I");
  const a=[];for(const v of [-1,...vs]){
   a.push({v,at:tape.length});tape.push("A0");
   const s=new Set(v<0?[]:supports[v]);
   for(let k=0;k<width;k++){
    const r=f.get(k);let flag=1;
    if(r!==undefined){flag=0;for(let old=0;old<=1;old++){
     const chosen=s.has(r),ret=last[r]===g;
     const ok=!(old&&chosen)&&(!ret||old||chosen)&&(r!==j||old===Number(v<0));
     flag+=(ok?1+Number(!ret&&!!(old||chosen)):0)*(old?3:1);
    }}
    tape.push("D/"+flag+"/0/0");
   }
  }slots.push(a);
 }
 tape.push("E");
 ck(tape.length===2+groups.length*(width+3)+(supports.length+groups.length)*(width+1),"wire size");
 return {status:"ADMITTED",rows,cols,groups,slots,tape,width,slot,first,last,fibres};
}
// Independent comparison with §155 dense source-owned preparation. This is a
// qualification oracle, NOT part of a claimed affordable original input clock.
function audit(Q,D){
 ck(Q.status==="ADMITTED"&&D.status==="ADMITTED"&&Q.rows===D.rows&&Q.cols.every((x,i)=>x===D.cols[i]),"source");
 ck(Q.groups.length===D.groups.length&&Q.slots.length===D.slots.length,"groups");
 let compared=0,at=0;const read=x=>ck(Q.tape[at++]===x,"wire layout");
 const first=Array(Q.rows).fill(Infinity),last=Array(Q.rows).fill(-1);
 for(let g=0;g<D.groups.length;g++)for(const v of D.groups[g].vs)for(let r=0;r<Q.rows;r++)if(D.cols[v]&bit(r)){first[r]=Math.min(first[r],g);last[r]=g}
 ck(first.every((x,i)=>x===Q.first[i]&&last[i]===Q.last[i]),"source lifetimes");
 ck(Q.width===Math.max(...Q.fibres.map(f=>f.length)),"width");
 read("H");
 for(let g=0;g<Q.groups.length;g++){
  const q=Q.groups[g],d=D.groups[g],f=new Map(Q.fibres[g]);
  ck(q.j===d.j&&q.vs.join()===d.vs.join(),"original owners");
  ck(Q.fibres[g].length===f.size&&[...f.keys()].every(k=>Number.isInteger(k)&&k>=0&&k<Q.width),"slot range");
  read("G0");read("M0");for(let k=0;k<Q.width;k++)read("B/0/0/0");read("I");
  ck(Q.slots[g].length===D.slots[g].length,"choice count");
  for(let r=0;r<Q.rows;r++){
   let active=Q.first[r]<=g&&g<=Q.last[r];
   ck(active===(f.get(Q.slot[r])===r),"lifetime fibre");
   if(active&&g<Q.last[r]&&g+1<Q.groups.length)ck(new Map(Q.fibres[g+1]).get(Q.slot[r])===r,"persistent slot");
  }
  for(let a=0;a<Q.slots[g].length;a++){
   let x=Q.slots[g][a],y=D.slots[g][a];ck(x.v===y.v&&x.at===at,"choice");read("A0");
   for(let k=0;k<Q.width;k++){
    let r=f.get(k),want=r===undefined?"D/1/0/0":D.tape[y.at+1+r];
    read(want);compared++;
   }
   // An omitted row has zero entry, no selected incidence and no retirement.
   for(let r=0;r<Q.rows;r++)if(f.get(Q.slot[r])!==r){
    let flag=Number(D.tape[y.at+1+r].split("/")[1]);
    ck(flag%3===1,"omitted zero maps to zero");compared++;
   }
  }
 }
 read("E");ck(at===Q.tape.length,"wire end");
 return compared;
}
function brute(rows,cols){
 let all=(1n<<BigInt(rows))-1n,checks=0,found=false;
 for(let x=0n;x<1n<<BigInt(cols.length);x++){
  let seen=0n,ok=true;for(let v=0;v<cols.length;v++)if(x&bit(v)){if(seen&cols[v])ok=false;seen|=cols[v]}
  if(ok&&seen===all)found=true;checks++;
 }return {found,checks};
}
function campaign(D,scale=false){
 const P=M.compile(true,true);let seed=156,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 let out={cases:0,unsupported:0,assignments:0,guardCells:0,exactCaps:0,steps:0,denseSteps:0,cells:0,denseCells:0,shrunk:0,memoHits:0,tamper:0,scale:[]};
 for(let t=0;t<350;t++){
  let rows=1+rnd(9),cols=Array.from({length:1+rnd(10)},()=>BigInt(1+rnd((1<<rows)-1)));
  // Also exercise genuinely disjoint live intervals, duplicates and skip.
  if(t%3===0)cols=Array.from({length:rows},(_,r)=>bit(r)).concat(Array.from({length:1+rnd(4)},()=>bit(rnd(rows))));
  const b=brute(rows,cols),Q=prepareSparse(rows,supportsFromMasks(rows,cols));out.assignments+=b.checks;
  if(Q.status!=="ADMITTED"){ck(!b.found,"uncovered");out.unsupported++;continue}
  const W=M.prepare(rows,cols,10000000,true,true);out.guardCells+=audit(Q,W);
  for(const pos of [0,Q.slots[0][0].at,Q.slots[0][0].at+1,Q.tape.length-1]){const T={...Q,tape:Q.tape.slice()};T.tape[pos]="_";let bad=false;try{audit(T,W)}catch{bad=true}ck(bad,"wire tamper");out.tamper++}
  const z=M.run(P,Q,20000000),w=M.run(P,W,20000000);
  ck(z.status===w.status&&z.status!=="UNKNOWN"&&z.witness===w.witness&&(z.status==="WITNESS")===b.found,"original witness");
  ck(M.run(P,Q,z.steps-1).status==="UNKNOWN"&&M.run(P,Q,z.steps).status===z.status,"literal cap");
  out.cases++;out.exactCaps++;out.steps+=z.steps;out.denseSteps+=w.steps;out.cells+=Q.tape.length;out.denseCells+=W.tape.length;out.shrunk+=Number(Q.width<rows);out.memoHits+=z.visits.memoHit||0;
 }
 if(scale)for(const [n,d] of [[3,1],[6,1],[9,1],[3,2],[6,2],[9,2],[3,3],[6,3],[9,3]]){
  const a=D.coupled(n,d,Array(d).fill(0)),F=[],rr=Array.from({length:a.rows},()=>[]);
  for(let v=0;v<a.cols.length;v++)for(let r=0;r<a.rows;r++)if(a.cols[v]&bit(r))rr[r].push(v+1);
  for(const c of rr){F.push(c);for(let i=0;i<c.length;i++)for(let j=i+1;j<c.length;j++)F.push([-c[i],-c[j]])}
  const I=D.pullExactOne(a.cols.length,F,10000000);ck(I.status==="ADMITTED","original ingress");
  const Q=prepareSparse(I.rows.length,supportsFromMasks(I.rows.length,I.cols)),W=M.prepare(I.rows.length,I.cols,10000000,true,true);
  const compared=audit(Q,W),z=M.run(P,Q,90000000);
  if(z.status==="WITNESS"){
   let x=0n;for(let i=0;i<I.ids.length;i++)if(BigInt(z.witness)&bit(i))x|=bit(I.ids[i]-1);
   ck(F.every(c=>c.some(l=>!!(x&bit(Math.abs(l)-1))===(l>0))),"original CNF");
  }
  out.scale.push({n,d,rows:Q.rows,width:Q.width,cells:Q.tape.length,denseCells:W.tape.length,status:z.status,steps:z.steps,compared});
 }return out;
}
module.exports={prepareSparse,supportsFromMasks,audit,campaign};
if(require.main===module)console.log(JSON.stringify(campaign(require("./check_pnp_ndim_boundary_fabric_20261210.js"),process.argv.includes("--scale")),null,2));
