"use strict";
// Exact occurrence-port reduction. Both side extension relations are products; their meet retains arbitrary X3C.
function engine(Phase){
 const ck=(x,m)=>{if(!x)throw Error(m)},range=n=>Array.from({length:n},(_,i)=>i);
 function build(C,n){
  ck(Number.isInteger(n)&&n>0&&n%3===0&&C.every(a=>a.length===3&&new Set(a).size===3&&a.every(r=>Number.isInteger(r)&&r>=0&&r<n)),"source");
  const m=C.length,B=3*m,ports=Array.from({length:n},()=>[]),A=C.map((_,j)=>[3*j,3*j+1,3*j+2]),L=range(m),R=[];
  for(let j=0;j<m;j++)for(let h=0;h<3;h++){
   const r=C[j][h],p=3*j+h,k=A.length;ports[r].push(p);R.push(k);A.push([B+2*r,B+2*r+1,p]);
  }
  return {C:A,n:B+2*n,L,R,ports,B,source:C,sourceRows:n};
 }
 function cover(C,n,W){if(!Array.isArray(W)||W.length!==n/3||new Set(W).size!==W.length||W.some(j=>!Number.isInteger(j)||j<0||j>=C.length))return false;const counts=Array(n).fill(0);for(const j of W)for(const r of C[j])counts[r]++;return counts.every(x=>x===1);}
 function lift(C,n,W){
  ck(cover(C,n,W),"source witness");const s=build(C,n),J=new Set(W),X=s.L.filter(j=>!J.has(j));
  for(const j of W)for(let h=0;h<3;h++)X.push(C.length+3*j+h);
  ck(cover(s.C,s.n,X),"lift");return X;
 }
 function lower(C,n,W){
  const s=build(C,n);ck(cover(s.C,s.n,W),"port endpoint");const J=new Set(W),X=s.L.filter(j=>!J.has(j));ck(cover(C,n,X),"lower");
  ck(lift(C,n,X).every(j=>J.has(j)),"bijection");return X;
 }
 function scope(s,req){
  ck(Array.isArray(req)&&new Set(req.map(a=>a[0])).size===req.length&&req.every(a=>Array.isArray(a)&&a.length===2&&Number.isInteger(a[0])&&a[0]>=0&&a[0]<s.B&&(a[1]===0||a[1]===1)),"partial port ownership");return new Map(req);
 }
 // Local membership/partial extension of each side is a direct product
 // of independent equality or one-hot constraints. 0 means left, 1 right.
 function local(s,side,req){
  const Q=scope(s,req),W=[],assigned=[],factors=side===0?s.L.map(j=>s.C[j]):s.ports;
  ck(side===0||side===1,"side");
  for(let i=0;i<factors.length;i++){
   const g=factors[i],a=g.filter(p=>Q.get(p)===0),b=g.filter(p=>Q.get(p)===1);
   if(side===0){
    if(a.length&&b.length)return {status:"REFUSED",factor:i,cube:[[a[0],0],[b[0],1]]};
    const pay=a.length>0;if(pay)W.push(i);for(const p of g)assigned.push([p,pay?0:1]);
   }else{
    if(b.length>1)return {status:"REFUSED",factor:i,cube:b.slice(0,2).map(p=>[p,1])};
    if(a.length===g.length)return {status:"REFUSED",factor:i,cube:a.map(p=>[p,0])};
    const p=b.length?b[0]:g.find(p=>Q.get(p)!==0);W.push(s.L.length+p);
    for(const q of g)assigned.push([q,q===p?1:0]);
   }
  }
  return {status:"WITNESS",W,assigned};
 }
 function replayLocal(s,side,req,z){
  const Q=scope(s,req);ck(side===0||side===1,"side");
  if(z.status==="REFUSED"){
   const f=side===0?s.L.map(j=>s.C[j]):s.ports,K=scope(s,z.cube),g=f[z.factor];ck(Array.isArray(g)&&[...K].every(([p,b])=>g.includes(p)&&Q.get(p)===b),"local support");
   const v=[...K.values()],no=side===0?v.includes(0)&&v.includes(1):v.filter(b=>b===1).length>=2||g.every(p=>K.get(p)===0);
   ck(no,"local refusal");return;
  }
  ck(z.status==="WITNESS","local status");const P=scope(s,z.assigned);
  ck(P.size===s.B&&[...Q].every(([p,b])=>P.get(p)===b),"local assignment");
  const bank=new Set(side===0?s.L:s.R);ck(new Set(z.W).size===z.W.length&&z.W.every(j=>bank.has(j)),"local original columns");
  const paid=new Set();for(const j of z.W)for(const r of s.C[j]){ck(!paid.has(r),"local disjoint");paid.add(r);}
  for(let p=0;p<s.B;p++)ck(paid.has(p)===(P.get(p)===side),"port ownership");
  if(side===1)for(let r=s.B;r<s.n;r++)ck(paid.has(r),"private exact payment");
 }
 // Joint BIDI quotient: left equality contracts three port occurrences
 // to one original x_j; right local exact-one becomes Hx=1. Use existing
 // exact original phase owner, not a supposed cheap compatibility oracle.
 function solve(C,n,opt={}){
  const s=build(C,n),L=local(s,0,[]),R=local(s,1,[]);replayLocal(s,0,[],L);replayLocal(s,1,[],R);
  const q=Phase.acquire(C,n,[],range(C.length),{exact:true,nodes:opt.nodes??10000,work:opt.work??1000000});
  if(q.status==="WITNESS")return {status:"WITNESS",W:lift(C,n,q.W),sourceW:q.W,L,R,T:q.T};
  if(q.status==="REFUSED"){ck(Phase.verify(C,n,q.cert).length===0,"unconditional source refusal");return {status:"REFUSED",cert:q.cert,L,R,T:q.T};}
  return {status:"UNKNOWN",L,R,T:q.T};
 }
 function replay(C,n,z){
  const s=build(C,n);replayLocal(s,0,[],z.L);replayLocal(s,1,[],z.R);
  if(z.status==="WITNESS"){const W=lower(C,n,z.W);ck(W.length===z.sourceW.length&&W.every(j=>z.sourceW.includes(j)),"source projection");}
  else if(z.status==="REFUSED")ck(Phase.verify(C,n,z.cert).length===0,"joint exact refusal");
  else ck(z.status==="UNKNOWN","joint cap");
 }
 return {build,cover,lift,lower,local,replayLocal,solve,replay};
}
function controls(E){
 const ck=(x,m)=>{if(!x)throw Error(m)};
 let seed=369712,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,sourceSubsets:0,portSubsets:0,lifts:0,lowers:0,localQueries:0,localOracleMasks:0,localRefusals:0,jointQueries:0,locallyYesJointNo:0,caps:0,tamper:0};
 for(let t=0;t<200;t++){
  const n=t%3===0?3:6,C=Array.from({length:1+rnd(5)},()=>{let a=new Set();while(a.size<3)a.add(rnd(n));return [...a]});if(t%4===0)for(let r=0;r<n;r+=3)C.push([r,r+1,r+2]);const s=E.build(C,n),Ws=[];
  for(let b=0;b<2**C.length;b++){T.sourceSubsets++;const W=C.map((_,j)=>j).filter(j=>b>>j&1);if(E.cover(C,n,W)){Ws.push(W);const Z=E.lift(C,n,W);ck(E.lower(C,n,Z).join(",")===W.join(","),"source lift/lower");T.lifts++;}}
  if(s.C.length<=16){let z=0;for(let b=0;b<2**s.C.length;b++){T.portSubsets++;const W=s.C.map((_,j)=>j).filter(j=>b>>j&1);if(E.cover(s.C,s.n,W)){z++;ck(Ws.some(w=>w.join(",")===E.lower(C,n,W).join(",")),"port lower");T.lowers++;}}ck(z===Ws.length,"bijection oracle");}
  // Enumerate local factor assignments independently by original subsets,
  // not by the solver's equality/one-hot rule.
  for(const side of [0,1]){
   const bank=side?s.R:s.L,local=[];
   for(let b=0;b<2**bank.length;b++){T.localOracleMasks++;const W=bank.filter((_,j)=>b>>j&1),pay=W.flatMap(j=>s.C[j]);if(new Set(pay).size!==pay.length||side===1&&pay.filter(r=>r>=s.B).length!==2*n)continue;local.push(new Set(pay.filter(r=>r<s.B)));}
   for(let q=0;q<4;q++){
    const req=Array.from({length:s.B},(_,p)=>p).filter(()=>rnd(4)===0).map(p=>[p,rnd(2)]),z=E.local(s,side,req);E.replayLocal(s,side,req,z);
    ck(z.status===(local.some(p=>req.every(([r,b])=>p.has(r)===(b===side)))?"WITNESS":"REFUSED"),"local extension oracle");T.localQueries++;T.localRefusals+=z.status==="REFUSED";
    if(!T.tamper&&z.status==="REFUSED"&&z.cube.length){const bad=JSON.parse(JSON.stringify(z));bad.cube.pop();let reject=false;try{E.replayLocal(s,side,req,bad)}catch(e){reject=true;}ck(reject,"local tamper");T.tamper++;}
   }
  }
  const q=E.solve(C,n);E.replay(C,n,q);ck(q.status===(Ws.length?"WITNESS":"REFUSED"),"joint exact");T.jointQueries++;
  T.locallyYesJointNo+=q.status==="REFUSED"&&q.L.status==="WITNESS"&&q.R.status==="WITNESS";
  const u=E.solve(C,n,{work:0});E.replay(C,n,u);ck(u.status==="UNKNOWN","cap");T.caps++;T.sources++;
 }
 const C=[[0,1,2],[0,3,4],[1,3,5],[2,4,5]],s=E.build(C,6),q=E.solve(C,6);E.replay(C,6,q);ck(q.status==="REFUSED"&&q.L.status==="WITNESS"&&q.R.status==="WITNESS","strict local yes/joint no");
 return {T,strict:{source:C,rows:s.n,columns:s.C.length,left:q.L.status,right:q.R.status,joint:q.status}};
}
module.exports={engine,controls};
if(require.main===module)console.log(JSON.stringify(controls(engine(require("./check_pnp_bidi_exact_phase_demand_20261215.js")))));
