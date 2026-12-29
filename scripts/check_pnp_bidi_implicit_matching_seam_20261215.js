"use strict";
// Classical bipartite matching/Hall donor. Original row ownership seam, not a general X3C algorithm.
function engine(Hall){
 const ck=(x,m)=>{if(!x)throw Error(m)},range=n=>Array.from({length:n},(_,i)=>i),eq=(a,b)=>a.size===b.size&&[...a].every(x=>b.has(x));
 function chart(C,n){
  ck(Number.isInteger(n)&&n>0&&n%3===0&&C.every(a=>a.length===3&&new Set(a).size===3&&a.every(r=>Number.isInteger(r)&&r>=0&&r<n)),"original source");
  const post=Array.from({length:n},()=>[]);C.forEach((a,j)=>a.forEach(r=>post[r].push(j)));
  if(post.some(a=>!a.length))return null;
  const groups=new Map();for(let r=0;r<n;r++){const k=post[r].join(",");if(!groups.has(k))groups.set(k,[]);groups.get(k).push(r);}
  const single=[...groups.values()].filter(a=>a.length===1).map(a=>a[0]),pair=[...groups.values()].filter(a=>a.length===2),L=new Set(single),R=new Map(pair.flatMap((a,i)=>a.map(r=>[r,i])));
  if(single.length!==pair.length||single.length+2*pair.length!==n)return null;
  const edges=C.map(a=>{const s=a.filter(r=>L.has(r)),p=a.filter(r=>R.has(r));return s.length===1&&p.length===2&&R.get(p[0])===R.get(p[1])?{s:s[0],p:R.get(p[0])}:null;});
  if(edges.some(x=>!x))return null;
  return {single,pair,edges,post};
 }
 function scope(C,n,side,req){
  ck(Array.isArray(side)&&side.length===C.length&&side.every(x=>x===0||x===1),"partition");
  ck(Array.isArray(req)&&new Set(req.map(a=>a[0])).size===req.length&&req.every(a=>Array.isArray(a)&&a.length===2&&Number.isInteger(a[0])&&a[0]>=0&&a[0]<n&&(a[1]===0||a[1]===1)),"ownership requirements");
  return new Map(req);
 }
 function solve(C,n,side,req,opt={}){
  const Q=scope(C,n,side,req),g=chart(C,n),cap=opt.work??10000000,T={work:0,edges:C.length,augments:0,scans:0,chargeColumns:0,returnChecks:0},stop=Symbol();
  const pay=(a=1)=>{if(a>cap-T.work)throw stop;T.work+=a;},out=(status,x={})=>({status,T,...x});
  if(!g)return out("UNKNOWN",{reason:"not recognized twin matching source"});
  try{
   pay(n+3*C.length+req.length);
   const nb=new Map(g.single.map(r=>[r,[]]));
   for(let j=0;j<C.length;j++){pay(3);if(C[j].some(r=>Q.has(r)&&Q.get(r)!==side[j]))continue;nb.get(g.edges[j].s).push(j);}
   const owner=new Map(),left=new Map();
   for(const s of g.single){
    const queue=[s],seen=new Set(queue),prev=new Map();let free=-1;
    for(let h=0;h<queue.length&&free<0;h++)for(const j of nb.get(queue[h])){
     pay();T.scans++;const p=g.edges[j].p;if(prev.has(p))continue;prev.set(p,{s:queue[h],j});
     if(!owner.has(p)){free=p;break;}const u=owner.get(p);if(!seen.has(u)){seen.add(u);queue.push(u);}
    }
    if(free<0){
     const cert={S:queue,T:[...prev.keys()].flatMap(p=>g.pair[p])};
     pay(3*C.length);T.chargeColumns+=C.length;const E=Hall.demand(C,n,cert),cube=new Map(),blocked=[];
     for(const j of E){pay(3);T.returnChecks++;const r=C[j].find(r=>Q.has(r)&&Q.get(r)!==side[j]);ck(r!==undefined,"Hall crossing ownership");cube.set(r,Q.get(r));blocked.push({j,r});}
     return out("REFUSED",{cert,cube:[...cube].sort((a,b)=>a[0]-b[0]),blocked});
    }
    while(free>=0){pay();const {s,j}=prev.get(free),old=left.get(s);left.set(s,j);owner.set(free,s);free=old===undefined?-1:g.edges[old].p;}T.augments++;
   }
   const W=[...left.values()];pay(n+3*W.length);ck(W.length===n/3&&new Set(W.flatMap(j=>C[j])).size===n,"original cover");
   const L=W.filter(j=>side[j]===0),R=W.filter(j=>side[j]===1);
   return out("WITNESS",{W,L,R});
  }catch(e){if(e===stop)return out("UNKNOWN",{reason:"work cap"});throw e;}
 }
 // Negative replay doesn't trust the matching quotient or its search.
 // Original Hall charge plus exact ownership reasons suffice.
 function replay(C,n,side,req,z){
  const Q=scope(C,n,side,req);
  if(z.status==="UNKNOWN")return {checks:0};
  if(z.status==="WITNESS"){
   const W=z.W,valid=j=>Number.isInteger(j)&&j>=0&&j<C.length;
   ck(W.length===n/3&&new Set(W).size===W.length&&W.every(valid),"original witness ids");
   const count=Array(n).fill(0);for(const j of W)for(const r of C[j]){count[r]++;ck(!Q.has(r)||Q.get(r)===side[j],"row owner");}
   ck(count.every(x=>x===1)&&eq(new Set(z.L),new Set(W.filter(j=>side[j]===0)))&&eq(new Set(z.R),new Set(W.filter(j=>side[j]===1))),"original witness and sides");
   return {checks:n,rows:n};
  }
  ck(z.status==="REFUSED","status");const E=Hall.demand(C,n,z.cert),K=scope(C,n,side,z.cube);
  ck([...K].every(([r,b])=>Q.get(r)===b),"returned cube subset");
  ck(z.blocked.length===E.length&&eq(new Set(z.blocked.map(a=>a.j)),new Set(E)),"complete Hall demand coverage");
  for(const {j,r} of z.blocked)ck(C[j].includes(r)&&K.has(r)&&K.get(r)!==side[j],"original ownership exclusion");
  return {checks:E.length,demand:E,cube:z.cube};
 }
 return {chart,solve,replay};
}
function controls(E){
 const ck=(x,m)=>{if(!x)throw Error(m)};
 let seed=369910,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,queries:0,permutations:0,witnesses:0,refusals:0,globalChecks:0,cubeReduced:0,zeroCaps:0,tamper:0};
 for(let t=0;t<200;t++){
  const k=2+rnd(5),n=3*k,C=[];for(let i=0;i<k;i++)for(let j=0;j<k;j++)if(j===i||j===(i+1)%k||rnd(3)===0)C.push([2*i,2*i+1,2*k+j]);
  const Ws=[],used=new Set(),W=[];function go(i){if(i===k){Ws.push(W.slice());return;}for(let j=0;j<C.length;j++)if(C[j][0]===2*i&&!used.has(C[j][2])){used.add(C[j][2]);W.push(j);go(i+1);W.pop();used.delete(C[j][2]);}}go(0);T.permutations+=Ws.length;
  const side=C.map(()=>rnd(2));ck(E.chart(C,n),"matching source");
  for(let q=0;q<6;q++){
   const req=Array.from({length:n},(_,r)=>r).filter(()=>rnd(3)===0).map(r=>[r,rnd(2)]),holds=(w,Q)=>Q.every(([r,b])=>w.some(j=>C[j].includes(r)&&side[j]===b)),z=E.solve(C,n,side,req),v=E.replay(C,n,side,req,z);
   ck(z.status===(Ws.some(w=>holds(w,req))?"WITNESS":"REFUSED"),"matching oracle");T.queries++;
   if(z.status==="WITNESS")T.witnesses++;
   else{T.refusals++;T.cubeReduced+=z.cube.length<req.length;for(const w of Ws){ck(!holds(w,z.cube)&&w.some(j=>v.demand.includes(j)),"global returned cube and payment");T.globalChecks++;}
    if(!T.tamper&&z.blocked.length){const bad=JSON.parse(JSON.stringify(z));bad.blocked.pop();let rejected=false;try{E.replay(C,n,side,req,bad)}catch(e){rejected=true;}ck(rejected,"missing crossing");T.tamper++;}}
  }
  ck(E.solve(C,n,side,[],{work:0}).status==="UNKNOWN","cap");T.zeroCaps++;T.sources++;
 }
 return T;
}
module.exports={engine,controls};
if(require.main===module)console.log(JSON.stringify(controls(engine(require("./check_pnp_bidi_implicit_hall_payment_20261215.js")))));
