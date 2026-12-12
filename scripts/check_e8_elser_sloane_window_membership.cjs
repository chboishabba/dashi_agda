// Johl Brown / DASHI: original source-window receiver regression.
// All decisions use exact Q(sqrt5) primal/dual certificates.
const fs=require('node:fs'),path=require('node:path');
const {audit:coxeter}=require('./check_e8_coxeter_golden_phase_weld.cjs');
const {audit:window}=require('./check_e8_elser_sloane_window.cjs');
const replay=function replay(source,coxeter,window,receipt){
 const assert=(b,m)=>{if(!b)throw Error(m)},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),I=Array.from({length:8},(_,i)=>i),eye=I.map(i=>I.map(j=>+(i===j))),transpose=a=>I.map(i=>I.map(j=>a[j][i])),mm=(a,b)=>a.map(r=>I.map(j=>r.reduce((s,x,k)=>s+x*b[k][j],0))),mv=(a,b)=>a.map(r=>r.reduce((s,x,k)=>s+x*b[k],0));
 const {G,roots}=coxeter(source,true),S=receipt.sourceChart;
 const H=[[4,7,10,8,6,4,2,5],[7,14,20,16,12,8,4,10],[10,20,30,24,18,12,6,15],[8,16,24,20,15,10,5,12],[6,12,18,15,12,8,4,9],[4,8,12,10,8,6,3,6],[2,4,6,5,4,3,2,3],[5,10,15,12,9,6,3,8]];
 assert(eq(mm(H,G),eye)&&eq(mm(G,H),eye),"original Gram inverse");assert(eq(mm(transpose(S),S),G.map(r=>r.map(v=>4*v))),"source metric");
 const inv4=mm(H,transpose(S));assert(eq(mm(inv4,S),eye.map(r=>r.map(v=>4*v))),"source inverse");
 const receiver=window(source,coxeter,{receiver:true}),tests=[];
 // Source Table-II generators are physical coordinates multiplied by 12;
 // S maps to doubled coordinates. Thus source numerator / 6 lifts back
 // by (4 S^-1)/24. These selected vertices occur in the existing hull
 // containment receipts (not invented by the test).
 const vertices=[...new Map(receipt.containmentReceipts.flatMap(o=>o.weights.map(w=>w.vertex)).map(v=>[v.join(","),v])).values()].slice(0,4);
 for(const v of vertices){const u=mv(inv4,v);
  for(const [a,d,expect] of [[0,1,"interior"],[1,2,"interior"],[1,1,"boundary"],[-1,1,"boundary"],[2,1,"exterior"]]){
   const x=u.map(n=>[String(a*n),"0",String(24*d)]),r=receiver.classifyPoint(x);
   assert(r.kind===expect,`vertex ${v}: ${a}/${d}: ${r.kind} != ${expect}`);
   tests.push({vertex:v,scale:[a,d],kind:r.kind,witness:r});
  }
 }
 for(const o of receipt.orbits){const r=receiver.classifyPoint(o.representative);assert((r.kind!=="exterior")===o.accepted,"shell orbit");tests.push({shell:o.norm,point:o.representative,kind:r.kind,witness:r})}
 return {tests,counts:Object.fromEntries(["interior","boundary","exterior"].map(k=>[k,tests.filter(t=>t.kind===k).length])),sourceVertices:vertices.length,scope:"exact Q(sqrt5) LP certificates on original source root inequalities"};
};
if(require.main===module)console.log(JSON.stringify(replay(fs.readFileSync(path.join(__dirname,'exceptional_e8_centralizer_transport.py'),'utf8'),coxeter,window,JSON.parse(fs.readFileSync(path.join(__dirname,'../outputs/e8_elser_sloane_window_exact_receipt.json'),'utf8'))),null,2));
module.exports={replay};
