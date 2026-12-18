"use strict";
// §158: literal retirement of independent incidence components.
// Reuse §146 component restriction, §155 fixed table and §156 slots.
// Classical incidence connected components and chronological backtracking.
const M=require("./check_pnp_fixed_owner_tape_20261210.js"),S=require("./check_pnp_interval_owner_tape_20261210.js");
const ck=(x,m)=>{if(!x)throw Error(m)},bit=i=>1n<<BigInt(i);
function partition(rows,supports){
 const parent=Array.from({length:rows},(_,i)=>i),used=new Set();
 function find(x){while(parent[x]!==x){parent[x]=parent[parent[x]];x=parent[x]}return x}
 for(const s of supports){ck(s.length&&s.every((r,i)=>r>=0&&r<rows&&(!i||s[i-1]<r)),"support");for(const r of s){used.add(r);parent[find(r)]=find(s[0])}}
 if(used.size!==rows)return null;
 const m=new Map();for(let r=0;r<rows;r++){const p=find(r);if(!m.has(p))m.set(p,[]);m.get(p).push(r)}
 const components=[...m.values()].sort((a,b)=>a[0]-b[0]),order=components.flat(),to=Array(rows),comp=Array(rows);order.forEach((r,i)=>to[r]=i);components.forEach((c,i)=>c.forEach(r=>comp[r]=i));
 return {components,order,to,comp};
}
function prepare(rows,cols){
 const supports=S.supportsFromMasks(rows,cols),p=partition(rows,supports);if(!p)return {status:"UNSUPPORTED"};
 const Q=S.prepareSparse(rows,supports.map(s=>s.map(r=>p.to[r]).sort((a,b)=>a-b)));
 const tape=Q.tape.slice(),cuts=[];let old=-1;
 for(let g=0;g<Q.groups.length;g++){
  const c=p.comp[p.order[Q.groups[g].j]];
  if(c!==old){const at=Q.slots[g][0].at-(Q.width+3);ck(tape[at]==="G0","group header");tape[at]="C0";cuts.push({g,at,c});old=c}
 }
 return {...Q,tape,baseTape:Q.tape,originalCols:cols.slice(),partition:p,cuts};
}
// Independent graph search verifies original components; dense §156
// audit verifies complete remapped wire and original alternative ordinals.
function audit(rows,cols,Q){
 const supports=S.supportsFromMasks(rows,cols),adj=Array.from({length:rows},()=>[]);
 for(const s of supports)for(const r of s){adj[s[0]].push(r);adj[r].push(s[0])}
 let seen=new Set(),parts=[];
 for(let r=0;r<rows;r++)if(!seen.has(r)){let a=[r];seen.add(r);for(let i=0;i<a.length;i++)for(const t of adj[a[i]])if(!seen.has(t)){seen.add(t);a.push(t)}parts.push(a.sort((a,b)=>a-b))}
 ck(JSON.stringify(parts)===JSON.stringify(Q.partition.components),"component authority");
 const order=parts.flat(),to=Array(rows);order.forEach((r,i)=>to[r]=i);
 ck(order.join()===Q.partition.order.join()&&to.join()===Q.partition.to.join(),"row mapping");
 const mapped=supports.map(s=>s.reduce((m,r)=>m|bit(to[r]),0n)),D=M.prepare(rows,mapped,10000000,true,true);
 S.audit({...Q,tape:Q.baseTape},D);
 let at=0,headers=[];for(let g=0;g<Q.groups.length;g++){
  const i=Q.slots[g][0].at-(Q.width+3),r=order[Q.groups[g].j],c=parts.findIndex(a=>a.includes(r));
  if(!headers.length||headers.at(-1).c!==c)headers.push({g,at:i,c});
 }
 ck(JSON.stringify(headers)===JSON.stringify(Q.cuts),"complete cuts");
 const marked=new Set(headers.map(x=>x.at));
 ck(Q.tape.length===Q.baseTape.length&&Q.tape.every((s,i)=>s===(marked.has(i)?"C0":Q.baseTape[i])),"boundary wire");
 // Nothing covered survives between independent component blocks.
 for(const {g} of headers)if(g>0)ck(!Q.fibres[g-1].some(([,r])=>Q.last[r]>=g),"zero cross-component fibre");
 return true;
}
function compile(){
 const P=M.compile(true,true),symbols=P.symbols.concat(["C0","C1","C2"]),rules=new Map();
 for(const q of P.states)for(const s of symbols){
  const cut=/^C[012]$/.test(s),a=cut?"G"+s[1]:s;
  let [n,w,d]=P.rules.get(q+"|"+a);
  // Exhaustion at the first owner of an independent component is
  // exhaustion of that component, regardless of earlier witnesses.
  if(q==="exhaust"&&s==="C1"){n="EMPTY";w="C0";d=0}
  else if(cut&&/^G[012]$/.test(w))w="C"+w[1];
  rules.set(q+"|"+s,[n,w,d])
 }
 return {...P,symbols,rules};
}
function run(P,Q,cap){
 const z=M.run(P,Q,cap);
 if(z.status==="WITNESS"){let seen=0n,w=BigInt(z.witness);for(let v=0;v<Q.originalCols.length;v++)if(w&bit(v)){ck(!(seen&Q.originalCols[v]),"original overlap");seen|=Q.originalCols[v]}ck(seen===(1n<<BigInt(Q.rows))-1n,"original cover")}
 return z;
}
function fixture(k,empty=true){
 let cols=[];for(let i=0;i<k;i++)cols.push(bit(i),bit(i));
 if(empty)cols.push(bit(k)|bit(k+1),bit(k)|bit(k+2),bit(k+1)|bit(k+2));
 else cols.push(bit(k),bit(k+1),bit(k+2));
 return {rows:k+3,cols};
}
function campaign(){
 const P=compile(),B=M.compile(true,true);let seed=158,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 let o={states:P.states.length,symbols:P.symbols.length,rules:P.rules.size,cases:0,empty:0,positive:0,assignments:0,caps:0,tamper:0,steps:0,baseSteps:0,scales:[]};
 for(let t=0;t<300;t++){
  let rows=1+rnd(8),cols=Array.from({length:1+rnd(10)},()=>BigInt(1+rnd((1<<rows)-1)));
  if(t%3===0){cols=Array.from({length:rows},(_,r)=>bit(r));for(let i=0;i<3;i++)cols.push(bit(rnd(rows)))}
  const Q=prepare(rows,cols);if(Q.status!=="ADMITTED")continue;audit(rows,cols,Q);
  let want=false;for(let x=0n;x<1n<<BigInt(cols.length);x++){let m=0n,ok=true;for(let v=0;v<cols.length;v++)if(x&bit(v)){if(m&cols[v])ok=false;m|=cols[v]}if(ok&&m===(1n<<BigInt(rows))-1n)want=true;o.assignments++}
  const a=M.run(B,{...Q,tape:Q.baseTape},10000000),b=run(P,Q,10000000);
  ck(a.status===b.status&&b.status!=="UNKNOWN"&&(b.status==="WITNESS")===want,"source truth");if(want)ck(a.witness===b.witness,"same first witness");
  ck(run(P,Q,b.steps-1).status==="UNKNOWN"&&run(P,Q,b.steps).status===b.status,"literal cap");
  let T={...Q,tape:Q.tape.slice()};T.tape[Q.cuts[0].at]="G0";let bad=false;try{audit(rows,cols,T)}catch{bad=true}ck(bad,"tamper");o.tamper++;
  o.cases++;o.caps++;o.steps+=b.steps;o.baseSteps+=a.steps;o[want?"positive":"empty"]++;
 }
 for(const k of [1,4,8,12,16,24,32,64]){
  const {rows,cols}=fixture(k),Q=prepare(rows,cols);audit(rows,cols,Q);
  const a=M.run(B,{...Q,tape:Q.baseTape},2000000),b=run(P,Q,2000000);ck(b.status==="EMPTY","empty final component");
  const pos=fixture(k,false),R=prepare(pos.rows,pos.cols),p=run(P,R,2000000);ck(p.status==="WITNESS","positive components");
  o.scales.push({k,components:Q.cuts.length,width:Q.width,base:a.status,baseSteps:a.steps,cut:b.steps,positive:p.steps,cells:Q.tape.length})
 }return o
}
function agdaText(){return M.agdaText(compile()).replaceAll("PNPFixedOwnerTape155","PNPComponentRetirementTape158").replace("check_pnp_fixed_owner_tape_20261210.js","check_pnp_component_retirement_tape_20261210.js")}
module.exports={partition,prepare,audit,compile,run,fixture,campaign,agdaText};
if(require.main===module)console.log(process.argv.includes("--emit-agda")?agdaText():JSON.stringify(campaign(),null,2));
