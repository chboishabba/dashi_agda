// Section109: witness dominance and full-language incompatible-splice mass.
// Finite regression only. No full-family acquisition assumed affordable.
"use strict";
const ck=(x,m)=>{if(!x)throw Error(m)},seq=n=>Array.from({length:n},(_,i)=>i);
function campaign(Front,M,Two,Gauge,Signed,tape,enumK,Cut){
 let K=Front(M,Two,Gauge,Signed),seed=109369,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/2**32*n)};
 let S={fixtures:0,witnesses:0,dominanceDrops:0,dominanceProbes:0,plainWork:0,dominanceWork:0,refusals:0,retainedChecks:0,antichainChecks:0,antichainWidths:[],maskCases:0,rectangleChecks:0,strictCapacity:0,actualCutChecks:0,weightedChecks:0,subsetControls:0,rows:[]};
 const pc=x=>{let n=0;for(;x;x&=x-1)n++;return n};
 for(let n=1;n<=7;n++)for(let t=0;t<40;t++){
  let F=seq(rnd(4*n+1)).map(()=>seq(rnd(5)).map(()=> (rnd(2)?1:-1)*(1+rnd(n))));
  let models=seq(2**n).filter(x=>M.valid(F,BigInt(x))),a=K.solve(n,F,2000000,{skip:true}),b=K.solve(n,F,2000000,{skip:true,dominance:true});
  ck(a.status===b.status&&a.status!=="UNKNOWN"&&(a.status==="WITNESS")===!!models.length,"matched source");
  if(models.length){ck(M.valid(F,BigInt(b.witness)),"original witness");S.witnesses++}
  S.fixtures++;S.plainWork+=a.work;S.dominanceWork+=b.work;S.dominanceDrops+=b.stats.dominanceDrops;S.dominanceProbes+=b.stats.dominanceProbes;
  for(let cap of [1,8,64,256]){let z=K.solve(n,F,cap,{skip:true,dominance:true});ck(z.work<=cap,"paid cap");
   if(z.status==="UNKNOWN"){S.refusals++;if(models.length){
    ck(z.frontier.some(p=>models.some(x=>p.every(l=>Boolean(x>>(Math.abs(l)-1)&1)===(l>0)))),"refusal retained inhabited frontier");S.retainedChecks++}}
   else if(z.status==="WITNESS")ck(M.valid(F,BigInt(z.witness)),"bounded witness");
  }
 }
 // Every prefix has one different suffix model: identity-lift implication
 // cannot merge any distinct pair, although all-zero is an easy witness.
 for(let n=1;n<=6;n++){
  let F=seq(n).flatMap(i=>[[-(i+1),i+n+1],[i+1,-(i+n+1)]]);
  let A=seq(2**n).map(x=>Front.residual(F,seq(n).map(i=>(x>>i&1?1:-1)*(i+1)),()=>{}));
  for(let i=0;i<A.length;i++)for(let j=0;j<A.length;j++){ck(Front.weaker(A[i],A[j],()=>{})===(i===j),"identity antichain");S.antichainChecks++}
  ck(M.valid(F,0n),"easy bypass");S.antichainWidths.push({n,keys:A.length});
 }
 // Exact maximum size of a full-language rectangle through each edge,
 // by closing intersections of neighbourhoods. Swap to smaller row side.
 function capacities(N,L,mask){
  let full=(1<<N)-1;if(pc(mask)>N-pc(mask))mask^=full;
  let rows=new Map(),rights=[...new Set([...L].map(x=>x&~mask))],ix=new Map(rights.map((v,i)=>[v,i]));
  for(let x of L){let a=x&mask,b=x&~mask;rows.set(a,(rows.get(a)||0n)|(1n<<BigInt(ix.get(b))))}
  let intersections=new Set();
  for(let v of rows.values()){for(let q of [...intersections])if(q&v)intersections.add(q&v);intersections.add(v)}
  let caps=new Map([...L].map(x=>[x,0])),max=0;
  for(let Q of intersections){
   let A=[...rows].filter(([a,v])=>(v&Q)===Q),B=rights.filter((_,j)=>Q>>BigInt(j)&1n),size=A.length*B.length;max=Math.max(max,size);
   for(let [a] of A)for(let b of B){let x=a|b;ck(L.has(x),"full-language rectangle");caps.set(x,Math.max(caps.get(x),size));S.rectangleChecks++}
  }
  ck([...caps.values()].every(v=>v>0),"each low word covered");return {caps,max}
 }
 for(let n of [2,3])for(let s of [0,1,2]){
  let N=2**n,L=new Set(enumK.tables(n,s).D.keys()),mins=Infinity,maxs=0,strict=0;
  for(let mask=1;mask<(1<<N)-1;mask++){
   let z=capacities(N,L,mask);S.maskCases++;mins=Math.min(mins,z.max);maxs=Math.max(maxs,z.max);
   if(z.max<L.size){S.strictCapacity++;strict++}
  }
  S.rows.push({N,s,low:L.size,minMaxRectangle:mins,maxMaxRectangle:maxs,strictMasks:strict})
 }
 // Actual fixed-boundary donor receipt classes. Arbitrary positive integer
 // weights are a finite nonuniform input law after normalization.
 const all={read:()=>true,step:(q,v,x)=>x===2?[-1,v,0]:[0,v,1]};
 const pair={read:()=>true,step(q,v,x){if(q===0)return x===2?[-1,v,0]:[1+x,v,1];return x===q-1?[0,v,-1]:[-2,v,0]}};
 const parity={read:()=>true,step:(q,v,x)=>x===2?[q?-2:-1,v,0]:[q^x,v,q?1:-1]};
 for(let N of [4,6,8])for(let M0 of [all,pair,parity]){
  let T=24,runs=seq(2**N).map(x=>tape.run(M0,x,N,T)),L=new Set(seq(2**N).filter(x=>runs[x].accept)),cache=new Map();
  for(let c=0;c<T;c++){
   let groups=new Map();
   for(let x of L){let z=Cut.receipt(runs[x],c,N);if(!groups.has(z.side))groups.set(z.side,[]);groups.get(z.side).push({x,z,w:1+rnd(7)})}
   for(let g of groups.values()){
    let mask=g[0].z.mask;if(!cache.has(mask))cache.set(mask,capacities(N,L,mask));let cap=cache.get(mask).caps;
    let masses=new Map();for(let a of g)masses.set(a.z.key,(masses.get(a.z.key)||0)+a.w);
    for(let a of g){
     // Any matching receipt donor must be cross-compatible with a.
     let neighbours=g.filter(b=>L.has((a.x&mask)|(b.x&~mask))&&L.has((b.x&mask)|(a.x&~mask)));
     let W=neighbours.reduce((v,b)=>v+b.w,0),C=g.filter(b=>a.z.key===b.z.key).length;
     ck(masses.get(a.z.key)<=W&&C<=cap.get(a.x),"actual weighted mass / rectangle capacity");S.weightedChecks++;
     for(let b of g)if(a.z.key===b.z.key)ck(L.has((a.x&mask)|(b.x&~mask))&&L.has((b.x&mask)|(a.x&~mask)),"literal acceptance");
    }S.actualCutChecks++;
   }
  }
  // Strict subset is not the complete language: paired words on all-accept
  // have splices outside subset, not outside full acceptance.
  if(M0===all){let E=[...L].filter(x=>(x&1)===(x>>1&1)),a=E[0],b=E.find(x=>x&1);ck(!E.includes((a&1)|(b&~1))&&L.has((a&1)|(b&~1)),"full language control");S.subsetControls++}
 }
 ck(S.dominanceDrops>0&&S.strictCapacity>0&&S.subsetControls===3,"nontrivial controls");return S;
}
module.exports={campaign};
if(require.main===module){let M=require("./check_pnp_mixed_source_certificate_20261129.js"),Two=require("./check_pnp_section101_weak_backdoor_20261202.js")(M),G=require("./check_pnp_section103_gauge_autarky_20261202.js")(M,Two),S=require("./check_pnp_section94_weighted_sector_20261202.js");console.log(JSON.stringify(campaign(require("./check_pnp_section107_costed_or_frontier_20261202.js"),M,Two,G,S,require("./check_pnp_actual_tape_hyperfabric_20261130.js")(true),require("./check_pnp_mcsp_antichecker_reference_20261129.js"),require("./check_pnp_section108_same_law_cut_capacity_20261202.js")),null,2))}
