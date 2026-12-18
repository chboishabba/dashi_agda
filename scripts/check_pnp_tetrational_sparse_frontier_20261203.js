// Actual optional Section107 branch with original M.valid and shared meter.
const ck=(x,m)=>{if(!x)throw Error(m||"check")};
module.exports=function(K,M){
 let P=K(M,null,null,null),stats={sources:0,inhabited:0,sparseExits:0,baselineWork:0,sparseWork:0,lowCapRefusals:0,certifiedBounds:0};
 let seed=369111;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 for(let n=1;n<=7;n++){
  let cases=[[],[[]],[[1,-1,1]],[[1]],[[1],[-1]]];
  for(let j=0;j<50;j++)cases.push(Array.from({length:rnd(9)},()=>Array.from({length:rnd(n+3)},()=> (rnd(2)?1:-1)*(1+rnd(n)))));
  cases.push([Array.from({length:n},(_,i)=>i+1)]);
  for(const F of cases){
   const sat=Array.from({length:2**n},(_,i)=>i).some(i=>M.valid(F,BigInt(i)));
   const p=P.solve(n,F,1000000,{skip:true}),z=P.solve(n,F,1000000,{skip:true,sparseLimit:128});
   ck((p.status==="WITNESS")===sat&&(z.status==="WITNESS")===sat&&p.status!=="UNKNOWN"&&z.status!=="UNKNOWN","matched");
   if(sat){ck(M.valid(F,BigInt(z.witness)),"original");stats.inhabited++}
   let bound=K.sparseBound(F,n,128,()=>{});
   if(bound!==null){let bad=Array.from({length:2**n},(_,i)=>i).filter(i=>!M.valid(F,BigInt(i))).length;ck(bad<=bound&&bound<2**n,"bound");stats.certifiedBounds++}
   let q=P.solve(n,F,12,{skip:true,sparseLimit:128});ck(q.work<=12,"cap");if(q.status==="UNKNOWN"){stats.lowCapRefusals++;ck(q.frontier.length>0,"retained")}else if(q.status==="WITNESS")ck(M.valid(F,BigInt(q.witness)),"small witness");
   stats.sources++;stats.sparseExits+=z.stats.exits.sparse||0;stats.baselineWork+=p.work;stats.sparseWork+=z.work;
  }
 }
 // A one-clause wide source falsified only by all-zero. This activates
 // sparse candidate scanning without any tower materialisation.
 const n=256,F=[Array.from({length:n},(_,i)=>i+1)];
 let z=P.solve(n,F,100000,{skip:true,sparseLimit:4});ck(z.status==="WITNESS"&&z.stats.exits.sparse===1&&M.valid(F,BigInt(z.witness)),"large sparse");
 return {...stats,large:{n,status:z.status,work:z.work,witness:z.witness},scope:"actual Section107 skip-donor modes; declared logical meter, not native bit clock"};
};
if(require.main===module)console.log(JSON.stringify(module.exports(require("./check_pnp_section107_costed_or_frontier_20261202.js"),require("./check_pnp_mixed_source_certificate_20261129.js")),null,2));
