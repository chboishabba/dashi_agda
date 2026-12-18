'use strict';
// Selected original cohort: bounded proof-producing closure, not a P-time claim.
const P=require('./check_pnp_palette_language_20261208.js'),M=require('./check_pnp_mixed_source_certificate_20261129.js'),H=require('./pnp_renamable_horn_20261208.js'),A=require('./pnp_palette_anchor_proof_20261208.js'),T=require('./check_pnp_second_anchor_20261208.js');
function campaign(){
const c={witness:0,empty:0,unknown:0,proofs:0,steps:0,words:0,nodes:0,malformed:0,capRefused:0,reasons:{}};
const canon=x=>{const a=[];return x.map(v=>{let i=a.indexOf(v);if(i<0){i=a.length;a.push(v)}return i}).join("")};
const baseline=T.campaign({...P,paletteAcquire(n,F,caps,M,O){let x=P.paletteAcquire(n,F,caps,M,O);if(caps.secondAnchor!==false&&x.status==="UNKNOWN"){let y=P.paletteAcquire(n,F,{...caps,affineResidual:true,anchorProof:true,affineResidualProof:true,branchNodes:10000},M,O);c[y.status.toLowerCase()]++;
if(y.status==="WITNESS"&&!F.every(f=>f.allow.some(v=>canon(v)===canon(f.scope.map(i=>y.colour[i])))))throw Error("original witness");
if(y.status==="EMPTY"){
const v=p=>A.verify(n,F,p,P.compilePalette,M,new M.Work(3e7),()=>{});
if(!y.anchorProof||!v(y.anchorProof))throw Error("replay");
c.proofs++;c.steps+=y.anchorProof.steps.length;c.words+=y.anchorProof.L;c.nodes+=y.anchorProof.nodes;
for(const alter of [p=>p.steps.pop(),p=>p.steps.at(-1).hints=[99999999],p=>p.second.push(p.second[0])]){
let p=JSON.parse(JSON.stringify(y.anchorProof));alter(p);if(v(p))throw Error("malformed receipt accepted");c.malformed++}
let z=P.paletteAcquire(n,F,{...caps,affineResidual:true,anchorProof:true,affineResidualProof:true,branchNodes:1},M,O);if(z.status!=="UNKNOWN")throw Error("node cap");c.capRefused++;
}
if(y.status==="UNKNOWN")c.reasons[y.reason]=(c.reasons[y.reason]||0)+1}return x}},M,H);
return {baseline,c}
}
module.exports={campaign};if(require.main===module)console.log(JSON.stringify(campaign()));
