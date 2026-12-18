"use strict";
// Reproduce actual original seed-370 witness and all three forward traces.
// Usage: node scripts/check_pnp_bidi_original64_native_20261215.js
// No CI, no installed solver, no generator phase audit; local g++ and Node.
const fs=require("node:fs"),os=require("node:os"),path=require("node:path"),cp=require("node:child_process");
const G=require("./check_pnp_bidi_partition_synthesis_20261214.js"),P=require("./check_pnp_bidi_exact_phase_demand_20261215.js"),E=require("./check_pnp_bidi_signed_component_exchange_20261215.js").engine(P);
const near=require("./receipts/pnp_bidi_original_near_anchors_20261215.json"),{L,R}=require("./receipts/pnp_bidi_complementary_63_edges_20261214.json").result;
let C;G.wideCampaign({},0,(n,c,_,o)=>{if(n===192&&c.length===576&&o.seed===370)C=c;return {};});
let h=2166136261;for(const c of C)for(const v of c)h=Math.imul(h^v,16777619)>>>0;if(h!==2953556593)throw Error("source fingerprint");
const input="192 576\n"+C.map(c=>c.join(" ")).join("\n")+"\n",dir=fs.mkdtempSync(path.join(os.tmpdir(),"pnp-original64-"));
try{
 const exe=path.join(dir,"dlx"),src=path.join(__dirname,"check_pnp_bidi_original64_dlx_20261215.cpp");
 cp.execFileSync("g++",["-O3","-std=c++17",src,"-o",exe],{timeout:90000});
 const q=JSON.parse(cp.execFileSync(exe,["369","10000","1000000000"],{input,encoding:"utf8",timeout:15000}));
 if(q.status!=="WITNESS"){console.log(JSON.stringify({seed:370,fingerprint:h,...q,status:"UNKNOWN",nativeStatus:q.status}));process.exitCode=1;}
 else{
  const W=q.W,count=Array(192).fill(0);
  if(W.length!==64||new Set(W).size!==64||W.some(j=>!Number.isInteger(j)||j<0||j>=C.length))throw Error("original witness ids");
  for(const j of W)for(const r of C[j])count[r]++;if(!count.every(c=>c===1))throw Error("original row counts");
  const traces=[["two-defect",near.runs[0].anchor],["left",L],["right",R]].map(([name,Y])=>{const t=E.witnessTrace(C,192,Y,W);return {name,T:t.T,replay:E.replayWitnessTrace(C,192,Y,W,t)};});
  console.log(JSON.stringify({seed:370,fingerprint:h,...q,traces}));
 }
}finally{fs.rmSync(dir,{recursive:true,force:true});}
