"use strict";
function actual(E,G,rec,inventory=null){
 let C;G.wideCampaign({},0,(n,c,_,o)=>{if(n===192&&c.length===576&&o.seed===370)C=c;return {}});
 if(!C)throw Error("source");let h=2166136261;for(const c of C)for(const v of c)h=Math.imul(h^v,16777619)>>>0;if(h!==2953556593)throw Error("fingerprint");
 const {L:X,R}=rec.result;
 if(inventory&&(inventory.seed!==370||inventory.fingerprint!==h||JSON.stringify(inventory.incumbent)!==JSON.stringify(X)))throw Error("checkpoint identity");
 const a=E.solve(C,192,X,R,{depth:64,nodes:12000,mode:"exact",seed:369,preferR:true,scan:8,inventory:inventory?.proofs});
 const v=E.replay(C,192,X,a);
 const proof= a.proofs.slice(0,512);
 const prefix={seed:370,fingerprint:h,incumbent:X,status:"UNKNOWN",result:{kind:"unknown"},proofs:proof,T:{depth:64}};
 const p=E.replay(C,192,X,prefix);
 return {a,v,prefix,p};
}
module.exports={actual};
if(require.main===module){const fs=require("fs");const a=actual(require("./check_pnp_bidi_persistent_exchange_20261215.js"),require("./check_pnp_bidi_partition_synthesis_20261214.js"),require("./receipts/pnp_bidi_complementary_63_edges_20261214.json"),process.argv[2]?JSON.parse(fs.readFileSync(process.argv[2],"utf8")):null);console.log(JSON.stringify({status:a.a.status,T:a.a.T,replay:a.v,prefix:a.p}));if(process.argv[3])fs.writeFileSync(process.argv[3],JSON.stringify({seed:a.prefix.seed,fingerprint:a.prefix.fingerprint,incumbent:a.prefix.incumbent,...a.a}));}
