'use strict';
// Reuse the exact original 418-case cohort, only reopen UNKNOWN after two pins.
const P=require('./check_pnp_palette_language_20261208.js'),M=require('./check_pnp_mixed_source_certificate_20261129.js'),H=require('./pnp_renamable_horn_20261208.js'),T=require('./check_pnp_second_anchor_20261208.js');
function campaign(){let c={calls:0,witness:0,empty:0,unknown:0,work:0};
 const canon=x=>{const a=[];return x.map(v=>{let i=a.indexOf(v);if(i<0){i=a.length;a.push(v)}return i}).join("")};
 const wrap={...P,paletteAcquire(n,F,caps,M,O){const z=P.paletteAcquire(n,F,caps,M,O);if(caps.secondAnchor!==false&&z.status==="UNKNOWN"){const a=P.paletteAcquire(n,F,{...caps,affineResidual:true},M,O);c.calls++;c.work+=a.work;c[a.status==="WITNESS"?"witness":a.status==="EMPTY"?"empty":"unknown"]++;if(a.status==="WITNESS"){if(!a.affineResidual||!F.every(f=>f.allow.some(v=>canon(v)===canon(f.scope.map(i=>a.colour[i])))))throw Error("original replay")}}return z}};
 const baseline=T.campaign(wrap,M,H);return {baseline,c}
}
module.exports={campaign};if(require.main===module)console.log(JSON.stringify(campaign()));
