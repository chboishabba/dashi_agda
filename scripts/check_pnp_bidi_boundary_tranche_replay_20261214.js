'use strict';
// Johl Brown / DASHI; ChatGPT-assisted.
// Independent original-incidence replay of the boundary-fan tranche.
// No search, no planted cover labels, no C1/C2 promotion.
const W=require("./check_pnp_bidi_watched_requirements_20261214.js");
const F=require("./check_pnp_bidi_boundary_fan_20261214.js");
const D=require("./check_pnp_bidi_partial_demand_20261214.js");
const G0=require("./check_pnp_bidi_partition_synthesis_20261214.js");
const ck=(v,s)=>{if(!v)throw Error(s)},bit=j=>1n<<BigInt(j),ids=x=>{let a=[];for(;x;x&=x-1n)a.push((x&-x).toString(2).length-1);return a};
const read=p=>require("./"+p.replace(/^scripts\//,""));
const receipt=p=>read("scripts/receipts/"+p+"_20261214.json");
function replay(){
 let s;G0.wideCampaign({},0,(n,C,_,o)=>{if(n===192&&C.length===576&&o.seed===370)s={n,C};return {}});
 ck(s,"source");let hash=2166136261;for(let a of s.C)for(let r of a)hash=Math.imul(hash^r,16777619)>>>0;ck(hash===2953556593,"source fingerprint");
 let G=W.geometry(s.n,s.C),P=W.base(G),T={sourceFingerprint:hash,children:0,proofNodes:0,incidenceChecks:0,parents:[],partialDomains:[]};
 const ret=receipt("pnp_collective_retained_escape").results,prior=receipt("pnp_bidi_signed_original_core").results,states=W.statesFor(370,ret,prior);
 let pack="scripts/receipts/pnp_bidi_positive_boundary_370_row_global_compact_20261214.json";
 W.importPack(G,P,pack,read(pack));
 let manifest=receipt("pnp_bidi_collective_producer_370_compact").results[0];
 for(let z of manifest.results){if(!z.compact)continue;let rows=[];for(let ch of z.compact.chunks)rows.push(...read(ch.path));W.importChunks(G,P,z,rows)}
 let q171=receipt("pnp_collective_producer_370_q171_varint").result,q172=receipt("pnp_collective_producer_370_q172_varint").result;
 W.importVarint(G,P,q171,"round2:171:");W.importVarint(G,P,q172,"round3:172:");
 ck(W.verify(G,P,states.find(s=>s.index===172),{...q172,proof:W.decodeVarint(q172.compact)}),"q172 proof");
 const first=receipt("pnp_bidi_boundary_fan_actual"),second=receipt("pnp_bidi_partial_demand_actual"),last=receipt("pnp_bidi_final_three_payments");
 function equalSet(a,b){return a.length===b.length&&G.cols(a)===G.cols(b)}
 for(let a of first.states){let st=states.find(s=>s.index===a.index);ck(st&&equalSet(st.pins,a.pins)&&equalSet(st.bank,a.bank),"original state replay")}
 function consume(z,ref,expected){
  let st=states.find(s=>s.index===z.index),a=D.partial(G,P,st,z,ref);
  if(expected){ck(equalSet(a.exterior,expected.exterior),"partial exterior");if(expected.remaining)ck(equalSet(a.remaining,expected.remaining),"partial domain")}
  T.children+=a.T.children;T.proofNodes+=a.T.proofNodes;T.incidenceChecks+=a.T.incidenceChecks;T.partialDomains.push({ref,remaining:a.remaining});return a;
 }
 W.dedup(P);
 for(let z of first.results){let p=second.partials.find(a=>a.index===z.index);ck(p,"partial receipt");consume(z,p.ref,p)}
 for(let z of second.results){let ref=z.status==="CORE"?z.ref:"partial2:"+z.index,a=consume(z,ref,z.status==="CORE"?z:null);if(z.status==="CORE"){ck(!a.remaining.length,"parent blocked");T.parents.push(z.index)}}
 let st=states.find(s=>s.index===175),{X,V,A}=G.carrier(st),base=P.D.get(last.partial.base);
 ck(typeof base==="bigint"&&!(base&X),"unpaid last base");
 let independent=new Set(ids(base));
 for(let b of last.partial.branches){let H=P.D.get(b.ref);ck(typeof H==="bigint"&&!(H&bit(b.j))&&independent.has(b.j),"last pivot");let child={...st,pins:st.pins.concat(b.j)};ck(!(H&G.carrier(child).V),"last child");independent.delete(b.j);
  for(let h of ids(H)){T.incidenceChecks++;if(!G.C[h].some(r=>G.C[b.j].includes(r)))independent.add(h)}}
 let E=W.add(G,P,last.partial.ref,last.partial.base,last.partial.branches);ck(E===G.cols([...independent])&&equalSet(ids(E),last.partial.exterior)&&equalSet(ids(E&A),last.partial.domain),"last partial");
 let a=consume(last.result,last.residual.ref,last.residual);ck(equalSet(a.remaining,[89,353]),"final two-payment domain");T.final={index:175,remaining:a.remaining,ref:a.ref,exterior:a.exterior};T.status="PASS";return T
}
module.exports={replay};if(require.main===module)console.log(JSON.stringify(replay()));
