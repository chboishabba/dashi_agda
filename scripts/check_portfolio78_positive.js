'use strict';
// Johl Brown / DASHI, ChatGPT-assisted. Replays compact #1548 positive boundary exports.
// Usage: node check_portfolio78_positive.js /absolute/path/to/specialist/checkout
// Use specialist head 4fcc96f19e6f7dba0279dda5ccc72617d42cb6ba.
const path=require('path'),root=path.resolve(process.argv[2]||'.'),G=require(path.join(root,'scripts/check_pnp_bidi_partition_synthesis_20261214.js'));
let sources={};G.wideCampaign({},0,(n,C,_,o)=>{if(n===192&&C.length===576&&o.seed<=370)sources[o.seed]=C;return {}});
const ck=(x,s)=>{if(!x)throw Error(s)};
let results=[];
for(const seed of [369,370]){
 const pack=require(path.join(root,'scripts/receipts/pnp_bidi_positive_boundary_'+seed+'_row_global_compact_20261214.json')),C=sources[seed],m=C.length;
 let hash=2166136261;for(let a of C)for(let r of a)hash=Math.imul(hash^r,16777619)>>>0;ck(hash===pack.fingerprint,'fingerprint');
 const bit=j=>1n<<BigInt(j),posts=Array(192).fill(0n),conf=C.map(()=>0n);
 for(let j=0;j<m;j++)for(let r of C[j])posts[r]|=bit(j);
 for(let j=0;j<m;j++){for(let r of C[j])conf[j]|=posts[r];conf[j]&=~bit(j)}
 const mask=a=>a.reduce((z,j)=>z|bit(j),0n),D=[];
 for(const node of pack.nodes){let r=node[0],E=posts[r],seen=0n;ck(node.length%2===1&&E!==undefined,'node');
 for(let i=1;i<node.length;i+=2){let j=node[i],d=D[node[i+1]],b=bit(j);ck(d!==undefined&&(posts[r]&b)&&(E&b)&&!(seen&b)&&!(d&b),'proof');seen|=b;E=(E&~b)|(d&~conf[j]);}D.push(E)}
 let rows=[];
 for(const z of pack.roots){let E=D[z.proofId];ck(E===mask(z.exterior)&&new Set(z.exterior).size===z.exterior.length,'root');
 let lits=z.plus.map(j=>({type:"+",j,cover:conf[j]&E})).concat(z.minus.map(j=>({type:"-",j,cover:bit(j)&E})));
 const union=a=>a.reduce((v,x)=>v|x.cover,0n);ck(union(lits)===E,'initial');
 let before=lits.length,keep=lits.slice();
 let trials=[lits.slice(),lits.slice().reverse(),lits.slice().sort((a,b)=>Number(a.type==="+")-Number(b.type==="+")),lits.slice().sort((a,b)=>Number(a.type==="-")-Number(b.type==="-"))];
 for(let trial of trials){let cur=trial.slice();for(let x of trial){let next=cur.filter(y=>y!==x);if(union(next)===E)cur=next;}if(cur.length<keep.length)keep=cur;}
 ck(union(keep)===E&&!keep.some(x=>union(keep.filter(y=>y!==x))===E),'minimal');
 rows.push({index:z.index,before,after:keep.length,plus:keep.filter(x=>x.type==="+").map(x=>x.j),minus:keep.filter(x=>x.type==="-").map(x=>x.j),proofId:z.proofId});
 }
 results.push({seed,nodes:D.length,roots:rows.length,before:rows.reduce((s,x)=>s+x.before,0),after:rows.reduce((s,x)=>s+x.after,0),improved:rows.filter(x=>x.after<x.before).length,rows});
}
console.log(JSON.stringify(results,null,2));
