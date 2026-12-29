'use strict';
// Johl Brown / DASHI, agent-assisted. Original source only; no generator labels.
const {defectGlue:glue}=require('./check_pnp_defect_carrier_glue_20261214.js');
const Bidi=require('./check_pnp_bidi_partition_synthesis_20261214.js');
const Zs=[[414,44,330,359,385,91,482,516,348,161,151,33,130,335,41,337,264,118,520,77,503,149,250,528,326,366,426,343,159,413,298,560,489,507,67,291,139,465,572,504,146,17,338,448,546,545,52,203,60,157,347,525,3,532,177,235,276,460,40,485,514,163,551,450],[2,18,20,30,41,49,56,68,74,90,93,96,112,143,146,148,159,199,209,219,221,228,232,235,239,240,249,254,255,264,268,270,290,316,341,358,360,368,374,384,387,402,406,423,443,455,459,460,467,470,473,496,497,522,530,543,546,549,556,557,563,568,571,486]];
function acquire(n,C,Z0,seed,moves=18000){
 let rnd=k=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%k};
 const post=Array.from({length:n},()=>[]);C.forEach((a,j)=>a.forEach(r=>post[r].push(j)));
 const pools=[[],[],[],[]],seen=new Set();let Ebest=Infinity,evals=0,first=[null,null,null,null],witness=null,moveCount=0;
 let Z,selected,cnt,tabu,E;
 function init(base){Z=base.slice();selected=new Uint8Array(C.length);cnt=new Int16Array(n);tabu=new Int32Array(C.length);for(let j of Z){selected[j]=1;for(let r of C[j])cnt[r]++}E=cnt.filter(v=>!v).length}
 function retain(step){Ebest=Math.min(Ebest,E);if(E>3)return;if(first[E]===null)first[E]=step;if(E===0){witness=Z.slice();return}let a=Z.slice().sort((a,b)=>a-b),key=a.join(",");if(seen.has(key))return;seen.add(key);let p=pools[E];if(p.length<40)p.push(a);else{let b=new Set(a),min=Math.min(...p.map(x=>x.filter(j=>!b.has(j)).length));if(min>=4)p[rnd(p.length)]=a}}
 for(let step=0;step<moves;step++){
   if(step%3000===0){let base=Z0.slice();if(step){let used=new Set(base);for(let k=0;k<8;k++){let i=rnd(base.length),j;do{j=rnd(C.length)}while(used.has(j));used.delete(base[i]);used.add(j);base[i]=j}}init(base)}
   retain(step);if(witness)break;let holes=[];for(let r=0;r<n;r++)if(!cnt[r])holes.push(r);let h=holes[rnd(holes.length)],best=1e9,out=-1,inn=-1,ties=0;
   for(let b of post[h])if(!selected[b])for(let i=0;i<Z.length;i++){
     evals++;let a=Z[i],delta=0;for(let r of C[a])if(cnt[r]===1&&!C[b].includes(r))delta++;for(let r of C[b])if(cnt[r]===0)delta--;
     if(tabu[b]>step&&E+delta>=Ebest)continue;
     if(delta<best){best=delta;out=i;inn=b;ties=1}else if(delta===best&&rnd(++ties)===0){out=i;inn=b}
   }
   if(out<0){tabu.fill(0);continue}
   let a=Z[out];for(let r of C[a])cnt[r]--;for(let r of C[inn])cnt[r]++;Z[out]=inn;selected[a]=0;selected[inn]=1;tabu[a]=step+5+rnd(12);E+=best;moveCount++;
 }
 return {pools,seen:seen.size,Ebest,evals,first,witness,moveCount};
}
function portfolio(n,C,acq,cap=25000000){
 let pool=acq.pools.flat(),all=[],work=0,queries=0,missing=0,unknown=0,counts={},witness=null,chosenPair=null;let masks=pool.map(Z=>{let m=0n;for(let j of Z)for(let r of C[j])m|=1n<<BigInt(r);return m}),full=(1n<<BigInt(n))-1n;
 for(let i=0;i<pool.length;i++)for(let j=i+1;j<pool.length;j++){
   let es=[n-C.length,n-C.length];let miss=full^(masks[i]|masks[j]);if(miss){missing++;continue}
   let b=new Set(pool[i]),dist=pool[j].filter(k=>!b.has(k)).length;all.push({i,j,dist})
 }
 all.sort((a,b)=>b.dist-a.dist||a.i-b.i||a.j-b.j);
 for(let a of all){if(work>=cap)break;let z=glue(n,C,[pool[a.i],pool[a.j]],[],cap-work);work+=z.work;queries++;let key=z.defects.join("+");counts[key]??={queries:0,work:0,refused:0,unknown:0};counts[key].queries++;counts[key].work+=z.work;if(z.status==="WITNESS"){witness=z.chosen;chosenPair=[pool[a.i],pool[a.j]];break}if(z.status==="UNKNOWN"){unknown++;counts[key].unknown++;break}counts[key].refused++}
 return {pool:pool.length,pairs:pool.length*(pool.length-1)/2,missing,compatibleSupport:all.length,queries,work,unknown,counts,witness,chosenPair,mostDistant:all[0]?.dist??0}
}
function actual(){const results=[];Bidi.wideCampaign({},0,(n,C,_,opt)=>{if(n===192&&C.length===576&&opt.seed<=370){let a=acquire(n,C,Zs[opt.seed-369],opt.seed),p=portfolio(n,C,a);results.push({seed:opt.seed,acq:{pools:a.pools.map(p=>p.length),seen:a.seen,Ebest:a.Ebest,evals:a.evals,first:a.first,moveCount:a.moveCount,witness:a.witness},portfolio:p,pools:a.pools})}return {}});return results}
module.exports={acquire,portfolio,actual};if(require.main===module)console.log(JSON.stringify(actual()));
