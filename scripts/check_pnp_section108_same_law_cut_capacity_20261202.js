// Section108: fixed physical boundary, adaptive input ownership and SAME-law
// rectangle/conditional-information capacity. Independent original tape replay.
// Exact integer logarithm comparisons; no floating tolerance in acceptance.
"use strict";
const ck=(b,m)=>{if(!b)throw Error(m)},seq=n=>Array.from({length:n},(_,i)=>i);
const inc=(m,k)=>m.set(k,(m.get(k)||0)+1);
const power=n=>BigInt(n)**BigInt(n);
const countProduct=m=>[...m.values()].reduce((a,b)=>a*power(b),1n);
const bitlen=n=>Math.max(1,Math.ceil(Math.log2(n)));
function receipt(run,c,N){
 const rows=run.rows,end=rows.at(-1),cross=[],mask=rows.slice(0,-1).reduce((v,u,i)=>{
  let w=rows[i+1];
  if((u[1]<=c)!==(w[1]<=c))cross.push(w);
  return u[1]<=c&&w[2]>u[2]?v|(1<<u[2]):v
 },0);
 // unread coordinates assigned to the right factor; they are free.
 return {mask,end,side:JSON.stringify([mask,end]),key:JSON.stringify([cross,end]),J:cross.length}
}
function cut(tape,M,N,T,c,E,runs,stats,full=true){
 let A=new Map(),Z=new Map(),ends=new Map(),cross=0;
 for(let x of E){
  let z=receipt(runs[x],c,N);cross+=z.J;inc(ends,JSON.stringify(z.end));
  if(!A.has(z.key))A.set(z.key,{z,L:new Set(),R:new Set(),words:[]});
  let a=A.get(z.key);ck(a.z.side===z.side,"mask from transcript");
  let l=x&z.mask,r=x&~z.mask;a.L.add(l);a.R.add(r);a.words.push(x);
  if(!Z.has(z.side))Z.set(z.side,{L:new Map(),R:new Map(),A:new Map(),words:[],J:0});
  let w=Z.get(z.side);inc(w.L,l);inc(w.R,r);inc(w.A,z.key);w.words.push({x,z});w.J+=z.J
 }
 let closure=new Set();
 for(let a of A.values()){
  for(let l of a.L)for(let r of a.R){let w=l|r,z=receipt(tape.run(M,w,N,T),c,N);
   ck(runs[w].accept&&z.key===a.z.key&&z.mask===a.z.mask,"literal cut replay");
   ck(!closure.has(w),"disjoint receipts");closure.add(w);stats.replays++}
  if(full)ck(a.words.length===a.L.size*a.R.size,"full acceptance rectangle");
 }
 if(full)ck(closure.size===E.length,"exact full closure");
 let num=1n,den=1n,recDen=1n,I=0,H=0,conflicts=0;
 // Each event row [t,h,p,q] can be encoded at these widths. q count is
 // measured on this finite machine inventory, not assumed uniform in N.
 let qs=new Set(runs.flatMap(r=>r.rows.map(z=>z[3]))),B=2*bitlen(T+1)+bitlen(N+1)+bitlen(qs.size);
 for(let w of Z.values()){
  let m=w.words.length,mp=power(m),ld=countProduct(w.L),rd=countProduct(w.R),ad=countProduct(w.A);
  // Conditional mutual information and receipt entropy, multiplied by m:
  // m I = log2(mp/(ld*rd)); m H = log2(mp/ad).
  ck(mp>=ld*rd,"mutual information nonnegative");
  if(full)ck(ld*rd>=ad,"rectangle MI <= receipt entropy");
  ck(mp<=ad*(1n<<BigInt(m+(B+1)*w.J)),"unary/row prefix-code bound");
  num*=mp;den*=ld*rd;recDen*=ad;
  I+=m*Math.log2(m)-[...w.L.values(),...w.R.values()].reduce((s,k)=>s+k*Math.log2(k),0);
  H+=m*Math.log2(m)-[...w.A.values()].reduce((s,k)=>s+k*Math.log2(k),0);
  for(let a of w.words)for(let b of w.words){
   let mix=(a.x&a.z.mask)|(b.x&~a.z.mask);
   if(!runs[mix].accept){ck(a.z.key!==b.z.key,"incompatible pair must differ");conflicts++}
  }
  stats.fibres++;
 }
 if(full)ck(den>=recDen,"aggregate conditional MI");
 const endNum=countProduct(ends);
 // Ownership is itself derived from the paid crossing transcript. Charge
 // H(mask|end) as well as I(left;right|mask,end), conditioning only on
 // the common terminal row, not on an uncharged adaptive partition.
 ck(endNum>=num,"mask entropy");
 ck(endNum<=recDen*(1n<<BigInt(E.length+(B+1)*cross)),"end-conditioned prefix-code");
 let maskH=([ ...ends.values()].reduce((a,m)=>a+m*Math.log2(m),0)-[...Z.values()].reduce((a,w)=>a+w.words.length*Math.log2(w.words.length),0))/(E.length||1);
 ck(num<=recDen*(1n<<BigInt(E.length+(B+1)*cross)),"aggregate prefix-code");
 stats.conflicts+=conflicts;
 return {num,endNum,den,recDen,cross,B,maskH,I:E.length?I/E.length:0,H:E.length?H/E.length:0,closure:closure.size}
}
function trie(N,L){
 let base=1<<N;return {read:()=>true,step(q,v,x){
  if(q>=base)return [x===2&&L.has(q-base)?-1:-2,v,0];
  if(x===2)return [-2,v,0];
  let k=q||1,p=Math.floor(Math.log2(k)),j=k-(1<<p);
  return [(1<<(p+1))+j+(x<<p),v,0]
 }}
}
function campaign(tape,enumerator){
 let stats={machines:0,cutChecks:0,fibres:0,replays:0,conflicts:0,positive:0,adaptivePositive:0,commonLawChecks:0,correctMCSP:0,negative:0,rows:[]};
 const all={read:()=>true,step:(q,v,x)=>x===2?[-1,v,0]:[0,v,1]};
 const copy={read:()=>true,step:(q,v,x)=>x===2?[-1,v,0]:[0,x,1]};
 const pair={read:()=>true,step(q,v,x){
  if(q===0)return x===2?[-1,v,0]:[1+x,v,1];
  return x===q-1?[0,v,-1]:[-2,v,0]
 }};
 const adaptive={read:()=>true,step(q,v,x){
  if(q===0)return x===2?[-1,v,0]:[1+x,v,x];
  return x===2?[-2,v,0]:[0,v,q===2?-1:0]
 }};
 const parity={read:()=>true,step:(q,v,x)=>x===2?[q?-2:-1,v,0]:[q^x,v,q?1:-1]};
 let seed=108369,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/2**32*n)};
 for(let N of [4,6,8]){
  let T=24,Ms=[["all",all],["copy",copy],["pair",pair],["adaptive",adaptive],["parity",parity]];
  if(N!==6)for(let s of [0,1,2])Ms.push(["mcsp"+s,trie(N,new Set(enumerator.tables(Math.log2(N),s).D.keys()))]);
  for(let k=0;k<8;k++){let q=4,R=seq(q).map(()=>!!rnd(2)),D=seq(q).map(()=>seq(3).map(()=>seq(3).map(()=>[rnd(q+2)-2,rnd(3),rnd(3)-1])));Ms.push(["random"+k,{read:s=>R[s],step:(s,v,x)=>D[s][v][x]}])}
  for(let [name,M] of Ms){
   let runs=seq(2**N).map(x=>tape.run(M,x,N,T)),E=seq(2**N).filter(x=>runs[x].accept);
   if(name.startsWith("mcsp")){let L=enumerator.tables(Math.log2(N),Number(name.slice(4))).D;ck(E.length===L.size&&E.every(x=>L.has(x)),"complete language");stats.correctMCSP++}
   if(!E.length)continue;
   let n=1n,d=1n,cross=0,cap=0,totalI=0,totalH=0,totalMask=0;
   for(let c=0;c<T;c++){
    let z=cut(tape,M,N,T,c,E,runs,stats);n*=z.endNum;d*=z.den;cross+=z.cross;cap+=E.length+(z.B+1)*z.cross;totalI+=z.I;totalH+=z.H;totalMask+=z.maskH;stats.adaptivePositive+=+(z.endNum>z.num);
    stats.cutChecks++;stats.positive+=+(z.num>z.den);
   }
   let time=E.reduce((s,x)=>s+runs[x].rows.length-1,0);
   ck(cross<=time,"same-run crossing charge");for(let x of E)ck(seq(T).reduce((a,c)=>a+receipt(runs[x],c,N).J,0)<=runs[x].rows.length-1,"pointwise crossing budget");
   ck(n<=d*(1n<<BigInt(cap)),"same law entropy budget");
   stats.commonLawChecks++;stats.machines++;
   if(name==="pair"){ck(Math.abs(totalI-N/2)<1e-9,"pair control");stats.rows.push({N,name,accept:E.length,I:totalI,H:totalH,averageCross:cross/E.length,averageTime:time/E.length})}
   if(name==="adaptive"){ck(Math.abs(totalMask-N/2)<1e-9,"adaptive mask demand");stats.rows.push({N,name,accept:E.length,I:totalI,maskH:totalMask,averageCross:cross/E.length,averageTime:time/E.length})}
   if(name.startsWith("mcsp"))ck(n===d,"one-owner correct control");
   // A proper selected accepting ensemble need not be rectangle-closed.
   // All-accept, pair-repeated words: use a cut splitting the first pair.
   if(name==="all"){
    let P=E.filter(x=>(x&1)===((x>>1)&1)),z=cut(tape,M,N,T,0,P,runs,stats,false);
    ck(z.closure>P.length&&z.num>z.den&&z.recDen===z.num,"subset MI not a full-language lower bound");stats.negative++;
   }
  }
 }
 ck(stats.positive>0&&stats.adaptivePositive>0&&stats.negative===3&&stats.correctMCSP===6,"controls");
 return stats
}
module.exports={campaign,receipt,cut};
if(require.main===module)console.log(JSON.stringify(campaign(require("./check_pnp_actual_tape_hyperfabric_20261130.js")(true),require("./check_pnp_mcsp_antichecker_reference_20261129.js")),null,2));
