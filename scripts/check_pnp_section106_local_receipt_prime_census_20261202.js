// Section106: exact local chronological receipt closure and prime-power model counts.
// No universal clock or solver claim. Reuses actual Section65 tape.
"use strict";
const ck=(x,m)=>{if(!x)throw Error(m)},seq=n=>Array.from({length:n},(_,i)=>i);
function comparator(r,a,offset=0){
 a=BigInt(a);ck(a>=0n&&a<(1n<<BigInt(r)),"threshold");
 const bits=seq(r).map(i=>Number(a>>BigInt(r-1-i)&1n));
 let prefix=[],clauses=[];
 for(let i=0;i<r;i++){let v=offset+i+1;if(!bits[i])clauses.push([...prefix,-v]);prefix.push(bits[i]?-v:v)}
 clauses.push(prefix);return clauses;
}
const sat=(F,x)=>F.every(c=>c.some(l=>Boolean(x[Math.abs(l)-1])===(l>0)));
function primes(D){let ps=[];for(let p=2;ps.length<D;p++){if(ps.every(q=>q*q>p||p%q))ps.push(p)}return ps}
function trace(tape,M,N,T,x,l,live=false){
 let writes=[];const z=tape.run({read:M.read,step(q,v,i){let a=M.step(q,v,i);writes.push(a[1]);return a}},i=>Number(x>>BigInt(i)&1n),N,T);
 if(!z.accept||z.rows.at(-1)[2]!==N)return null;
 let V=Array(T+1).fill(2),snap=[V.slice()];
 for(let t=0;t<writes.length;t++){V[z.rows[t][1]]=writes[t];snap.push(V.slice())}
 let cut=[0];for(let i=l;i<=N;i+=l){let t=z.rows.findIndex(q=>q[2]===i);ck(t>=0,"cut");cut.push(t)}
 let receipt=[],blocks=[];
 let reads=[], written=[], demand=[];
 if(live){
  const sorted=S=>[...S].sort((a,b)=>a-b);
  function footprint(a,b){let R=new Set(),W=new Set();for(let t=a;t<b;t++){let h=z.rows[t][1];if(!W.has(h))R.add(h);W.add(h)}return {R:sorted(R),W:sorted(W)}}
  let tail=footprint(cut.at(-1),writes.length);demand[cut.length-1]=tail.R;
  for(let i=cut.length-2;i>=0;i--){let {R,W}=footprint(cut[i],cut[i+1]);reads[i]=R;written[i]=W;demand[i]=sorted(new Set([...R,...demand[i+1].filter(h=>!W.includes(h))]));}
 }
 for(let i=0;i<cut.length-1;i++){
  let a=cut[i],b=cut[i+1],h=z.rows[a][1],dt=b-a,lo=Math.max(0,h-dt),hi=Math.min(T,h+dt);
  ck(z.rows.slice(a,b+1).every(q=>q[1]>=lo&&q[1]<=hi),"window span");
  if(live){let R=reads[i],W=written[i],L=demand[i],next=demand[i+1],out=next.filter(h=>W.includes(h));receipt.push(JSON.stringify([z.rows[a],z.rows[b],R,W,L,next,R.map(h=>snap[a][h]),out.map(h=>snap[b][h])]));}
  else receipt.push(JSON.stringify([z.rows[a],z.rows[b],lo,hi,snap[a].slice(lo,hi+1),snap[b].slice(lo,hi+1)]));
  blocks.push(Number(x>>BigInt(i*l)&((1n<<BigInt(l))-1n)));
 }
 return {receipt,blocks,key:JSON.stringify(receipt)};
}
function closure(tape,M,N,T,l,ensemble,live=false){
 const d=N/l;ck(Number.isInteger(d),"block length");
 const A=ensemble.map(x=>trace(tape,M,N,T,x,l,live)).filter(Boolean);
 const local=seq(d).map(()=>new Map()),global=new Map();
 for(let z of A){global.set(z.key,z);for(let i=0;i<d;i++){let m=local[i],r=z.receipt[i];if(!m.has(r))m.set(r,new Set());m.get(r).add(z.blocks[i])}}
 let count=0n,seen=new Set(),products=0,expanded=0;
 for(let [key,z] of global){let product=1n,words=[0n];for(let i=0;i<d;i++){
  let a=[...local[i].get(z.receipt[i])];product*=BigInt(a.length);
  words=words.flatMap(w=>a.map(v=>w|(BigInt(v)<<BigInt(i*l))));
 }
 ck(BigInt(words.length)===product,"product");count+=product;products++;
 for(let w of words){let k=String(w);ck(!seen.has(k),"cross-vector overlap");seen.add(k);
  let q=trace(tape,M,N,T,w,l,live);ck(q&&q.key===key,"original receipt reopens");expanded++;
 }}
 ck(count===BigInt(seen.size),"disjoint sum");
 let accepted=0;for(let w=0;w<2**N;w++)if(tape.run(M,w,N,T).accept)accepted++;
 ck(count<=BigInt(accepted),"capacity");return {donors:A.length,products,expanded,accepted,strict:expanded>A.length};
}
function campaign(tape){
 let comparatorChecks=0,tagChecks=0,markerChecks=0,anchorChecks=0,cohorts=0,donors=0,products=0,expanded=0,strict=0;
 for(let r=1;r<=8;r++)for(let a=1;a<2**r;a++){
  let F=comparator(r,a),count=0;
  for(let x=0;x<2**r;x++){let bits=seq(r).map(i=>x>>(r-1-i)&1),v=sat(F,bits);ck(v===(x<a),"comparator");count+=+v;comparatorChecks++}
  ck(count===a&&sat(F,Array(r).fill(0)),"count/zero");tagChecks++;
 }
 const P=primes(32);
 for(let n=1;n<=8;n++){let seen=new Set();
  for(let p of P){let a=BigInt(p)**BigInt(n+1),r=a.toString(2).length,F=comparator(r,a,n);
   for(let t=1;t<=2**n;t++){let c=String(BigInt(t)*a);ck(!seen.has(c),"marker collision");seen.add(c);markerChecks++}
   for(let x of [0,2**n-1,Math.floor(2**n/3)]){let bits=seq(n).map(i=>x>>i&1),pins=bits.map((v,i)=>[v?i+1:-(i+1)]);
    let G=[...pins,...F],guess=seq(n+r).map(i=>G.some(c=>c.length===1&&c[0]===i+1));ck(sat(G,guess),"partial pin anchor");anchorChecks++}
  }
 }
 const all={read:()=>true,step:(q,v,x)=>x===2?[-1,v,0]:[0,v,1]};
 const parity={read:()=>true,step:(q,v,x)=>x===2?[q===0?-1:-2,v,0]:[q^x,v,q?1:-1]};
 const copy={read:()=>true,step:(q,v,x)=>x===2?[-1,v,0]:[0,x,1]};
 let liveExpanded=0,liveStrict=0,liveGreater=0,fullGreater=0,copyControls=[];
 let seed=106369,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 for(let N of [4,6,8]){let T=32,Ms=[all,parity,copy];
  for(let k=0;k<16;k++){let q=4,R=seq(q).map(()=>!!rnd(2)),D=seq(q).map(()=>seq(3).map(()=>seq(3).map(()=>[rnd(q+2)-2,rnd(3),rnd(3)-1])));Ms.push({read:s=>R[s],step:(s,v,x)=>D[s][v][x]})}
  for(let M of Ms)for(let l of [1,2])for(let mode of [0,1,2]){
   let A=seq(2**N).map(BigInt).filter(w=>mode===0||mode===1&&seq(N/l).every(i=>(w>>BigInt(i*l)&((1n<<BigInt(l))-1n))===(w&((1n<<BigInt(l))-1n)))||mode===2&&rnd(3)===0);
   let z=closure(tape,M,N,T,l,A),v=closure(tape,M,N,T,l,A,true);liveExpanded+=v.expanded;liveStrict+=+v.strict;liveGreater+=+(v.expanded>z.expanded);fullGreater+=+(z.expanded>v.expanded);if(M===copy&&mode===1){ck(z.expanded===2**l&&v.expanded===2**N,"dead write removal");copyControls.push({N,l,full:z.expanded,live:v.expanded})}cohorts++;donors+=z.donors;products+=z.products;expanded+=z.expanded;strict+=+z.strict;
  }
 }
 ck(strict>0,"strict splice control");return {comparatorChecks,tagChecks,markerChecks,anchorChecks,cohorts,donors,products,expanded,strict,liveExpanded,liveStrict,liveGreater,fullGreater,copyControls};
}
module.exports={campaign,comparator,closure};
if(require.main===module)console.log(JSON.stringify(campaign(require("./check_pnp_actual_tape_hyperfabric_20261130.js")(true)),null,2));
