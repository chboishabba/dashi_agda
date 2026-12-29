'use strict';
// Johl Brown / DASHI, ChatGPT assisted. Existing physical transition slices; Blaze generation-bound receipts and exact drain inspiration. No SAT or arbitrary run claim.
function owner(initial,rows,q,d){
 // Finite one-state slice of immutable original ordered table. Coordinates
 // and clocks are binary BigInts. No input-take or state-changing row admitted.
 const ck=(b,m)=>{if(!b)throw Error(m)},nat=x=>typeof x==="bigint"&&x>=0n;
 ck(typeof q==="string"&&[-1,1].includes(d),"control");let table=new Map();
 for(let [s,u,w,v,take] of rows){ck(typeof s==="string"&&typeof u==="string"&&typeof w==="string"&&[-1,0,1].includes(v)&&typeof take==="boolean"&&!table.has(s),"row");table.set(s,Object.freeze({u,w,v,take}))}
 const normalize=xs=>{let out=[];for(let [n,s] of xs){ck(nat(n)&&n>0n&&table.has(s),"run");let a=out.at(-1);if(a&&a[1]===s)a[0]+=n;else out.push([n,s])}return out};
 let tape=normalize(initial),epoch=0n,issued=new WeakMap(),extent=tape.reduce((s,x)=>s+x[0],0n);ck(extent>0n,"extent");
 const admitted=s=>{let r=table.get(s);return r.u===q&&r.v===d&&!r.take};
 const min=(a,b)=>a<b?a:b;
 function plan(h,cap,lo,hi){
  ck([h,cap,lo,hi].every(nat)&&lo<=h&&h<=hi&&hi<extent,"bounds");
  let lim=min(cap,d===1?hi-h:h-lo),remaining=lim,k=0n,p=0n,parts=[];
  for(let [n,s] of tape){parts.push([p,p+n,s]);p+=n}
  let seq=d===1?parts:parts.slice().reverse();
  for(let [a,b,s] of seq){if(!remaining)break;let x=h+BigInt(d)*k;if(x<a||x>=b)continue;if(!admitted(s))break;let j=min(remaining,d===1?b-x:x-a+1n);k+=j;remaining-=j}
  return {h,cap,lo,hi,k,epoch};
 }
 function apply(r,k){
  let end=r.h+BigInt(d)*k,L=d===1?r.h:end+1n,U=d===1?end:r.h+1n,p=0n,out=[];
  for(let [n,s] of tape){let b=p+n,a=L>p?L:p,c=U<b?U:b;
   if(k===0n||a>=c)out.push([n,s]);else{if(p<a)out.push([a-p,s]);out.push([c-a,table.get(s).w]);if(c<b)out.push([b-c,s])}p=b}
  return {q,h:end,clock:k,runs:normalize(out),epoch};
 }
 function issue(h,cap,lo=0n,hi=extent-1n){
  let r=plan(h,cap,lo,hi),token=Object.freeze({...r,q,d});issued.set(token,r);return token
 }
 function reopen(token,k){
  let r=issued.get(token);if(!r||r.epoch!==epoch||!nat(k)||k>r.k)return null;
  return apply(r,k)
 }
 function commit(token,k){let x=reopen(token,k);if(!x||k===0n)return null;tape=x.runs;epoch++;return {...x,epoch,runs:x.runs.map(r=>r.slice())}}
 return {issue,reopen,commit,snapshot:()=>({epoch,runs:tape.map(r=>r.slice())})};
}
function campaign(P,R,A){
 const ck=(b,m)=>{if(!b)throw Error(m)},eq=(a,b)=>JSON.stringify(a,(_,v)=>typeof v==="bigint"?String(v):v)===JSON.stringify(b,(_,v)=>typeof v==="bigint"?String(v):v);
 const encode=xs=>{let o=[];for(let s of xs){if(o.at(-1)?.[1]===s)o.at(-1)[0]++;else o.push([1n,s])}return o};
 const decode=xs=>xs.flatMap(([n,s])=>Array(Number(n)).fill(s));
 let controls=0,prefixes=0,refusals=0,overwrites=0,seed=122369,huge=[];
 const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
 const K=P.retirement(),F={entry:"stub",controlStates:["stub"],delta(q,s){return ["DONE",s,0]}};
 const Local=R.local(F,["H"],["filler","Q/inc","Q/incEnd","G","A","u","e","o"],0),M=A.compile(Local,{symbolic:true});
 let raw=["_","G","A","u","e","o","Q/right","Q/inc","Q/source","filler"];
 const retire={q:"clear",d:1,alphabet:raw,delta:s=>[...K.delta("clear",s),false]};
 const home={q:"home",d:-1,alphabet:raw,delta:s=>[...K.delta("home",s),false]};
 const aq=JSON.stringify(["abortClear",-2]),abortAlphabet=M.symbols.filter(s=>["_","D:W/end","D:G","D:e","D:Q/inc","R","L"].includes(s[2])).map(s=>JSON.stringify(s));
 const abort={q:aq,d:-1,alphabet:abortAlphabet,delta:s=>{let z=M.dispatch(JSON.parse(aq),JSON.parse(s),0);return [JSON.stringify(z[0]),JSON.stringify(z[1]),z[2],z[3]]}};
 for(let B of [retire,home,abort]){
  let alphabet=B.alphabet,rows=alphabet.map(s=>[s,...B.delta(s)]),table=new Map(rows.map(([s,...z])=>[s,z]));
  for(let t=0;t<400;t++){let cells=Array.from({length:1+rnd(64)},()=>alphabet[rnd(alphabet.length)]),n=cells.length,h=rnd(n),cap=rnd(2*n+1),lo=rnd(h+1),hi=h+rnd(n-h),U=owner(encode(cells),rows,B.q,B.d),C=U.issue(BigInt(h),BigInt(cap),BigInt(lo),BigInt(hi));
   let work=cells.slice(),at=h,k=0,points=[{h,runs:encode(work)}];while(k<cap&&at+B.d>=lo&&at+B.d<=hi){let [q,w,d,take]=table.get(work[at]);if(q!==B.q||d!==B.d||take)break;if(w!==work[at])overwrites++;work[at]=w;at+=d;k++;points.push({h:at,runs:encode(work)})}
   ck(C.k===BigInt(k),"maximal prefix");
   for(let i=0;i<=k;i++){let x=U.reopen(C,BigInt(i));ck(x.h===BigInt(points[i].h)&&eq(x.runs,points[i].runs)&&x.clock===BigInt(i),"literal prefix");prefixes++}
   ck(U.reopen({...C},0n)===null&&U.reopen(C,BigInt(k+1))===null,"forgery or overshoot");refusals+=2;
   let V=owner(encode(cells),rows,B.q,B.d);ck(V.reopen(C,0n)===null,"foreign owner");refusals++;
   if(k){let i=1+rnd(k),x=U.commit(C,BigInt(i));ck(eq(x.runs,points[i].runs)&&U.reopen(C,0n)===null,"commit/stale");refusals++;x.runs[0][1]="tamper";ck(eq(U.snapshot().runs,points[i].runs),"no alias")}
   controls++
  }
 }
 let rows=retire.alphabet.map(s=>[s,...retire.delta(s)]);
 for(let bits of [32,64,128,256,1024,4096]){let N=1n<<BigInt(bits),U=owner([[1n,"Q/inc"],[N,"G"],[N,"e"],[1n,"Q/right"]],rows,"clear",1),C=U.issue(1n,2n*N+1n),x=U.reopen(C,N+7n),y=U.commit(C,C.k);ck(C.k===2n*N&&x.h===N+8n&&eq(x.runs,[[1n,"Q/inc"],[N+7n,"_"],[N-7n,"e"],[1n,"Q/right"]])&&eq(y.runs,[[1n,"Q/inc"],[2n*N,"_"],[1n,"Q/right"]]),"wide exact");huge.push({bits,clockBits:C.k.toString(2).length,inputRuns:4,outputRuns:y.runs.length})}
 return {controls,prefixes,refusals,overwrites,huge};
}
module.exports={owner,campaign};
if(require.main===module)console.log(JSON.stringify(campaign(...["check_pnp_physical_archive_publish_bridge.js","check_pnp_physical_archive_recurrent_bridge.js","check_pnp_terminal_archive_compiler.js"].map(n=>require('./'+n))),null,2));
