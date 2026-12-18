#!/usr/bin/env node
// Independent balanced-digit / CM2 / sparse-tape differential campaign.
function campaign(){
 const assert=(ok,m)=>{if(!ok)throw Error(m)};
 const eq=(a,b)=>a.length===b.length&&a.every((v,i)=>v===b[i]);
 function encode(n){const a=[];while(n){let r=n%3n;if(r===2n)r=-1n;a.push(Number(r));n=(n-r)/3n}return a}
 function value(a){let n=0n;for(let i=a.length-1;i>=0;i--)n=3n*n+BigInt(a[i]);return n}
 function carry(a){const b=a.slice();let i=0;while(i<b.length&&b[i]===1){b[i++]=-1}if(i===b.length)b.push(1);else b[i]++;return b}
 function borrow(a){if(!a.length)return [];const b=a.slice();let i=0;while(b[i]===-1)b[i++]=1;b[i]--;while(b.length&&b.at(-1)===0)b.pop();return b}
 const stats={counterRoundtrips:0,carryBorrow:0,bigBoundary:0,cm2Transitions:0,cm2HistorySteps:0,cm2TerminalOutputs:0,tmPrograms:0,tmTransitions:0,tmTerminalOutputs:0,tmTapeCellChecks:0,tmBlankExtensions:0};
 let a=[];for(let n=0n;n<=65536n;n++){assert(value(a)===n&&eq(a,encode(n)),"counter codec");stats.counterRoundtrips++;const b=carry(a);assert(value(b)===n+1n&&eq(borrow(b),a),"carry borrow");stats.carryBorrow++;a=b}
 for(let k=1;k<=256;k++){const x=(3n**BigInt(k)-1n)/2n;for(const n of [x-1n,x,x+1n,3n**BigInt(k),3n**BigInt(k)-1n]){const d=encode(n);assert(value(carry(d))===n+1n&&eq(borrow(carry(d)),d),"carry boundary");assert(value(borrow(d))===(n?n-1n:0n),"borrow boundary");stats.bigBoundary++}}
 function fetch(p,addr){let q=addr.slice();for(const row of p){if(q.length===0)return row;q=borrow(q)}return null}
 function cmCompile(p){return p.map((i,pc)=>{const q=encode(BigInt(pc+1));if(i[0]==="i")return [[i[1]===0?"a+":"b+",q]];return [[i[1]===0?"a-":"b-",encode(BigInt(i[2]))],[i[1]===0?"az":"bz",q]]})}
 function cmNative(p,s){const [pc,a,b]=s;for(const [op,q] of fetch(p,pc)||[]){if(op==="a+")return [q,carry(a),b];if(op==="b+")return [q,a,carry(b)];if(op==="a-"&&a.length)return [q,borrow(a),b];if(op==="b-"&&b.length)return [q,a,borrow(b)];if(op==="az"&&!a.length)return [q,a,b];if(op==="bz"&&!b.length)return [q,a,b]}return null}
 function cmRef(p,s){const [pc,a,b]=s;const i=p[Number(pc)];if(!i)return null;if(i[0]==="i")return [pc+1n,a+(i[1]===0?1n:0n),b+(i[1]===1?1n:0n)];if(i[1]===0)return a?[BigInt(i[2]),a-1n,b]:[pc+1n,a,b];return b?[BigInt(i[2]),a,b-1n]:[pc+1n,a,b]}
 function checkCM(n,r){assert(n===null?r===null:r!==null&&eq(n.map(value),r),"CM2 native mismatch")}
 const isa=[["i",0],["i",1]];for(let q=0;q<=3;q++)isa.push(["d",0,q],["d",1,q]);
 for(const i of isa)for(const j of isa)for(const k of isa){const p=[i,j,k],np=cmCompile(p);
 for(let pc=0;pc<=3;pc++)for(let x=0;x<=4;x++)for(let y=0;y<=4;y++){const s=[BigInt(pc),BigInt(x),BigInt(y)];checkCM(cmNative(np,s.map(encode)),cmRef(p,s));stats.cm2Transitions++}
 for(const seed of [[0n,0n,0n],[0n,2n,3n],[0n,3n**256n,0n]]){let r=seed,n=seed.map(encode);for(let t=0;t<24;t++){const rr=cmRef(p,r),nn=cmNative(np,n);checkCM(nn,rr);stats.cm2HistorySteps++;if(rr===null){checkCM(n,r);stats.cm2TerminalOutputs++;break}r=rr;n=nn}}
 }
 let rng=123456789;function random(n){rng=(Math.imul(rng,1664525)+1013904223)>>>0;return rng%n}
 function compileTM(p){return p.map(row=>row.map(t=>t&&[encode(BigInt(t[0])),t[1],t[2]]))}
 function tmNative(p,s){const tr=fetch(p,s.q)?.[s.a+1];if(!tr)return null;const [q,b,d]=tr;let {l,r,a}=s;if(d===-1){if(!l.length)stats.tmBlankExtensions++;return {q,l:l.slice(1),a:l[0]??0,r:[b,...r]}}if(d===1){if(!r.length)stats.tmBlankExtensions++;return {q,l:[b,...l],a:r[0]??0,r:r.slice(1)}}return {q,l,a:b,r}}
 function sparseStep(p,s){const a=s.cells.get(s.head)||0,t=p[s.q]?.[a+1];if(!t)return null;const [q,b,d]=t,cells=new Map(s.cells);if(b)cells.set(s.head,b);else cells.delete(s.head);return {q,head:s.head+d,cells}}
 function checkTM(n,r){assert(n===null?r===null:r!==null,"TM halt parity");if(!n)return;assert(value(n.q)===BigInt(r.q)&&n.a===(r.cells.get(r.head)||0),"TM control/head");const extent=Math.max(n.l.length,n.r.length,Math.abs(r.head)+64);for(let i=-extent;i<=extent;i++){const v=i===0?n.a:i<0?n.l[-i-1]??0:n.r[i-1]??0;assert(v===(r.cells.get(r.head+i)||0),"TM sparse cell");stats.tmTapeCellChecks++}for(const [pos,v] of r.cells){const i=pos-r.head;assert(v===(i===0?n.a:i<0?n.l[-i-1]??0:n.r[i-1]??0),"TM omitted cell")}}
 function runTM(p,word,limit){const np=compileTM(p);let n={q:[],l:[],a:word[0]??0,r:word.slice(1)},r={q:0,head:0,cells:new Map(word.flatMap((a,i)=>a?[[i,a]]:[]))};checkTM(n,r);for(let t=0;t<limit;t++){const nn=tmNative(np,n),rr=sparseStep(p,r);stats.tmTransitions++;checkTM(nn,rr);if(!rr){checkTM(n,r);stats.tmTerminalOutputs++;return {steps:t,final:r}}n=nn;r=rr}return {steps:limit,final:r}}
 for(let i=0;i<512;i++){const size=1+random(5),p=Array.from({length:size},()=>Array.from({length:3},()=>random(5)===0?null:[random(size+1),random(3)-1,random(3)-1]));stats.tmPrograms++;for(let w=0;w<27;w++){let x=w,word=[];for(let k=0;k<3;k++){word.push(x%3-1);x=Math.floor(x/3)}runTM(p,word,32)}}
 // Classical 2-state 2-symbol busy-beaver specimen; blank 0, mark +1.
 const bb=[[null,[1,1,1],[1,1,-1]],[null,[0,1,-1],[2,1,1]]];
 const outcome=runTM(bb,[],16);assert(outcome.steps===6&&outcome.final.cells.size===4,"busy beaver fixture");
 // One state, rightward forever with unbounded tape support.
 const loop=[[[0,1,1],[0,1,1],[0,1,1]]];const growing=runTM(loop,[],1024);assert(growing.final.cells.size===1024,"growth fixture");
 return {...stats,busyBeaverSteps:outcome.steps,busyBeaverMarks:outcome.final.cells.size,growingTapeSteps:growing.steps,growingTapeMarks:growing.final.cells.size}
}
console.log(JSON.stringify(campaign(),null,2));
