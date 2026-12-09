// Section60 exact prefix receiver and independent bit-parallel circuit reference.
function hybridCampaign(K,kernelOnly){
"use strict";
const seq=n=>Array.from({length:n},(_,i)=>i),bit=i=>1n<<BigInt(i),mod=x=>(x%6+6)%6,ck=(x,m="check")=>{if(!x)throw Error(m)};
class Refusal extends Error{}
class Budget{constructor(cap){ck(Number.isSafeInteger(cap)&&cap>=0);this.cap=cap;this.left=cap}pay(n){if(!Number.isSafeInteger(n)||n<0||n>this.left)throw new Refusal();this.left-=n}}
const poptab=seq(16).map(x=>x.toString(2).replace(/0/g,"").length);
function schedule(n,G,B){let remaining=new Set(seq(n)),sets=G.map(g=>new Set(g.lits.map(l=>Math.abs(l)-1))),done=new Set(),order=[],peak=0;
while(remaining.size){let best=null,score=Infinity;
for(let v of remaining){let cost=0;for(let i=0;i<G.length;i++){let s=sets[i];B.pay(1+s.size);let a=0,b=0;for(let u of s){if(done.has(u)||u===v)a++;else b++}if(a&&b)cost+=G[i].op==="mod6"?Math.log2(6):1}if(cost<score){score=cost;best=v}}
order.push(best);remaining.delete(best);done.add(best);peak=Math.max(peak,score)}
return {order,peakLog2:peak}}
function batch(n,variables,B){let k=variables.length;if(k>18)throw new Refusal();let N=2**k,W=Math.ceil(N/64);B.pay(1+W*(k+1));let all=(1n<<BigInt(N))-1n,masks=new Map();
for(let j=0;j<k;j++){let stride=2**j,m=(1n<<BigInt(stride))-1n;m<<=BigInt(stride);for(let len=2*stride;len<N;len*=2){B.pay(W);m|=m<<BigInt(len)}masks.set(variables[j],m)}
function count(v){B.pay(W*16);let c=0;for(let a of v.toString(16))c+=poptab[parseInt(a,16)];return BigInt(c)}
function first(v){if(!v)return null;B.pay(W);let a=(v&-v).toString(2).length-1,x=0n;for(let j=0;j<k;j++)if(a>>j&1)x|=bit(variables[j]);return x}
function residues(inputs,base=0){let H=seq(6).map(i=>i===base?all:0n);for(let v of inputs){B.pay(18*W);let z=all^v;H=seq(6).map(r=>(H[r]&z)|(H[mod(r-1)]&v))}return H}
function gate(op,inputs,base=0){B.pay(1+W);if(op==="mod6")return residues(inputs,base)[0];if(op==="not"){ck(inputs.length===1);return all^inputs[0]}if(op==="xor"){B.pay(W*inputs.length);return inputs.reduce((a,b)=>a^b,0n)}ck(op==="and"||op==="or");B.pay(W*inputs.length);return inputs.reduce((a,b)=>op==="and"?a&b:a|b,op==="and"?all:0n)}
return {all,masks,W,count,first,residues,gate}}
function hybrid(n,G,cap,mode="greedy",maxStates=128,desired=Math.max(0,n-10)){
let B=new Budget(cap),stage="order",prefix=null,cache=new Map(),stats={suffixCalls:0,cacheHits:0,cacheMisses:0};
try{
let order=mode==="greedy"?schedule(n,G,B).order:seq(n);
stage="prefix";prefix=K.solve(n,G,order,Math.min(B.left,2000000),desired,maxStates);B.pay(prefix.work);
if(prefix.status==="EXACT")return {...prefix,work:cap-B.left,stage:"frontier"};
if(prefix.status!=="PREFIX")throw new Refusal();
let remain=order.slice(prefix.cut),left=new Set(order.slice(0,prefix.cut)),E=batch(n,remain,B),H=seq(6).map(()=>0n),wit=seq(6).map(()=>null);
let expected=prefix.states.reduce((s,q)=>s+q.h.reduce((a,b)=>a+b,0n),0n);ck(expected===bit(prefix.cut),"prefix mass");
let info=G.map((g,i)=>({i,op:g.op,pre:g.lits.filter(l=>left.has(Math.abs(l)-1)),suf:g.lits.filter(l=>!left.has(Math.abs(l)-1))}));
let literal=l=>{let m=E.masks.get(Math.abs(l)-1);ck(m!==undefined);return l>0?m:E.all^m};
stage="suffix";
for(let q of prefix.states){
let r0=q.w.findIndex(x=>x!==null),x=q.w[r0],outputs=[],offset=0,key=[];
ck(r0>=0);
for(let g of info){B.pay(1+g.pre.length+g.suf.length);let t=g.pre.reduce((s,l)=>s+Number(Boolean(x&bit(Math.abs(l)-1))===(l>0)),0);
let a=g.op==="mod6"?t%6:g.op==="and"?Number(t===g.pre.length):Number(t>0);
if(!g.suf.length){offset+=g.op==="mod6"?Number(a===0):a;continue}
if(g.pre.length)key.push(a);
let k=g.i+":"+a,v=cache.get(k);
if(v===undefined){B.pay(E.W);v=g.op==="and"&&!a?0n:g.op==="or"&&a?E.all:E.gate(g.op,g.suf.map(literal),g.op==="mod6"?a:0);cache.set(k,v);stats.cacheMisses++}else stats.cacheHits++;
outputs.push(v)}
ck(mod(offset)===r0&&key.join("")===q.key,"original prefix replay");
let masks=E.residues(outputs),h=masks.map(E.count),w=masks.map(E.first);stats.suffixCalls++;
ck(h.reduce((a,b)=>a+b,0n)===bit(remain.length),"suffix mass");
for(let r=0;r<6;r++)for(let j=0;j<6;j++){B.pay(1);let k=mod(r+j);H[k]+=q.h[r]*h[j];if(q.w[r]!==null&&w[j]!==null&&wit[k]===null)wit[k]=q.w[r]|w[j]}
}
stage="replay";ck(H.reduce((a,b)=>a+b,0n)===bit(n),"total");
for(let r=0;r<6;r++)if(wit[r]!==null){B.pay(1+G.reduce((a,g)=>a+g.lits.length,0));ck(H[r]>0n&&K.orig(n,G,wit[r])===r,"witness")}else ck(H[r]===0n);
return {status:"EXACT",hist:H.map(String),witness:wit.map(x=>x===null?null:String(x)),cut:prefix.cut,prefixStates:prefix.states.length,prefixPeak:prefix.peak,suffixBits:remain.length,work:cap-B.left,...stats};
}catch(e){if(e instanceof Refusal)return {status:"UNKNOWN",stage,cut:prefix?.cut,work:cap-B.left,...stats};throw e}}
function reference(n,C,cap,chunk=Math.min(n,12)){
let B=new Budget(cap);try{ck(n>=1&&chunk>=0&&chunk<=n);let k=n-chunk;if(k>30)throw new Refusal();let count=0n,witness=null;let V=seq(chunk).map(i=>k+i),E=batch(n,V,B);
for(let p=0;p<2**k;p++){let values=[],x=BigInt(p);B.pay(1+n+C.length);let read=w=>{ck(w[0]==="i"||w[0]==="g");if(w[0]==="g"){ck(w[1]>=0&&w[1]<values.length);return values[w[1]]}ck(w[1]>=0&&w[1]<n);return w[1]<k?(x&bit(w[1])?E.all:0n):E.masks.get(w[1])};
for(let g of C){let z=g.op==="const"?(g.value?E.all:0n):E.gate(g.op,g.in.map(read));values.push(z)}
let z=values.at(-1),c=E.count(z);count+=c;if(c&&witness===null)witness=x|E.first(z)}
return {status:"EXACT",count:String(count),witness:witness===null?null:String(witness),work:cap-B.left};
}catch(e){if(e instanceof Refusal)return {status:"UNKNOWN",work:cap-B.left};throw e}}
function asDAG(G){let C=[],emit=(op,input)=>{let i=C.length;C.push({op,in:input});return ["g",i]};let out=G.map(g=>emit(g.op,g.lits.map(l=>l>0?["i",l-1]:emit("not",[["i",-l-1]]))));emit("mod6",out);return C}
function direct(n,C,x){let a=[],read=w=>w[0]==="i"?Number(x>>BigInt(w[1])&1n):a[w[1]];for(let g of C){let z=g.op==="const"?g.value:0,b=(g.in||[]).map(read);a.push(g.op==="const"?z:g.op==="and"?Number(b.every(Boolean)):g.op==="or"?Number(b.some(Boolean)):g.op==="not"?1-b[0]:g.op==="xor"?b.reduce((s,v)=>s^v,0):Number(b.reduce((s,v)=>s+v,0)%6===0))}return a.at(-1)}
if(kernelOnly)return {hybrid,reference,schedule,asDAG,direct};
let seed=6001;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n}
let S={small:0,channels:0,points:0,dag:0,dagPoints:0,large:[],dense:[],refusals:0};
for(let i=0;i<96;i++){let n=2+rnd(8),G=seq(rnd(2*n+1)).map(()=>({op:["and","or","mod6"][rnd(3)],lits:seq(rnd(10)).map(()=> (rnd(2)?1:-1)*(1+rnd(n)))})),H=seq(6).map(()=>0n);for(let x=0n;x<bit(n);x++){H[K.orig(n,G,x)]++;S.points++}
let a=hybrid(n,G,20000000,"greedy",8,Math.floor(n/2)),b=reference(n,asDAG(G),20000000,Math.min(n,5));ck(a.status==="EXACT"&&b.status==="EXACT"&&a.hist.join()===H.map(String).join()&&b.count===String(H[0]),"small");S.small++;S.channels+=6}
for(let i=0;i<48;i++){let n=3+rnd(6),C=[],pool=seq(n).map(j=>["i",j]);for(let d=0;d<3;d++){let L=[];for(let j=0;j<4;j++){let op=["and","or","mod6","xor","not"][rnd(5)],g={op,in:seq(op==="not"?1:rnd(6)).map(()=>pool[rnd(pool.length)])};L.push(["g",C.length]);C.push(g)}pool=[...pool,...L]}let r=reference(n,C,20000000,Math.min(n,5)),c=0;for(let x=0n;x<bit(n);x++){c+=direct(n,C,x);S.dagPoints++}ck(r.status==="EXACT"&&r.count===String(c)&&(!c||direct(n,C,BigInt(r.witness))===1),"DAG");S.dag++}
for(let n of [32,64,128]){let G=seq(n-1).map(i=>({op:["and","or","mod6"][i%3],lits:[i+1,-(i+2),i+1]}));let r=hybrid(n,G,30000000,"greedy",128,n-8),a=K.solve(n,G,seq(n),10000000);ck(r.status==="EXACT"&&r.hist.join()===a.hist.join(),"chain");S.large.push({n,...r})}
for(let n of [12,16,20,24]){let G=seq(2*n).map(()=>{let V=new Set();while(V.size<Math.floor(n/2))V.add(1+rnd(n));return {op:"mod6",lits:[...V].map(v=>rnd(2)?v:-v)}}),r=hybrid(n,G,100000000,"greedy",128,n-8),a=K.solve(n,G,seq(n),1000000),b=reference(n,asDAG(G),100000000,Math.min(n,12));if(r.status==="EXACT"&&b.status==="EXACT")ck(r.hist[0]===b.count,"dense");if(a.status==="EXACT"&&r.status==="EXACT")ck(a.hist.join()===r.hist.join());S.dense.push({n,hybrid:r,frontier:a.status,reference:b});if(r.status==="UNKNOWN")S.refusals++}
ck(hybrid(2,[],0).status==="UNKNOWN");S.refusals++;
return {status:"PASS",stats:S,scope:"exact bounded prefix + bit-parallel suffix, not Beigel–Tarui reduction or published asymptotic speedup; all modeled work"};
}
if(require.main===module)console.log(JSON.stringify(hybridCampaign(require('./check_pnp_mod6_signed_aggregate_20261129.js')),null,2));
module.exports=hybridCampaign(require('./check_pnp_mod6_signed_aggregate_20261129.js'),true);
