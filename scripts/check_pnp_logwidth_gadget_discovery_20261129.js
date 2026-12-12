// Section56 source-only gadget discovery and explicit compositional resolution macro.
function campaign(K,B){
"use strict";
const ck=(v,m="check")=>{if(!v)throw Error(m)},seq=n=>Array.from({length:n},(_,i)=>i),norm=c=>[...new Set(c)].sort((a,b)=>a-b),key=c=>norm(c).join(","),scope=c=>[...new Set(c.map(Math.abs))].sort((a,b)=>a-b),g=(kind,a)=>kind==="xor2"?((a^(a>>1))&1):((a&1)*((a>>2)&1))^(((a>>1)&1)*((a>>3)&1)),arity=kind=>kind==="xor2"?2:4,patterns=(kind,b)=>seq(1<<arity(kind)).filter(a=>g(kind,a)===b);
class Refusal extends Error{}
class Work{constructor(cap){this.left=cap;this.cap=cap}pay(v){if(!Number.isSafeInteger(v)||v<0||v>this.left)throw new Refusal();this.left-=v}}
function groups(n,F,W){
W.pay(1+n+F.reduce((s,c)=>s+1+c.length,0));let D=new Map();
for(let c0 of F){ck(c0.every(l=>Number.isSafeInteger(l)&&l&&Math.abs(l)<=n),"source");let c=norm(c0),v=scope(c);if(v.length!==c.length)return null;let k=v.join(",");if(!D.has(k))D.set(k,{v,C:new Map()});D.get(k).C.set(key(c),c)}return [...D.values()]
}
function discover(n,F,kind,cap){
let W=new Work(cap),stage="partition";try{
let G=groups(n,F,W),k=arity(kind);if(!G||G.some(z=>z.v.length%k))return {status:"RESIDUAL",stage,work:cap-W.left};
let I=new Map();for(let [i,z] of G.entries())for(let v of z.v){if(!I.has(v))I.set(v,[]);I.get(v).push(i)}
let M=new Map();for(let [v,a] of I){let s=a.join(",");if(!M.has(s))M.set(s,[]);M.get(s).push(v)}
let blocks=[...M.values()].map(b=>b.sort((a,b)=>a-b));if(blocks.some(b=>b.length!==k))return {status:"RESIDUAL",stage,work:cap-W.left,profileSizes:blocks.map(b=>b.length)};
let owner=new Map();for(let [i,b] of blocks.entries())for(let v of b)owner.set(v,i);
let gs=G.map(z=>({ ...z,ids:[...new Set(z.v.map(v=>owner.get(v)))].sort((a,b)=>a-b),rows:[...z.C.values()].map(c=>new Set(c.filter(l=>l<0).map(Math.abs)))}));
stage="orientation";let choices=[];
for(let i=0;i<blocks.length;i++){let b=blocks[i],opts=kind==="xor2"?[b]:[b,[b[0],b[2],b[1],b[3]],[b[0],b[1],b[3],b[2]]];
let good=opts.filter(p=>gs.every(z=>{if(!z.ids.includes(i))return true;let A=new Set();for(let r of z.rows){W.pay(k+1);A.add(p.reduce((a,v,j)=>a+(r.has(v)?1<<j:0),0))}return [0,1].every(t=>{let Q=patterns(kind,t);return Q.every(a=>A.has(a))||Q.every(a=>!A.has(a))})}));
if(!good.length)return {status:"RESIDUAL",stage,work:cap-W.left};choices.push(good)}
stage="coverage";function coverage(){let F0=[];
for(let z of gs){let counts=new Map();for(let r of z.rows){W.pay(1+k*z.ids.length);let t=z.ids.map(i=>g(kind,blocks[i].reduce((a,v,j)=>a+(r.has(v)?1<<j:0),0)));let s=t.join("");counts.set(s,(counts.get(s)||0)+1)}
for(let [s,c] of counts){let need=[...s].reduce((p,b)=>p*patterns(kind,+b).length,1);if(need!==c)return null;F0.push(z.ids.map((i,j)=>s[j]==="0"?i+1:-(i+1)))}}
return F0}
let attempts=0;
function search(i){W.pay(1);if(i===blocks.length){attempts++;return coverage()}for(let b of choices[i]){blocks[i]=b;let a=search(i+1);if(a)return a}return null}
let F0=search(0);return F0?{status:"DECODED",blocks,F0,attempts,work:cap-W.left,free:n-I.size}:{status:"RESIDUAL",stage,attempts,work:cap-W.left}
}catch(e){if(e instanceof Refusal)return {status:"UNKNOWN",stage,work:cap-W.left};throw e}}
function auto(n,F,cap){
let used=0,tries=[];
for(let kind of ["xor2","ip2"]){let q=discover(n,F,kind,cap-used);used+=q.work;tries.push([kind,q.status,q.work]);if(q.status==="DECODED")return {...q,kind,work:used,tries};if(q.status==="UNKNOWN")return {...q,work:used,tries}}
return {status:"RESIDUAL",work:used,tries}}
function lift(F0,kind,n){let k=arity(kind),blocks=seq(n).map(i=>seq(k).map(j=>i*k+j+1)),F=[];for(let c of F0){let C=[[]];for(let l of c)C=C.flatMap(a=>patterns(kind,Number(l<0)).map(x=>[...a,...blocks[Math.abs(l)-1].map((v,j)=>x>>j&1?-v:v)]));F.push(...C)}return {n:n*k,F,blocks}}
function reopen(q,kind,x){let y=0n;for(let [i,b] of q.blocks.entries()){let a=patterns(kind,Number(x>>BigInt(i)&1n))[0];for(let [j,v] of b.entries())if(a>>j&1)y|=1n<<BigInt(v-1)}return y}
function exactTransport(n,F,q,kind,cap,oneOnly=false){
let W=new Work(cap),D=new Map(),L=[],V=[],k=arity(kind),n0=q.blocks.length;
try{
function put(c,rule){c=norm(c);W.pay(1+c.length);let s=key(c);if(D.has(s))return D.get(s);let i=L.length;D.set(s,i);L.push({c,rule});V.push(c);return i}
for(let [i,c] of F.entries())put(c,{src:i});
for(let [i,b] of q.blocks.entries())for(let a=0;a<1<<k;a++)put([...b.map((v,j)=>a>>j&1?-v:v),g(kind,a)?n+i+1:-(n+i+1)],{def:i,a});
let out=[];
for(let c of (oneOnly?q.F0.slice(0,1):q.F0)){
let G=c.map(l=>Math.sign(l)*(n+Math.abs(l))),ids=c.map(l=>Math.abs(l)-1),coords=ids.flatMap(i=>q.blocks[i]);
let count=2**coords.length;if(!Number.isSafeInteger(count)||count>W.left)throw new Refusal();
function walk(j,A,mask){
if(j===coords.length){let wrong=-1;for(let t=0;t<ids.length;t++){let a=(mask>>(k*t))&((1<<k)-1),b=g(kind,a);if(b===Number(c[t]>0)){wrong=t;break}}
let premise;if(wrong<0)premise=D.get(key(A));else{let i=ids[wrong],a=(mask>>(k*wrong))&((1<<k)-1);premise=D.get(key([...q.blocks[i].map((v,j)=>a>>j&1?-v:v),g(kind,a)?n+i+1:-(n+i+1)]))}
ck(premise!==undefined,"coverage");return put([...A,...G],{weak:premise})}
let v=coords[j],a=walk(j+1,[...A,v],mask),b=walk(j+1,[...A,-v],mask+2**j);return put([...A,...G],{res:[a,b,v]})}
ck(coords.length<31,"fixture width");out.push(walk(0,[],0))}
for(let [i,z] of L.entries()){
let c=z.c,r=z.rule;W.pay(1+c.length);
if(r.src!==undefined)ck(key(c)===key(F[r.src]));
else if(r.def!==undefined){let b=q.blocks[r.def],a=r.a;ck(key(c)===key([...b.map((v,j)=>a>>j&1?-v:v),g(kind,a)?n+r.def+1:-(n+r.def+1)]))}
else if(r.weak!==undefined)ck(r.weak<i&&V[r.weak].every(l=>c.includes(l)),"weak");
else {let [a,b,v]=r.res;ck(a<i&&b<i&&V[a].includes(v)&&V[b].includes(-v)&&key(c)===key([...V[a].filter(l=>l!==v),...V[b].filter(l=>l!==-v)]),"res")}}
ck(out.every((i,j)=>key(V[i])===key(q.F0[j].map(l=>Math.sign(l)*(n+Math.abs(l))))));
return {status:"VERIFIED",lines:L.length,outputs:out.length,work:cap-W.left,...(oneOnly?{}:{V,out})}
}catch(e){if(e instanceof Refusal)return {status:"UNKNOWN",work:cap-W.left};throw e}}
let seed=5601,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n},R={cases:[],renamed:0,exact:0,negative:0,composed:0};
for(let n of [8,16,32,48])for(let planted of [false,true]){
let w=Math.ceil(Math.log2(n)/2),m=Math.round(n*(w===2?1.4:4.26)),F0=[],x=seq(n).map(()=>rnd(2));for(let j=0;j<m;j++){let V=new Set();while(V.size<w)V.add(1+rnd(n));let c=[...V].map(v=>rnd(2)?v:-v);if(planted&&!c.some(l=>x[Math.abs(l)-1]===Number(l>0)))c[0]=-c[0];F0.push(c)}
let base=K.solve(n,F0,3000000);
for(let kind of ["xor2","ip2"]){
let z=lift(F0,kind,n),F=z.F,perm=seq(z.n).map(i=>i+1);for(let i=z.n-1;i>0;i--){let j=rnd(i+1);[perm[i],perm[j]]=[perm[j],perm[i]]}
F=F.map(c=>c.map(l=>Math.sign(l)*perm[Math.abs(l)-1]));let q=auto(z.n,F,12000000),old=K.solve(z.n,F,3000000),b=B.produce(z.n,F,3000000);let dec="NOT_RUN",proof=null;
if(q.status==="DECODED"){
ck(q.kind===kind,"kind");R.renamed++;let a=K.solve(q.blocks.length,q.F0,3000000);dec=a.status; if(base.status!=="UNKNOWN"&&dec!=="UNKNOWN")ck(base.status===dec,"decision");if(dec==="WITNESS")ck(K.valid(F,reopen(q,kind,BigInt(a.witness))),"original witness");
let back=new Map();for(let [i,block] of z.blocks.entries())back.set(block.map(v=>perm[v-1]).sort((a,b)=>a-b).join(","),i+1);
let mapping=q.blocks.map(b=>back.get(b.slice().sort((a,b)=>a-b).join(",")));ck(mapping.every(Boolean),"hidden partition mismatch");
for(let [i,block] of q.blocks.entries()){let orig=z.blocks[mapping[i]-1].map(v=>perm[v-1]);for(let t=0;t<1<<arity(kind);t++){let a=block.reduce((s,v,j)=>s+((t>>orig.indexOf(v)&1)<<j),0);ck(g(kind,a)===g(kind,t),"hidden orientation mismatch")}}
ck(new Set(q.F0.map(c=>key(c.map(l=>Math.sign(l)*mapping[Math.abs(l)-1])))).size===new Set(F0.map(key)).size&&q.F0.every(c=>new Set(F0.map(key)).has(key(c.map(l=>Math.sign(l)*mapping[Math.abs(l)-1])))),"decoded formula");R.exact++;
proof=exactTransport(z.n,F,q,kind,4000000,true);if(proof.status==="VERIFIED")R.composed++;
let D=F.filter(c=>key(c)!==key(F[0]));let r=discover(z.n,D,kind,12000000);ck(r.status!=="DECODED","missing source clause");R.negative++;
}
R.cases.push({n,w,m,planted,kind,liftedN:z.n,liftedM:F.length,base:base.status,old:old.status,bit:b.status,discovery:q.status,stage:q.stage,attempts:q.attempts,tries:q.tries,work:q.work,decoded:dec,proof});
}}

function compose(n,q,T,P){
const off=l=>Math.sign(l)*(Math.abs(l)+n),idx=i=>i<q.F0.length?T.out[i]:T.V.length+i-q.F0.length;
function tr(p){if(p.tag==="xor")return p;if(p.tag==="clause")return {...p,i:idx(p.i)};if(p.tag==="unit")return {...p,i:idx(p.i),l:off(p.l),child:tr(p.child)};if(p.tag==="split")return {...p,a:String(BigInt(p.a)<<BigInt(n)),zero:tr(p.zero),one:tr(p.one)};if(p.tag==="hall")return {...p,rows:p.rows.map(r=>({i:idx(r.i),drop:r.drop.map(([l,m])=>[off(l),m])})),cols:p.cols.map(c=>c.map(off))};throw Error("tag")}
let Q={rows:P.rows.map(r=>({...r,ids:r.ids.map(off)})),rup:P.rup.map(c=>c.map(off)),tree:tr(P.tree)};
let V=new K.Work(50000000);ck(K.verify(n+q.blocks.length,T.V,Q,V),"extended source composition");
return {replayWork:50000000-V.left,receiptBytes:JSON.stringify(Q).length,baseProofTag:P.tree.tag}
}
// Selected small UNSAT random width-two control, separate from the cohort.
let n=8,F0,selection=0;
while(true){selection++;ck(selection<=100,"control selection");let F=seq(24).map(()=>{let i=1+rnd(n),j=1+rnd(n-1);if(j>=i)j++;return [i*(rnd(2)?1:-1),j*(rnd(2)?1:-1)]});
if(seq(1<<n).some(x=>K.valid(F,BigInt(x))))continue;
let z=lift(F,"xor2",n),q=auto(z.n,z.F,12000000);if(q.status!=="DECODED")continue;F0=F;break}
R.unsatComposition=[];
for(let kind of ["xor2","ip2"]){let z=lift(F0,kind,n),q=auto(z.n,z.F,12000000);if(q.status!=="DECODED"){R.unsatComposition.push({kind,discovery:q.status,selection});continue}let a=K.solve(q.blocks.length,q.F0,10000000);ck(a.status==="EMPTY","selected base contradiction");let T=exactTransport(z.n,z.F,q,kind,30000000,false);ck(T.status==="VERIFIED","all decoded clauses");let C=compose(z.n,q,T,a.receipt);R.unsatComposition.push({kind,selection,n:z.n,m:z.F.length,decodedClauses:q.F0.length,lines:T.lines,transportWork:T.work,...C})}

return {status:"PASS",stats:R,scope:"source-only within declared XOR/IP menu; no M55 root recognizer for random CNF; decoded search charged separately"}
}
if(require.main===module)console.log(JSON.stringify(campaign(require('./check_pnp_mixed_source_certificate_20261129.js'),require('./check_pnp_bit_label_capacity_20261129.js')),null,2));
module.exports=campaign;
