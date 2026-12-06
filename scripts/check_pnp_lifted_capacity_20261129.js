// Section55 exact explicit gadget coverage, with original Section53 adversarial controls.
function liftedCampaign(K,B){
"use strict";
const seq=n=>Array.from({length:n},(_,i)=>i),ck=(x,m="check")=>{if(!x)throw Error(m)},key=c=>[...new Set(c)].sort((a,b)=>a-b).join(","),gates={xor2:{k:2,g:a=>(a^(a>>1))&1},ip2:{k:4,g:a=>((a&1)*((a>>2)&1))^(((a>>1)&1)*((a>>3)&1))}},bits=(a,k)=>seq(k).map(i=>a>>i&1);
class Refusal extends Error{}
class Work{constructor(c){ck(Number.isSafeInteger(c)&&c>=0);this.cap=c;this.left=c}pay(v){if(!Number.isSafeInteger(v)||v<0||v>this.left)throw new Refusal();this.left-=v}}
function source(n,F,B){ck(Number.isSafeInteger(n)&&n>=0&&Array.isArray(F)&&F.every(c=>Array.isArray(c)&&c.every(l=>Number.isSafeInteger(l)&&l!==0&&Math.abs(l)<=n)),"source");B.pay(1+n+F.reduce((s,c)=>s+1+c.length,0));return new Set(F.map(key))}
function patterns(kind,b){let {k,g}=gates[kind];return seq(1<<k).filter(a=>g(a)===b)}
function check(n,F,R,cap){
let B=new Work(cap);try{
let D=source(n,F,B);if(!R||R.rule!=="explicit_gadget_capacity"||!Object.hasOwn(gates,R.kind)||!Array.isArray(R.blocks)||!R.blocks.length)return {status:"REJECTED"};
let {k}=gates[R.kind],P=R.blocks,p=P.length,h=P[0]?.length;
if(!Number.isSafeInteger(h)||h<1||P.some(r=>!Array.isArray(r)||r.length!==h||r.some(b=>!Array.isArray(b)||b.length!==k||b.some(i=>!Number.isSafeInteger(i)||i<1||i>n))))return {status:"REJECTED"};
let flat=P.flat(2);if(new Set(flat).size!==flat.length)return {status:"REJECTED"};
let zero=patterns(R.kind,0),one=patterns(R.kind,1),count=0;
function coverage(blocks,opts){let d=1;for(let b of blocks){d*=opts.length;if(!Number.isSafeInteger(d)||d>D.size)return false;if(d>B.left)throw new Refusal()}B.pay(d*(1+blocks.length*k));let stack=[[]];for(let b of blocks){let next=[];for(let c of stack)for(let a of opts)next.push([...c,...b.map((v,j)=>a>>j&1?-v:v)]);stack=next}
for(let c of stack){count++;if(!D.has(key(c)))return false}return true}
for(let row of P)if(!coverage(row,zero))return {status:"REJECTED",checked:count};
for(let j=0;j<h;j++)for(let i=0;i<p;i++)for(let q=i+1;q<p;q++)if(!coverage([P[i][j],P[q][j]],one))return {status:"REJECTED",checked:count};
return {status:p>h?"EMPTY":"COVERED",checked:count,work:cap-B.left}
}catch(e){if(e instanceof Refusal)return {status:"UNKNOWN",work:cap-B.left};throw e}}
function generator(kind,h,p){let {k}=gates[kind],n=p*h*k,blocks=seq(p).map(i=>seq(h).map(j=>seq(k).map(t=>(i*h+j)*k+t+1))),F=[];
function append(B,opts){let C=[[]];for(let b of B)C=C.flatMap(c=>opts.map(a=>[...c,...b.map((v,j)=>a>>j&1?-v:v)]));F.push(...C)}
for(let row of blocks)append(row,patterns(kind,0));
for(let j=0;j<h;j++)for(let i=0;i<p;i++)for(let q=i+1;q<p;q++)append([blocks[i][j],blocks[q][j]],patterns(kind,1));
return {n,F,R:{rule:"explicit_gadget_capacity",kind,blocks}}}
function witness(R,deleted=false){let {k}=gates[R.kind],zero=patterns(R.kind,0)[0],one=patterns(R.kind,1)[0],x=0n;for(let [i,row] of R.blocks.entries())for(let [j,b] of row.entries()){let a=j===i-(deleted?1:0)?one:zero;for(let t=0;t<k;t++)if(a>>t&1)x|=1n<<BigInt(b[t]-1)}return x}
function restrict(kind,F,R){let V=new Map(),map=new Map(),i=0;for(let b of R.blocks.flat()){map.set(b[0],++i);if(kind==="xor2")V.set(b[1],0);else {V.set(b[1],0);V.set(b[2],1);V.set(b[3],0)}}let G=F.filter(c=>!c.some(l=>V.has(Math.abs(l))&&Boolean(V.get(Math.abs(l)))===(l>0))).map(c=>c.filter(l=>!V.has(Math.abs(l))).map(l=>Math.sign(l)*map.get(Math.abs(l))));let p=R.blocks.length,h=R.blocks[0].length;let plain=K.php(h,p,false).F;ck(new Set(G.map(key)).size===new Set(plain.map(key)).size&&G.every(c=>new Set(plain.map(key)).has(key(c))),"restriction")}
let S={cases:[],deleted:0,renamed:0,tamper:0,localTable:0},seed=5501;function rnd(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n}
for(let kind of ["xor2","ip2"])for(let h of (kind==="xor2"?[2,3,4,5]:[2,3,4]))for(let extra of [0,1]){
let p=h+extra,{n,F,R}=generator(kind,h,p),q=K.solve(n,F,10000000),v=check(n,F,R,10000000),b=B.produce(n,F,10000000);if(b.status==='EMPTY')ck(extra&&B.checkEmpty(n,F,b.receipt,10000000));if(b.status==='WITNESS')ck(!extra&&K.valid(F,BigInt(b.witness)));ck(v.status===(extra?"EMPTY":"COVERED"),"gadget replay");if(q.status!=="UNKNOWN")ck(q.status===(extra?"EMPTY":"WITNESS"),"old solver");if(!extra)ck(K.valid(F,witness(R)),"reopen");else{
let G=F.slice(1);ck(check(n,G,R,10000000).status==="REJECTED","missing row");let x=witness(R,true);ck(K.valid(G,x)&&!K.valid(F,x),"deleted witness");S.deleted++;
let bad=JSON.parse(JSON.stringify(R));bad.blocks[0][0][0]=bad.blocks[0][0][1];ck(check(n,F,bad,10000000).status==="REJECTED","alias");S.tamper++}
restrict(kind,F,R);
let perm=seq(n).map(i=>i+1);for(let i=n-1;i;i--){let j=rnd(i+1);[perm[i],perm[j]]=[perm[j],perm[i]]}
let G=F.map(c=>c.map(l=>Math.sign(l)*perm[Math.abs(l)-1])),T={...R,blocks:R.blocks.map(r=>r.map(b=>b.map(i=>perm[i-1])))};ck(check(n,G,T,10000000).status===v.status,"renamed");if(!extra)ck(K.valid(G,witness(T)));S.renamed++;
S.cases.push({kind,h,p,n,m:F.length,old:q.status,bitCapacity:b.status,oldWork:q.work,oldNodes:q.stats.nodes,typed:v.status==="COVERED"?"WITNESS":v.status,checked:v.checked,work:v.work,receiptBytes:JSON.stringify(R).length});
}
for(let kind of Object.keys(gates)){let {k,g}=gates[kind];for(let a=0;a<1<<k;a++){let b=bits(a,k);ck(patterns(kind,g(a)).includes(a)&&!patterns(kind,1-g(a)).includes(a)&&b.reduce((s,v,i)=>s+v*2**i,0)===a);S.localTable++}}
let {n,F,R}=generator("xor2",2,3);ck(check(n,F,R,0).status==="UNKNOWN");return {status:"PASS",stats:S,scope:"explicit lifted PHP certificate verifier; proposed disjoint blocks, not discovery; old Section53 solver tested separately"}
}
if(require.main===module)console.log(JSON.stringify(liftedCampaign(require('./check_pnp_mixed_source_certificate_20261129.js'),require('./check_pnp_bit_label_capacity_20261129.js')),null,2));
module.exports=liftedCampaign;
