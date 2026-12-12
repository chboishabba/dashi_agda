// Scoped binary label to one-hot capacity geometry. Not a Res-parity inference.
function bitCapacity(){
"use strict";
const ck=(p,m)=>{if(!p)throw Error(m||"check")},seq=n=>Array.from({length:n},(_,i)=>i),key=c=>[...new Set(c)].sort((a,b)=>a-b).join(","),valid=(F,x)=>F.every(c=>c.some(l=>Boolean(x&(1n<<BigInt(Math.abs(l)-1)))===(l>0)));
class Refusal extends Error{}
class Work{constructor(cap){this.left=cap}pay(n){if(!Number.isSafeInteger(n)||n<0||n>this.left)throw new Refusal();this.left-=n}}
function audit(n,F,B){ck(Number.isSafeInteger(n)&&n>=0&&F.every(c=>Array.isArray(c)&&c.every(l=>Number.isSafeInteger(l)&&l&&Math.abs(l)<=n)),"source");B.pay(1+n+F.reduce((s,c)=>s+1+c.length,0))}
function verify(n,F,blocks,B){
audit(n,F,B);if(!Array.isArray(blocks)||blocks.length<2||!Array.isArray(blocks[0]))return false;
let l=blocks[0].length;if(l<1||l>30||blocks.some(b=>!Array.isArray(b)||b.length!==l||b.some(i=>!Number.isSafeInteger(i)||i<1||i>n)))return false;
let flat=blocks.flat();if(new Set(flat).size!==flat.length)return false;
let h=2**l,p=blocks.length;
B.pay(1+h*p*(p-1)/2*(1+2*l));let D=new Set(F.map(key));
for(let i=0;i<p;i++)for(let j=i+1;j<p;j++)for(let a=0;a<h;a++){let c=[...blocks[i],...blocks[j]].map((v,k)=>a>>(k%l)&1?-v:v);if(!D.has(key(c)))return false}
return true
}
function produce(n,F,cap){let B=new Work(cap);try{audit(n,F,B);
let scopes=new Map(),widths=new Set();for(let c of F){let v=[...new Set(c.map(Math.abs))].sort((a,b)=>a-b);if(v.length===c.length&&v.length>=2&&v.length%2===0){let k=v.join(",");if(!scopes.has(k))scopes.set(k,{v,clauses:[]});scopes.get(k).clauses.push(c);widths.add(v.length/2)}}
for(let l of [...widths].sort((a,b)=>a-b)){if(l>30)continue;let h=2**l,S=[...scopes.values()].filter(z=>z.v.length===2*l&&z.clauses.length>=h);B.pay(1+n+S.reduce((s,z)=>s+z.v.length+z.clauses.length,0));if(!S.length)continue;
let I=new Map();for(let [j,z] of S.entries())for(let v of z.v){if(!I.has(v))I.set(v,[]);I.get(v).push(j)}
let P=new Map();for(let [v,p] of I){let k=p.join(",");if(!P.has(k))P.set(k,[]);P.get(k).push(v)}
let groups=[...P.values()].filter(g=>g.length===l).map(g=>g.sort((a,b)=>a-b));
if(S.length===1&&l===1)groups=S[0].v.map(v=>[v]);if(groups.length<2)continue;
let a=groups[0],blocks=[a],good=true;
for(let g of groups.slice(1)){let s=scopes.get([...a,...g].sort((a,b)=>a-b).join(","));if(!s){good=false;break}
let b=[];for(let x of a){let z=g.filter(y=>{B.pay(1+s.clauses.length*2*l);return s.clauses.every(c=>c.includes(x)===c.includes(y))});if(z.length!==1){good=false;break}b.push(z[0])}if(!good)break;blocks.push(b)}
if(!good||!verify(n,F,blocks,B))continue;
if(blocks.length>h)return {status:"EMPTY",receipt:{rule:"bit_label_capacity",blocks},work:cap-B.left};
let x=0n;for(let i=0;i<blocks.length;i++)for(let j=0;j<l;j++)if(i>>j&1)x|=1n<<BigInt(blocks[i][j]-1);
B.pay(1+n+F.reduce((s,c)=>s+1+c.length,0));if(valid(F,x))return {status:"WITNESS",witness:String(x),blocks,work:cap-B.left}
}
return {status:"RESIDUAL",work:cap-B.left}
}catch(e){if(e instanceof Refusal)return {status:"UNKNOWN",work:cap-B.left};throw e}}
function checkEmpty(n,F,r,cap){try{return r.rule==="bit_label_capacity"&&verify(n,F,r.blocks,new Work(cap))&&r.blocks.length>2**r.blocks[0].length}catch{return false}}
function gen(l,p){let h=2**l,F=[];for(let i=0;i<p;i++)for(let j=i+1;j<p;j++)for(let a=0;a<h;a++)F.push([...seq(l).map(k=>a>>k&1?-(i*l+k+1):i*l+k+1),...seq(l).map(k=>a>>k&1?-(j*l+k+1):j*l+k+1)]);return F}
if(typeof module!=="undefined"&&require.main!==module)return {produce,checkEmpty};
let seed=5402,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n},stats={cases:[],renamed:0,negative:0,extensionChecks:0};
for(let l of [1,2,3,4,5])for(let extra of [0,1]){let h=2**l,p=h+extra,n=p*l,F=gen(l,p),q=produce(n,F,100000000);ck(q.status===(extra?"EMPTY":"WITNESS"),"original");
if(extra){ck(checkEmpty(n,F,q.receipt,100000000));let G=F.slice(1);ck(!checkEmpty(n,G,q.receipt,100000000));let z=produce(n,G,100000000);ck(z.status!=="EMPTY","deleted edge");let x=0n;for(let i=2;i<p;i++)for(let k=0;k<l;k++)if((i-1)>>k&1)x|=1n<<BigInt(i*l+k);ck(valid(G,x)&&!valid(F,x),"omitted collision witness");stats.negative++}
else ck(valid(F,BigInt(q.witness)));
let perm=seq(n).map(i=>i+1);for(let i=n-1;i;i--){let j=rnd(i+1);[perm[i],perm[j]]=[perm[j],perm[i]]}let G=F.map(c=>c.map(l=>(l>0?1:-1)*perm[Math.abs(l)-1]));let z=produce(n,G,100000000);ck(z.status===(extra?"EMPTY":"WITNESS"),"renamed");if(extra)ck(checkEmpty(n,G,z.receipt,100000000));else ck(valid(G,BigInt(z.witness)));stats.renamed++;
for(let a=0;a<h;a++){let bits=seq(l).map(j=>a>>j&1),one=seq(h).map(b=>Number(seq(l).every(j=>bits[j]===(b>>j&1))));ck(one.reduce((s,x)=>s+x,0)===1&&one[a]===1);stats.extensionChecks++}
stats.cases.push({l,h,p,n,m:F.length,status:q.status,work:q.work,receiptBytes:q.receipt?JSON.stringify(q.receipt).length:0})}
ck(produce(3,gen(1,3),0).status==="UNKNOWN");return {status:"PASS",stats,scope:"new typed code-label capacity rule, not original Section53 nor Res-parity"}
}
if(typeof module!=="undefined") {if(require.main===module)console.log(JSON.stringify(bitCapacity(),null,2));else module.exports=bitCapacity();}
