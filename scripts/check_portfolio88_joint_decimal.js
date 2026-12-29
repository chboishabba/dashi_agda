// Exact finite mixed-depth decimal transport checks; no kernel or guarded stage claim.
function run(){
const C={fixtures:0,orbitStates:0,backward:0,frequency:0,negative:0};let s=369;
const rnd=n=>{s=(Math.imul(s,1664525)+1013904223)>>>0;return s%n};
const mod=(a,m)=>((a%m)+m)%m, p=n=>3**n, key=a=>a.join(",");
const assert=b=>{if(!b)throw Error("regression failed")};
const val=(x,n)=>{if(!x)return n;let v=0;while(v<n&&x%3===0){x/=3;v++}return v};
const d=(x,n)=>Math.max(n-val(x,n)-2,0);
const inv=(a,m)=>{for(let t=1;t<m;t++)if(mod(a*t,m)===1)return t;throw Error("nonunit")};
function back(ns,x,y){let ds=ns.map((n,i)=>d(x[i],n)), D=Math.max(...ds), u=0,got=false;let rs=[];
for(let i=0;i<x.length;i++){let m=p(ns[i]),diff=mod(y[i]-x[i],m);if(!ds[i]){if(diff)return false;continue}
let q=p(val(x[i],ns[i])+2);if(diff%q)return false;let r=mod(diff/q*inv(x[i]/p(val(x[i],ns[i])),p(ds[i])),p(ds[i]));rs.push([r,ds[i]]);if(ds[i]===D){if(got&&u!==r)return false;u=r;got=true}}
return rs.every(([r,z])=>mod(u,p(z))===r)}
function test(ns,x){let ms=ns.map(p), N=Math.max(...ns),M=p(N),D=Math.max(...ns.map((n,i)=>d(x[i],n))), L=p(D);let a=x.slice(),chron=new Set(),aff=new Set(),states=[];
do{assert(!chron.has(key(a)));chron.add(key(a));states.push(a);a=a.map((v,i)=>mod(10*v,ms[i]))}while(key(a)!==key(x));
for(let u=0;u<L;u++)aff.add(key(x.map((v,i)=>mod(v+9*u*v,ms[i]))));
assert(chron.size===L&&aff.size===L&&[...aff].every(z=>chron.has(z)));C.orbitStates+=L;C.fixtures++;
for(const y of states){assert(back(ns,x,y));C.backward++}
for(let j=0;j<40;j++){let y=ms.map(m=>rnd(m));assert(back(ns,x,y)===chron.has(key(y)));C.backward++;
let k=ms.map(m=>rnd(m));let B=mod(k.reduce((z,v,i)=>z+v*x[i]*p(N-ns[i]),0),M);
let hist=new Map();for(const y of states){let t=mod(k.reduce((z,v,i)=>z+v*y[i]*p(N-ns[i]),0),M);hist.set(t,(hist.get(t)||0)+1)}
let coset=new Set(),b=B;do{coset.add(b);b=mod(b+9*B,M)}while(b!==B);
assert(hist.size===coset.size&&[...coset].every(t=>hist.get(t)===L/coset.size));assert((hist.size===1)===(mod(9*B,M)===0));C.frequency++}}
for(let j=0;j<360;j++){let ns=Array.from({length:1+rnd(4)},()=>1+rnd(6));test(ns,ns.map(n=>rnd(p(n))))}
test([3,3],[1,1]);test([6,4,2],[0,3,8]);test([1,2,6],[0,0,0]);
assert(back([3],[1],[1])&&back([3],[1],[10])&&!back([3,3],[1,1],[1,10]));C.negative++;
assert(mod(9*(1-1),27)===0&&mod(9,27)!==0&&mod(-9,27)!==0);C.negative++;
return C;
}
console.log(JSON.stringify(run()));
