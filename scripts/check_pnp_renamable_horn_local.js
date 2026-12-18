'use strict';
const {hornAcquire}=require('./pnp_renamable_horn_20261208.js');
const assert=require('node:assert/strict');
// Independent exhaustive orientation oracle for small local controls only.
const M={implicationChart(n,C,B){for(let x=0;x<2**n;x++){B.pay(1+C.length);if(C.every(c=>c.some(l=>Boolean(x&(1<<(Math.abs(l)-1)))===(l>0))))return {binary:true,bad:false,x:BigInt(x)}}return {binary:true,bad:true}}};
let state=369;const rnd=n=>((state=(Math.imul(state,1664525)+1013904223)>>>0)>>>8)%n;
const ok=(n,T,x)=>T.every(({vars,rows})=>rows.includes(vars.reduce((a,v,i)=>a|((x>>(v-1)&1)<<i),0)));
let count={cases:0,witness:0,empty:0,unknown:0,assignmentPoints:0};
function check(n,T){const B={left:1e8,pay(k){this.left-=k;if(this.left<0)throw Error('cap')}};let mem=0;const out=hornAcquire(n,T,M,B,k=>{mem+=k;if(mem>1e7)throw Error('cap')});let yes=false;for(let x=0;x<2**n;x++){count.assignmentPoints++;if(ok(n,T,x))yes=true}
if(out.status==='WITNESS'){assert(yes&&ok(n,T,Number(out.x)));count.witness++}else if(out.status==='EMPTY'){assert(!yes);count.empty++}else count.unknown++;count.cases++;return out}
for(let mask=0;mask<256;mask++)check(3,[{vars:[1,2,3],rows:Array.from({length:8},(_,i)=>i).filter(i=>mask>>i&1)}]);
for(let k=0;k<512;k++){const n=4+rnd(3),T=[];for(let j=0;j<1+rnd(8);j++){let v=[];while(v.length<3){let a=1+rnd(n);if(!v.includes(a))v.push(a)}const mask=rnd(256);T.push({vars:v,rows:Array.from({length:8},(_,i)=>i).filter(i=>mask>>i&1)})}check(n,T)}
// Horn AND graph, nonbijunctive: x3 iff x1 AND x2. Forcing x1=x2=1 and x3=0 contradicts.
const T=[{vars:[1,2,3],rows:[0,1,2,7]}];assert.equal(check(3,T).status,'WITNESS');assert.equal(check(3,[...T,{vars:[1],rows:[1]},{vars:[2],rows:[1]},{vars:[3],rows:[0]}]).status,'EMPTY');
// Repeatedly test exact resource refusal before returning authority.
assert.throws(()=>hornAcquire(3,T,M,{pay(){throw Error('cap')}},()=>{}),/cap/);
console.log(JSON.stringify(count));
