// JMD Monster specimen; original ENC from ship.js blob 4323d6eaf34799ea915622e0454e85965d5a7596.
// Independent DASHI verifier. Run: node scripts/check_jmd_monster_adaptive_trie.mjs
import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
const primes=[2,3,5,7,11,13,17,19,23,29,31,41,47,59,71];
const enc=readFileSync(new URL("./fixtures/jmd_monster_prime_exponents.txt",import.meta.url),"utf8").trim();
assert.equal(enc.length,5820);
const V=Array.from({length:194},(_,i)=>Array.from({length:15},(_,j)=>Number(enc.slice(i*30+j*2,i*30+j*2+2))));
const unique=V=>[...new Map(V.map(v=>[v.join(","),v])).values()];
const word=(v,o)=>o.flatMap(j=>Array(v[j]).fill(j));
function count(words){const p=new Set;for(const w of words)for(let i=1;i<=w.length;i++)p.add(w.slice(0,i).join(","));return p.size}
function fixed(V){
 const d=V[0].length,N=1<<d,dp=new Int32Array(N).fill(1e9),pred=new Int8Array(N),groups=new Array(N);dp[0]=0;groups[0]=new Uint16Array(V.length);
 for(let s=0;s<N;s++){
  let g=groups[s];if(!g){const j=31-Math.clz32(s&-s),p=groups[s^(1<<j)],m=new Map;g=new Uint16Array(V.length);for(let i=0;i<V.length;i++){let k=p[i]+":"+V[i][j];if(!m.has(k))m.set(k,m.size);g[i]=m.get(k)}groups[s]=g}
  for(let j=0;j<d;j++)if(!(s&(1<<j))){let a=new Uint32Array(V.length),c=0;for(let i=0;i<V.length;i++){const k=g[i],v=V[i][j];if(v>a[k]){c+=v-a[k];a[k]=v}}const t=s|(1<<j);if(dp[s]+c<dp[t]){dp[t]=dp[s]+c;pred[t]=j}}
 }
 let order=[],s=N-1;while(s){let j=pred[s];order.unshift(j);s^=1<<j}return {cost:dp[N-1],order}
}
function adaptive(V,hoist=true){
 const U=unique(V),d=V[0].length,memo=new Map;let transitions=0;
 function strip(ids,mask){let f=[];if(hoist)for(let j=0;j<d;j++)if(mask>>j&1&&ids.every(i=>U[i][j]===U[ids[0]][j])){mask^=1<<j;f.push(j)}return [mask,f]}
 function split(ids,j){let g=new Map;for(let i of ids){let x=U[i][j];if(!g.has(x))g.set(x,[]);g.get(x).push(i)}return g}
 function solve(ids,mask){let [a,f]=strip(ids,mask),base=f.reduce((s,j)=>s+U[ids[0]][j],0);if(!a)return base;let k=a+":"+ids.join(",");if(memo.has(k))return base+memo.get(k)[0];let best=Infinity,p=-1;for(let j=0;j<d;j++)if(a>>j&1){transitions++;let g=split(ids,j),c=Math.max(...g.keys());for(let v of g.values())c+=solve(v,a^(1<<j));if(c<best){best=c;p=j}}memo.set(k,[best,p]);return base+best}
 const ids=U.map((_,i)=>i),mask=(1<<d)-1,cost=solve(ids,mask),words=new Map;
 function emit(ids,mask,prefix){let [a,f]=strip(ids,mask);prefix=prefix.concat(word(U[ids[0]],f));if(!a){for(let i of ids)words.set(U[i].join(","),prefix);return}let j=memo.get(a+":"+ids.join(","))[1];for(let [n,g] of split(ids,j))emit(g,a^(1<<j),prefix.concat(Array(n).fill(j)))}
 emit(ids,mask,[]);const replay=V.map(v=>words.get(v.join(",")));
 for(let i=0;i<V.length;i++){let u=Array(d).fill(0);for(let j of replay[i])u[j]++;assert.deepEqual(u,V[i])}
 assert.equal(count(replay),cost);return {cost,states:memo.size,transitions,words:replay}
}
function* permutations(xs){if(!xs.length){yield [];return}for(let x of xs)for(let tail of permutations(xs.filter(y=>y!==x)))yield [x,...tail]}
let checked=0;
// Every nonempty subset of the 8 binary targets, plus a duplicate and nonbinary controls.
const cube=Array.from({length:8},(_,i)=>[i&1,(i>>1)&1,(i>>2)&1]);
for(let mask=1;mask<256;mask++){
 const rows=cube.filter((_,i)=>mask>>i&1);
 const f=fixed(rows),a=adaptive(rows),b=adaptive(rows,false);
 assert.equal(f.cost,Math.min(...[...permutations([0,1,2])].map(o=>count(rows.map(v=>word(v,o))))));
 assert.equal(a.cost,b.cost);assert.ok(a.cost<=f.cost);checked++;
}
for(const rows of [[[0,2,1],[2,2,0],[2,2,1],[2,2,1]],[[1,1,0],[2,1,1],[3,1,2]],[[0,0,0],[0,0,0]]]){
 assert.equal(adaptive(rows).cost,adaptive(rows,false).cost);checked++;
}
const f=fixed(V),a=adaptive(V);assert.equal(V.flat().reduce((x,y)=>x+y,0),5237);
assert.equal(unique(V).length,170);assert.equal(count(V.map(v=>word(v,primes.map((_,i)=>i)))),2487);
assert.equal(count(V.map(v=>word(v,primes.map((_,i)=>14-i)))),3287);
assert.equal(f.cost,2468);assert.equal(count(V.map(v=>word(v,f.order))),f.cost);
assert.equal(a.cost,1777);assert.equal(a.states,35918);assert.equal(a.transitions,321430);
console.log(JSON.stringify({controls:checked,records:V.length,distinct:unique(V).length,fixed:f.cost,order:f.order.map(j=>primes[j]),adaptive:a.cost,states:a.states,transitions:a.transitions}));
