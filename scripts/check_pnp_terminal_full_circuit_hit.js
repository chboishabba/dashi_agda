// Original terminal basis and online transition replay, independent finite inventory.
const K=require('./check_pnp_section103_full_circuit_hit_20261202.js')({});
class Work{constructor(cap){this.cap=cap;this.left=cap}pay(n=1){this.left-=n;if(this.left<0)throw Error('budget')}}
const ck=(x,m)=>{if(!x)throw Error(m||'check')};
function replay(n,C){let word=0n;for(let i=0;i<2**n;i++){let V=Array.from({length:n},(_,j)=>i>>j&1);for(let [op,a,b] of C.gates){ck(a>=0&&b>=0&&a<V.length&&b<V.length&&(op===8||op===14||(op===3&&a===b)));V.push(op>>(2*V[a]+V[b])&1)}ck(C.out>=0&&C.out<V.length);word|=BigInt(V[C.out])<<BigInt(i)}return word}
function run(M,n,w,T){let p=0,h=0,q=0,V=new Map();for(let t=0;t<T&&q>=0;t++){let [r,a,d,c]=M.step(q,V.get(h)??2,p<2**n?Number(w>>BigInt(p)&1n):2);V.set(h,a);h+=d;p+=Number(c&&p<2**n);q=r}return q===-1?'accept':q===-2?'reject':'timeout'}
function inventory(n,s){let D=new Set();function walk(G){for(let out=0;out<n+G.length;out++)D.add(String(replay(n,{gates:G,out})));if(G.length===s)return;for(let a=0;a<n+G.length;a++)for(let b=0;b<n+G.length;b++)for(let op of [8,14,3])if(op!==3||a===b)walk([...G,[op,a,b]])}walk([]);return D}
function valid(F,x){return F.every(c=>c.some(z=>Boolean(x>>BigInt(Math.abs(z)-1)&1n)===(z>0)))}
let seed=3302,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)},cases=0,seeds=0,words=0,counts={accept:0,reject:0,timeout:0},maxV=0,maxF=0;
function test(M,q,n,s,T,alphabet){let B=new Work(100000000),C=K.compileTerminal(M,q,n,s,T,B,alphabet),D=new Set();maxV=Math.max(maxV,C.nv);maxF=Math.max(maxF,C.F.length);for(let z=0;z<2**C.inputs.length;z++){let a=C.extend(BigInt(z)),p=C.decode(a.x),w=replay(n,p);ck(String(w)===p.word);let r=run(M,n,w,T);ck(a[r]&&Number(a.accept)+Number(a.reject)+Number(a.timeout)===1&&a.bad===(r!=='accept'));ck(valid(C.F,a.x)===a.bad);let b=C.extend(C.encode(p));ck(C.decode(b.x).word===p.word&&b.bad===a.bad);D.add(p.word);seeds++;counts[r]++}let E=inventory(n,s);ck(D.size===E.size&&[...D].every(x=>E.has(x)));words+=D.size;cases++}
for(let [n,s] of [[1,0],[1,1],[1,2],[2,0],[2,1],[3,1]])for(let j=0;j<12;j++){let q=3,A=3+j%2,T=j%5?2**n+2:0;let tab=Array.from({length:q},()=>Array.from({length:A},()=>Array.from({length:3},()=>[rnd(q+2)-2,rnd(A),rnd(3)-1,!!rnd(2)])));test({step:(q,w,a)=>tab[q][w][a]},q,n,s,T,A)}
// Negative head plus paused read: the next transition still sees the current input bit.
const M={step:(q,w,a)=>q===0?[1,a,-1,false]:q===1?[a===1?2:-2,w,1,false]:[w===1?-1:-2,w,0,true]};
for(let s of [0,1,2])for(let T of [0,1,2,3,4])test(M,3,1,s,T,3);
ck(cases===87&&seeds===8369&&words===359&&counts.accept===2409&&counts.reject===2188&&counts.timeout===3772);
console.log(JSON.stringify({cases,seeds,words,counts,maxV,maxF}));
