// Exact finite matrix-rank and affine-cylinder reference; not native or kernel acceptance.
function run(){
const C={wildCases:0,rankChecks:0,affineCases:0,maskChecks:0,contradictory:0,strictCompression:0};let seed=369;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};const ok=b=>{if(!b)throw Error("check")};const p=n=>3**n;
function rank(cols,e){let b=[];for(const col of cols){let x=col.slice();for(const [i,v] of b){let z=x[i];if(z)for(let j=i;j<e;j++)x[j]=(x[j]+6-z*v[j])%3}let i=x.findIndex(v=>v!==0);if(i>=0){let z=x[i];for(let j=i;j<e;j++)x[j]=x[j]*z%3;b.push([i,x]);b.sort((a,b)=>a[0]-b[0])}}return b.length}
for(let m=1;m<=4;m++)for(let k=1;k<=4;k++){let e=2*p(m-1),q=p(k),bound=e-Math.ceil(e/q);let A=[],B=[];for(let j=0;j<q*e;j++){let r=Math.floor(j/q),s=j%q;let a=Array(e).fill(0),b=a.slice();if(j<e){a[j]=1;b[j]=1}if(r*q<e){if(s===0)a[q*r]=(a[q*r]+2)%3;b[q*r]=(b[q*r]+(s%2?1:2))%3}A.push(a);B.push(b)}ok(rank(A,e)===bound);ok(rank(B,e)===bound+(e%q?1:0));C.rankChecks+=2;C.wildCases++}
const parity=x=>{let a=0;while(x){a^=1;x&=x-1}return a};
for(let t=0;t<1000;t++){let d=1+rnd(9),n=1+rnd(20),rows=Array.from({length:n},()=>rnd(1<<d)),rhs=rows.map(()=>rnd(2)),B=new Map(),keep=[],bad=false;for(let j=0;j<n;j++){let r=rows[j],v=rhs[j];while(r){let k=31-Math.clz32(r);if(!B.has(k)){B.set(k,[r,v]);keep.push(j);break}let [s,w]=B.get(k);r^=s;v^=w}if(!r&&v)bad=true}let count=0;for(let x=0;x<1<<d;x++){let full=rows.every((r,j)=>parity(r&x)===rhs[j]),sub=!bad&&keep.every(j=>parity(rows[j]&x)===rhs[j]);ok(full===sub);count+=full;C.maskChecks++}ok(count===(bad?0:2**(d-B.size)));C.affineCases++;C.contradictory+=bad;C.strictCompression+=!bad&&keep.length<n}
return C}
console.log(JSON.stringify(run()));
