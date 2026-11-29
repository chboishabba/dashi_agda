// Section 64: exact local-support and signed generator boundary reference.
function campaign(){
"use strict";
const ck=(b,m)=>{if(!b)throw Error(m)},seq=n=>Array.from({length:n},(_,i)=>i),pop=x=>{let k=0;while(x){x&=x-1;k++}return k},chi=(a,x)=>pop(a&x)%2?-1:1;
function family(n,s){const N=2**n,M=(1<<N)-1,V=[0,M,...seq(n).map(j=>seq(N).reduce((a,x)=>a|((x>>j&1)<<x),0))],F=new Set(V);let paths=0;
 function walk(v,d){if(!d)return;for(let a=0;a<v.length;a++)for(let b=0;b<v.length;b++)for(let op=0;op<16;op++){let z=0;for(let i=0;i<N;i++)z|=(op>>(2*(v[a]>>i&1)+(v[b]>>i&1))&1)<<i;paths++;F.add(z);walk([...v,z],d-1)}}
 walk(V,s);return {F,paths}}
function trie(F,N){let layers=[new Set([0])],edges=[];for(let k=0;k<N;k++){let next=new Set(),E=new Map();for(let p of layers[k])for(let b=0;b<2;b++){let y=p|(b<<k);let yes=[...F].some(f=>(f&((1<<(k+1))-1))===y);if(yes)next.add(y);E.set(2*p+b,yes?y:-1)}edges.push(E);layers.push(next)}return {width:Math.max(...layers.map(a=>a.size+1)),run(x){let p=0;for(let k=0;k<N;k++){if(p===-1)return 0;p=edges[k].get(2*p+(x>>k&1));ck(p!==undefined,"trie transition")}return +(p!==-1)}}}
let out={familyChecks:0,trieDecisions:0,localSupportChecks:0,arbitrarySupportChecks:0,signedWeldChecks:0,fieldChecks:0,exponentChecks:0,rows:[]};
for(let n=1;n<=3;n++){let N=2**n;for(let s=0;s<=2;s++){let {F,paths}=family(n,s),P=trie(F,N),count=0;ck(F.size===[[3,4,4],[4,16,16],[5,38,152]][n-1][s],"bounded family mismatch");out.familyChecks++;
for(let x=0;x<2**N;x++){let v=P.run(x);ck(v===+F.has(x),"support recognition");count+=v;out.trieDecisions++}ck(P.width<=F.size+1&&count===F.size,"width and uniform mass");
let A=[...F];for(let j=0;j<A.length;j++){ck(P.run(A[j])===1,"local support");out.localSupportChecks++}
for(let k=1;k<=Math.min(A.length,20);k++){let G=new Set(A.slice(0,k)),Q=trie(G,N);ck(Q.width<=k+1,"arbitrary support width");let u=0;for(let x=0;x<2**N;x++){ck(Q.run(x)===+G.has(x),"arbitrary support");u+=Q.run(x);out.arbitrarySupportChecks++}ck(u===k,"support gap")}
out.rows.push({n,N,s,functions:F.size,trieWidth:P.width,uniformAcceptanceNumerator:count,uniformAcceptanceDenominator:2**N,paths})}}
// Signed Fourier coefficient of XOR-and merge, exact integer sums for independent multisets.
function signed(D,a){return D.reduce((v,x)=>v+chi(a,x),0)}
for(let N=1;N<=4;N++){let M=1<<N;for(let t=0;t<40;t++){let D=seq(1+t%5).map(j=>(t*7+j*3)%M),T=seq(1+t%4).map(j=>(t*11+j*5)%M),G=seq(1+t%6).map(j=>(t*13+j*j)%M),H=[];for(let d of D)for(let z of T)for(let g of G)H.push(d^(z&g));for(let a=0;a<M;a++){ck(signed(H,a)===signed(D,a)*T.reduce((v,z)=>v+signed(G,a&z),0),"signed contraction");out.signedWeldChecks++}}}
// Standard GF(2^m) small-bias primitive: polynomial root bound, exact seed counts.
function mul(a,b,m,poly){let r=0;while(b){if(b&1)r^=a;b>>=1;a<<=1;if(a&(1<<m))a^=poly}return r}
for(const [m,poly] of [[2,7],[3,11],[4,19]]){let q=1<<m,N=Math.min(8,q),D=[];for(let a=0;a<q;a++)for(let b=0;b<q;b++){let p=1,z=0;for(let i=0;i<N;i++){z|=((pop(p&b)&1)<<i);p=mul(p,a,m,poly)}D.push(z)}
for(let a=1;a<(1<<N);a++){let degree=31-Math.clz32(a),roots=0;for(let x=0;x<q;x++){let p=1,v=0;for(let i=0;i<N;i++){if(a>>i&1)v^=p;p=mul(p,x,m,poly)}if(!v)roots++}
ck(roots<=degree&&signed(D,a)===q*roots,"root-count bias");out.fieldChecks++}}
// Rational exponent ledger: a=101/100, support-count exponent mu < a/2.
// Positive slack beats any fixed logarithmic overhead; padding has opposite resource effect.
for(let mu=1;mu<=99;mu++){let fit=2*mu>101;ck(fit===(mu>=51),"sqrt threshold");let padPreserves=199*mu<=101*mu;ck(!padPreserves,"large lower bound not automatically transferred by equal-length padding");out.exponentChecks+=2}
return {status:"PASS",scope:"finite B2 support-trie, exact signed multiset algebra and field root count; no asymptotic PRG or tape lower bound executed",...out}
}
if(require.main===module)console.log(JSON.stringify(campaign(),null,2));
module.exports=campaign;
