// Classical exact bounded circuit enumeration and finite anti-checker reference.
function metaCampaign(kernelOnly){
"use strict";
const ck=(x,m="check")=>{if(!x)throw Error(m)},seq=n=>Array.from({length:n},(_,i)=>i),pc=x=>{let n=0;while(x){x&=x-1;n++}return n};
function tables(n,cap){ck(n>=1&&n<=3&&cap>=0&&cap<=2);let N=2**n,M=(1<<N)-1,inputs=[0,M,...seq(n).map(i=>seq(N).reduce((s,x)=>s|(((x>>i)&1)<<x),0))],G=(g,a,b)=>{let z=0;for(let j=0;j<N;j++)z|=((g>>(((a>>j&1)<<1)|(b>>j&1)))&1)<<j;return z},D=new Map(inputs.map((x,i)=>[x,{cost:0,gates:[],out:i}])),states=new Map([[inputs.slice().sort((a,b)=>a-b).join(","),{values:inputs,gates:[]}]]),levels=[states.size],probes=0;
for(let k=1;k<=cap;k++){let next=new Map();for(let {values,gates} of states.values())for(let i=0;i<values.length;i++)for(let j=i;j<values.length;j++)for(let g=0;g<16;g++){probes++;let z=G(g,values[i],values[j]);if(values.includes(z))continue;let V=[...values,z],P=[...gates,[g,i,j]],key=V.slice().sort((a,b)=>a-b).join(",");if(!D.has(z))D.set(z,{cost:k,gates:P,out:V.length-1});if(!next.has(key))next.set(key,{values:V,gates:P})}states=next;levels.push(states.size)}
return {n,N,M,inputs,D,levels,probes}}
function replay(n,P){let N=2**n,V=seq(N).map(x=>{let v=[0,1,...seq(n).map(i=>x>>i&1)];for(let [g,i,j] of P.gates){ck(i<v.length&&j<v.length&&i>=0&&j>=0&&g>=0&&g<16);v.push(g>>(2*v[i]+v[j])&1)}return v[P.out]});return V.reduce((a,v,i)=>a|(v<<i),0)}
function anti(f,functions,N){let remaining=functions.slice(),points=[],ledger=[];
while(remaining.length){let best=-1,removed=0;for(let j=0;j<N;j++){let d=remaining.filter(g=>(f^g)>>j&1).length;if(d>removed){removed=d;best=j}}if(best<0)return {status:"MATCH",points,ledger};points.push(best);remaining=remaining.filter(g=>!((f^g)>>best&1));ledger.push(remaining.length)}
return {status:"SEPARATED",points,ledger}}
function minimal(f,functions,N){for(let k=0;k<=N;k++)for(let m=0;m<1<<N;m++)if(pc(m)===k&&functions.every(g=>((f^g)&m)!==0))return seq(N).filter(j=>m>>j&1);return null}
function checkAnti(f,functions,N,points){return new Set(points).size===points.length&&points.every(j=>Number.isInteger(j)&&j>=0&&j<N)&&functions.every(g=>points.some(j=>(f^g)>>j&1))}
// Independent raw gate-list enumeration (no semantic state quotient).
function raw(n){let N=2**n,M=(1<<N)-1,D=new Map(),probes=0;let V=[0,M,...seq(n).map(i=>seq(N).reduce((s,x)=>s|(((x>>i)&1)<<x),0))];function go(v,d){for(let a of v)if(!D.has(a)||D.get(a)>d)D.set(a,d);if(d===2)return;for(let i=0;i<v.length;i++)for(let j=0;j<v.length;j++)for(let g=0;g<16;g++){let a=v[i],b=v[j],z=0;let terms=[(~a&~b)&M,(~a&b)&M,(a&~b)&M,a&b];for(let t=0;t<4;t++)if(g>>t&1)z|=terms[t];probes++;go([...v,z],d+1)}}go(V,0);return {D,probes}}
if(kernelOnly)return {tables,replay,anti,minimal,checkAnti};
let S={tables:[],witnesses:0,antiChecks:0,minimalChecks:0,tamper:0,greedySuboptimal:0};
for(let n=1;n<=3;n++){let A=tables(n,2),D=A.D,R=raw(n);ck(R.D.size===D.size&&[...R.D].every(([f,c])=>D.get(f)?.cost===c),"unquotiented minimum");let small=[...D].filter(([f,p])=>p.cost<=1).map(([f])=>f),hist=[0,0,0,0],gaps={YES:0,GAP:0,NO:0},greedyHist={},minimumHist={};
for(let f=0;f<=A.M;f++){let p=D.get(f),c=p?p.cost:3;hist[c]++;if(p){ck(replay(n,p)===f&&p.gates.length===p.cost);S.witnesses++}
let result=c<=1?"YES":c>=3?"NO":"GAP";gaps[result]++;let Q=anti(f,small,A.N),m=minimal(f,small,A.N);
if(c<=1){ck(Q.status==="MATCH"&&m===null);continue}ck(Q.status==="SEPARATED"&&checkAnti(f,small,A.N,Q.points)&&m&&checkAnti(f,small,A.N,m),"anti");ck(m.length<=Q.points.length);S.antiChecks++;S.minimalChecks++;if(m.length<Q.points.length)S.greedySuboptimal++;greedyHist[Q.points.length]=(greedyHist[Q.points.length]||0)+1;minimumHist[m.length]=(minimumHist[m.length]||0)+1;
ck(!checkAnti(f,small,A.N,[]));S.tamper++;
}
S.tables.push({n,N:A.N,levels:A.levels,probes:A.probes,rawProbes:R.probes,histogram:{0:hist[0],1:hist[1],2:hist[2],">=3":hist[3]},gaps,greedyHist,minimumHist})}
return {status:"PASS",stats:S,scope:"B2 fan-in-two DAG, free constants and inputs, explicit semantic state sets; exact bounded MCSP and finite anti-checker over distinct functions, not succinct circuit count nor asymptotic magnification"};
}
if(require.main===module)console.log(JSON.stringify(metaCampaign(),null,2));
module.exports=metaCampaign(true);
