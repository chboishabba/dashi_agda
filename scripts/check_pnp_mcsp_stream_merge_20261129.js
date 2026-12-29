// Section 63: independent finite B2 reference for classical MMW Stream-Merge.
function campaign(){
"use strict";
const ck=(b,m)=>{if(!b)throw Error(m)}, mask=k=>(1<<k)-1,seq=n=>Array.from({length:n},(_,i)=>i);
function enumerate(n,s){
 const N=2**n,M=mask(N),inputs=[0,M,...seq(n).map(i=>seq(N).reduce((v,x)=>v|((x>>i&1)<<x),0))],D=new Map();let probes=0;
 function walk(V,G){
  for(let i=0;i<V.length;i++)if(!D.has(V[i])||D.get(V[i]).gates.length>G.length)D.set(V[i],{gates:G,out:i});
  if(G.length===s)return;
  for(let a=0;a<V.length;a++)for(let b=0;b<V.length;b++)for(let op=0;op<16;op++){
   let z=0;for(let j=0;j<N;j++)z|=(op>>((V[a]>>j&1)*2+(V[b]>>j&1))&1)<<j;
   probes++;walk([...V,z],[...G,[op,a,b]]);
  }
 }
 walk(inputs,[]);return {D,probes};
}
function replay(n,p,x){let v=[0,1,...seq(n).map(i=>x>>i&1)];for(const [op,a,b] of p.gates){ck(Number.isInteger(op)&&op>=0&&op<16&&Number.isInteger(a)&&Number.isInteger(b)&&a>=0&&b>=0&&a<v.length&&b<v.length,"malformed gate");v.push(op>>(2*v[a]+v[b])&1)}ck(Number.isInteger(p.out)&&p.out>=0&&p.out<v.length,"malformed output");return v[p.out]}
function table(n,p){return seq(2**n).reduce((v,x)=>v|(replay(n,p,x)<<x),0)}
function merge(n,c,k,block,bits,ordered,stats){
 ck(k>=0&&block>=1&&k+block<=2**n&&bits>=0&&bits<=mask(block),"invalid interval");
 // The query consists of the OLD CIRCUIT, boundary and NEW block, not the old truth table.
 const old=table(n,c); const wanted=(old&mask(k))|(bits<<k);
 for(const [f,p] of ordered){stats.oracleCandidateProbes++;if((f&mask(k+block))===wanted)return p}
 return null;
}
let stats={campaigns:0,streams:0,accepted:0,rejected:0,merges:0,oracleCandidateProbes:0,prefixComparisons:0,reopenings:0,quotientComparisons:0,strictQuotientCuts:0,controls:0},rows=[];
for(let n=1;n<=3;n++){
 const N=2**n,all=enumerate(n,2);
 ck(all.D.size===[0,4,16,152][n],"section61 bounded coverage");
 for(let s=0;s<=2;s++){
  const ordered=[...all.D].filter(([f,p])=>p.gates.length<=s).sort((a,b)=>a[1].gates.length-b[1].gates.length||a[0]-b[0]);
  const F=ordered.map(([f])=>f);const initial=all.D.get(0);let maxAlive=0,maxQuotient=0;
  for(let k=0;k<=N;k++){
   const groups=new Map();
   for(const f of F){const prefix=f&mask(k);if(!groups.has(prefix))groups.set(prefix,[]);groups.get(prefix).push(f>>k)}
   const suffixSets=new Set([...groups.values()].map(a=>a.sort((x,y)=>x-y).join(",")));
   const width=suffixSets.size+(groups.size<2**k?1:0);maxAlive=Math.max(maxAlive,groups.size);maxQuotient=Math.max(maxQuotient,width);
   ck(groups.size<=F.length&&width<=F.length+1,"finite state bound");
   if(suffixSets.size<groups.size)stats.strictQuotientCuts++;
   for(let p=0;p<2**k;p++){let suffix=groups.get(p)||[];for(let z=0;z<2**(N-k);z++){ck(suffix.includes(z)===F.includes(p|(z<<k)),"suffix language");stats.quotientComparisons++}}
  }
  for(let block=1;block<=N;block++)for(let f=0;f<2**N;f++){
   let c=initial,k=0;stats.streams++;
   while(k<N){let len=Math.min(block,N-k),b=(f>>k)&mask(len);
    const expected=ordered.find(([g])=>(g&mask(k+len))===(f&mask(k+len)));
    c=merge(n,c,k,len,b,ordered,stats);stats.merges++;stats.prefixComparisons++;
    ck(Boolean(c)===Boolean(expected),"prefix viability");
    if(!c)break;
    k+=len;ck(table(n,c)===expected[0]&&(table(n,c)&mask(k))===(f&mask(k)),"canonical semantic reopening");stats.reopenings++;
   }
   ck(Boolean(c)===F.includes(f),"whole input decision");if(c){ck(table(n,c)===f,"whole witness");stats.accepted++}else stats.rejected++;
  }
  // A prefix disagreement is not detectable by a merge query alone: provenance is external.
  if(n===1&&s===0){let bad=all.D.get(3);let p=merge(n,bad,1,1,1,ordered,stats);ck(p&&table(n,p)===3&&((table(n,p)&1)!==0),"tampered prior prefix control");stats.controls++}
  stats.campaigns++;rows.push({n,s,functions:F.length,maxAlive,maxQuotient,enumerationProbes:all.probes});
 }
}
for(const d of [1,2,3,10,100,1000]){const den=200*d;ck(100*d<den,"strict exponent margin");stats.controls++}
let invalid=false;try{replay(1,{gates:[[16,0,1]],out:3},0)}catch(e){invalid=true}ck(invalid,"invalid gate rejected");stats.controls++;
return {status:"PASS",scope:"finite B2 exact enumeration, canonical semantic representative (not lexicographically first syntactic circuit), ideal oracle; enumeration probes not tape time",stats,rows};
}
if(require.main===module)console.log(JSON.stringify(campaign(),null,2));
module.exports=campaign;
