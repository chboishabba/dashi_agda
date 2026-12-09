// Johl Brown / DASHI, ChatGPT-assisted. Original E8 parity lattice and Elser–Sloane window retained.
function enumerator(data,receiver){
 const a=receiver(data),{q,sign,eq,dot,mv,P,M,vs,vadd}=a,ok=(b,s)=>{if(!b)throw Error(s)},I=Array.from({length:8},(_,i)=>i),zero=q(0),one=q(1);
 const sub=(x,y)=>vadd([x],vs([y],q(-1)))[0],add=(x,y)=>vadd([x],[y])[0],mul=(x,y)=>vs([x],y)[0],sq=x=>mul(x,x),le=(x,y)=>sign(sub(x,y))<=0,veq=(a,b)=>a.every((x,i)=>eq(x,b[i]));
 const S=data.sourceChart.map(r=>r.map(v=>q(v))),L=data.originalInflationTwice;
 const eye=I.map(i=>I.map(j=>q(+(i===j)))),div=(x,y)=>mul(x,q(y[0]*y[2],-y[1]*y[2],y[0]*y[0]-5n*y[1]*y[1]));
 const inv=S.map((r,i)=>[...r,...eye[i]]);for(const i of I){let j=inv.findIndex((r,j)=>j>=i&&sign(r[i]));ok(j>=0,"chart inverse");[inv[i],inv[j]]=[inv[j],inv[i]];let d=inv[i][i];inv[i]=inv[i].map(x=>div(x,d));for(const k of I)if(k!==i){let t=inv[k][i];inv[k]=inv[k].map((x,j)=>sub(x,mul(t,inv[i][j])))}}const back=inv.map(r=>r.slice(8));
 function floor(t){let lo=-1n,hi=1n;while(sign(sub(t,q(lo)))<0)lo*=2n;while(sign(sub(t,q(hi)))>=0)hi*=2n;while(hi-lo>1n){let j=lo+(hi-lo)/2n;if(sign(sub(t,q(j)))>=0)lo=j;else hi=j}return lo}
 // This radius bound needs only the four signed pair-root inequalities.
 // If m=max |u_i|≤1, norm²≤8. Otherwise 1≤m≤2 and other coordinates
 // ≤2−m; m²+7(2−m)²≤8 on [1,2]. Projection cannot increase norm.
 // Thus the original window has radius at most sqrt(8), without Table II.
 function walkRegion(center,radiusSquared,{policy="closed",nodeLimit=1000000}={},envelopeOnly=false){
  ok(center.length===8&&veq(mv(P,center),center),"physical center required");ok(sign(radiusSquared)>=0,"negative radius");ok(policy==="closed"||policy==="strict","policy");ok(Number.isSafeInteger(nodeLimit)&&nodeLimit>=1,"node limit");
  const internalBound=q(envelopeOnly?16:8),bound=add(radiusSquared,internalBound),candidates=[],stats={nodes:0,lattice:0,physical:0,interior:0,boundary:0,outside:0};let stopped=false;
  // Integer distance bound by binary search; safe enclosing radius.
  let high=1n;while(le(q(high*high),bound))high*=2n;
  let low=0n;while(high-low>1n){let mid=low+(high-low)/2n;if(le(q(mid*mid),bound))low=mid;else high=mid}
  const C=center.map(floor),v=Array(8).fill(0n);
  function walk(i,parity,remaining,sum){
   if(stopped)return;if(++stats.nodes>nodeLimit){stopped=true;return}
   if(i===8){
    if(sum%4n!==0n)return;stats.lattice++;
    const u=v.map(x=>q(x)),p=mv(P,u),y=mv(M,u),delta=vadd(p,vs(center,q(-1)));
    if(!le(dot(delta,delta),radiusSquared))return;stats.physical++;
    if(!le(dot(y,y),internalBound))return;
    const x=mv(back,u);ok(x.every(t=>t[1]===0n&&t[2]===1n)&&veq(mv(S,x),u),"original lattice inverse");
    const point={coordinate:x.map(t=>String(t[0])),source:v.map(String),physical:p.map(t=>t.map(String)),internal:y.map(t=>t.map(String))};
    if(envelopeOnly){candidates.push(point);return}
    const cert=a.classify(y);stats[cert.kind]++;
    if(cert.kind==="outside"||(policy==="strict"&&cert.kind==="boundary"))return;
    candidates.push({...point,kind:cert.kind,certificate:a.serialize(cert)});return;
   }
   let lo=C[i]-high,hi=C[i]+high+1n;if((lo%2n+2n)%2n!==parity)lo++;
   for(let j=lo;j<=hi&&!stopped;j+=2n){
    const cost=sq(sub(q(j),center[i]));if(!le(cost,remaining))continue;v[i]=j;walk(i+1,parity,sub(remaining,cost),sum+j);
   }
  }
  walk(0,0n,bound,0n);walk(0,1n,bound,0n);
  return {complete:!stopped,policy:envelopeOnly?"lex-envelope":policy,stats,candidates:stopped?[]:candidates,reason:stopped?"node limit; no complete result":null};
 }
 // For 0<t<=1/2, ||d(t)|| <= sum(t^j,j=1..4) <=15/16.
 // Any shifted accepted star has ||y|| <= sqrt(8)+15/16 <4.
 // Enumerate ALL candidates in the expanded envelope, not just the
 // unshifted accepted points. The caller must still classify them.
 const enumerate=(center,radiusSquared,options)=>walkRegion(center,radiusSquared,options,false);
 const enumerateEnvelope=(center,radiusSquared,options)=>walkRegion(center,radiusSquared,options,true);
 return {enumerate,enumerateEnvelope,a};
}
function audit(data,receiver){
 const {enumerate,a}=enumerator(data,receiver),{q,mv,P,source}=a,ok=(b,s)=>{if(!b)throw Error(s)},zero=Array(8).fill(q(0));
 const z=enumerate(zero,q(0));ok(z.complete&&z.candidates.length===1&&z.candidates[0].coordinate.every(x=>x==="0"),"origin");
 const shell=enumerate(zero,q(25,0,4));ok(shell.complete&&shell.candidates.length===121&&shell.stats.lattice===241,"original 120 accepted root points plus origin");
 const shifted=mv(P,source(data.orbits[0].representative)),s=enumerate(shifted,q(0));ok(s.complete&&s.candidates.length===1&&s.candidates[0].coordinate.join(",")===data.orbits[0].representative.join(","),"shifted exact accepted point");
 const bad=enumerate(zero,q(25,0,4),{nodeLimit:1});ok(!bad.complete&&bad.candidates.length===0,"limit must not publish partial as complete");
 return {origin:z.stats,shell:shell.stats,acceptedShell:shell.candidates.length,shifted:s.stats,limitControl:true,scope:"exact field bounded enumeration; no kernel acceptance"};
}
const {receiver}=require('./e8_literal_window_receiver.cjs');const fs=require('node:fs'),path=require('node:path');module.exports={enumerator,audit};if(require.main===module)console.log(JSON.stringify(audit(JSON.parse(fs.readFileSync(path.join(__dirname,'../outputs/e8_elser_sloane_window_exact_receipt.json'),'utf8')),receiver),null,2));
