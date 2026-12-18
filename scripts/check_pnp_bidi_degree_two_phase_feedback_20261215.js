"use strict";
// Certified matching/exceptional source-global payment to existing exact phase premise receiver.
function bridge(E,P,C,n,queries,opt={}){
 const bank=C.map((_,j)=>j),packets=[],premises=[],T={queries:0,returned:0,phaseQueries:0,dependencies:0,globalChecks:0};
 for(const a of queries){const q=E.acquire(C,n,a.bank??bank,a.pins??[],{parameter:true,exceptionLimit:opt.exceptionLimit??12,work:opt.matchWork??1000000,reopen:opt.reopen??4});T.queries++;if(q.status==="REFUSED"){const D=E.verifyReturn(C,n,q.cert);const ref="dm:"+packets.length;packets.push(q.cert);premises.push({ref,columns:D});T.returned++;}}
 const verify=ref=>{if(!/^dm:[0-9]+$/.test(ref))throw Error("dependency id");const i=Number(ref.slice(3));if(!packets[i])throw Error("missing matching premise");return E.verifyReturn(C,n,packets[i]);};
 const results=[];
 for(const a of queries){const q=P.acquire(C,n,a.pins??[],a.bank??bank,{exact:true,nodes:opt.phaseNodes??1000,work:opt.phaseWork??1000000,demands:premises,retainCubes:true,cubeLimit:8,cubeExportWork:1000000,prioritizeDependent:true});T.phaseQueries++;let deps=0;const certs=[q.cert,...(q.partial??[])].filter(Boolean),payments=certs.map(c=>{deps+=(c.proof??[]).filter(p=>p.kind==="demand"&&p.ref.startsWith("dm:")).length;return P.verify(C,n,c,verify);});T.dependencies+=deps;results.push({tag:a.tag,status:q.status,T:q.T,dependencies:deps,certs,payments,W:q.W??null});}
 return {packets,premises,results,T};
}
module.exports={bridge};
