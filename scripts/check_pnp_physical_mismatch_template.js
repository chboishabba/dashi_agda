'use strict';
// Johl Brown / DASHI agent-assisted. Original §60 mismatch template
// and canonical clock/core. Fixed local consumer; host-side template producer
// remains. Synthetic standard tables, not a SAT-decider acceptance.
// Original Cook/Levin and JMD provenance retained.
function templateMachine(C,d){
 const tags=[...new Set(["_","T/I","T/E","T/F","T/v0","T/v1","T/s0","T/s1","T/0","T/1","T/l0","T/l1","T/H0","T/H1","T/C0","T/C1","T/J0","T/J1","T/u","T/m","T/h",...C.data])];
 const full=C.clock.tag("B",2**d-1),initial=C.clock.tag("B",0),go=(q,s,j=0)=>[q,s,j],bad=s=>go("FAULT",s);
 const v=s=>s==="T/v0"||s==="T/v1",sel=s=>s==="T/s0"||s==="T/s1",hole=s=>s==="T/C0"||s==="T/C1";
 const states=["init"],seen=new Set(states),rules=new Map();
 function local(q,s){
  if(q.startsWith("call/")){
   let z=C.rules.get(q.slice(5)+"|"+s);if(!z)return bad(s);
   if(/^done[ANI]$/.test(z[0]))return q.startsWith("call/core:exit")?go("reset/"+z[0].at(-1)+"/findB",z[1],z[2]):bad(s);
   return go("call/"+z[0],z[1],z[2])
  }
  if(q.startsWith("reset/")){
   let [,a,p]=q.split("/"),r=(p,w=s,j=0)=>go("reset/"+a+"/"+p,w,j);
   if(p==="findB")return s===full?r("erase",s,0):s==="T/F"?bad(s):r(p,s,-1);
   if(p==="erase")return s==="_"?r("return",s,-1):r(p,"_",1);
   if(p==="return")return s==="T/F"?r("restore",s,-1):s==="_"?r(p,s,-1):bad(s);
   if(p==="restore"){
    if(s==="T/I")return go("ready"+a,s);
    if(s==="T/l0"||s==="T/l1")return r(p,"T/"+s.at(-1),-1);
    if(s==="T/J0"||s==="T/J1")return r(p,"T/H"+s.at(-1),-1);
    if(s==="T/m")return bad(s);
    return r(p,s,-1)
   }
   return bad(s)
  }
  if(/^ready[ANI]$/.test(q))return s==="T/I"?go("init",s):bad(s);
  let [p,b]=q.split("/");let n=(q,j=0)=>go(q,s,j);
  switch(p){
   case "init":return s==="T/I"?n("seekF",1):bad(s);
   case "seekF":return s==="T/F"?n("putB",1):n(q,1);
   case "putB":return s==="_"?go("putZ",initial,1):bad(s);
   case "putZ":return s==="_"?go("toE","Z",-1):bad(s);
   case "toE":return s==="T/E"?n("scan",1):n(q,-1);
   case "scan":
    if(s==="T/F")return n("entryB",1);
    if(s==="T/0"||s==="T/1")return go("emit/"+s.at(-1),"T/l"+s.at(-1),1);
    if(s==="T/H0"||s==="T/H1")return go("findI","T/C"+s.at(-1),-1);
    return n(q,1);
   case "findI":return s==="T/I"?n("firstSel",1):n(q,-1);
   case "firstSel":return v(s)?go("findHole","T/s"+s.at(-1),1):bad(s);
   case "findHole":return hole(s)?n("index/"+s.at(-1),1):n(q,1);
   case "index":
    if(s==="T/m")return n(q,1);
    if(s==="T/u")return go("advance","T/m",-1);
    if(s==="T/h")return n("read/"+b,-1);
    return bad(s);
   case "advance":return sel(s)?go("nextSel","T/v"+s.at(-1),1):n(q,-1);
   case "nextSel":return v(s)?go("findHole","T/s"+s.at(-1),1):bad(s);
   case "read":return sel(s)?go("complete/"+(Number(b)^Number(s.at(-1))),"T/v"+s.at(-1),1):n(q,-1);
   case "complete":return hole(s)?go("clear/"+b,"T/J"+s.at(-1),1):n(q,1);
   case "clear":return s==="T/m"?go(q,"T/u",1):s==="T/h"?n("emit/"+b,1):bad(s);
   case "emit":return s==="Z"?go("newZ",b,1):n(q,1);
   case "newZ":return s==="_"?go("toE","Z",-1):bad(s);
   case "entryB":return s===initial?n("call/tagBits",1):bad(s);
   default:return bad(s)
  }
 }
 for(let i=0;i<states.length;i++)for(const s of tags){
   const q=states[i],z=local(q,s);
   if(!tags.includes(z[1])||![-1,0,1].includes(z[2]))throw Error("finite transition "+q+" "+s+" "+z);
   if(z[0]!=="FAULT"&&!seen.has(z[0])){seen.add(z[0]);states.push(z[0])}
   rules.set(q+"|"+s,z)
 }
 return {tags,states,rules,entry:"init"}
}
function frame(W,seed){
 const a=["T/I",...Array.from({length:W.width},(_,i)=>"T/v"+Number(seed>>BigInt(i)&1n)),"T/E"];
 for(const x of W.bits){if(typeof x==="number")a.push("T/"+x);else a.push("T/H"+Number(x.neg),...Array(x.i).fill("T/u"),"T/h")}
 return a.concat(["T/F"])
}
function campaign(archive,K,Mix){
 const ck=(x,m)=>{if(!x)throw Error(m)};
 let cases=0,calls=0,bits=0,holes=0,maxSteps=0,maxExtent=0,maxStates=0,maxRules=0,materialized=0,counts={readyA:0,readyN:0,readyI:0};
 const tab=[[[1,1,1],[0,0,0],null],[[1,0,-1],[1,1,1],[0,2,0]]];
 const M={states:2,alphabet:3,blank:2,zero:0,one:1,initial:0,accept:1,step:(q,a)=>tab[q][a]},c=1,d=0,C=archive.canonicalStandardCall(M,c,d),P=templateMachine(C,d);
 maxStates=P.states.length;maxRules=P.rules.size;
 function test(W,x,rounds,materialOnly){
    const B=new Mix.Work(100000000),src=frame(W,x),wantBits=K.materializeTemplate(W,x,B),start=7,end=start+src.length-1;
    let S=new Map([[start-1,"outside"],...src.map((v,i)=>[start+i,v])]),q=P.entry,h=start,steps=0,extent=end,checked=0,round=0;
    let sim=new Map(wantBits.map((v,i)=>[i,v?M.one:M.zero])),v=M.initial,p=0,complete=true;
    for(let i=0;i<c;i++){let z=tab[v][sim.get(p)??M.blank];if(!z){complete=false;break}v=z[0];sim.set(p,z[1]);p+=z[2]}
    let want=!complete?"readyI":v===M.accept?"readyA":"readyN";
    while(round<rounds){
     ck(h>=start&&steps<50000000,"bounded local template "+q);
     if(q==="call/tagBits"&&h===end+2){ck(wantBits.every((v,i)=>S.get(h+i)===String(v))&&S.get(h+wantBits.length)==="Z","exact original Cook template word");checked++;materialized++;bits+=wantBits.length;holes+=W.bits.filter(x=>typeof x!=="number").length;if(materialOnly)break}
     if(/^ready[ANI]$/.test(q)){
      ck(q===want&&h===start&&src.every((v,i)=>S.get(start+i)===v),"exact ready and restored template");
      ck(S.get(start-1)==="outside"&&[...S].every(([i,v])=>i<=end||v==="_"),"scratch retired");
      ck(checked===round+1,"one literal word per call");counts[q]++;round++;calls++;if(round===rounds)break
     }
     const z=P.rules.get(q+"|"+(S.get(h)??"_"));ck(z&&z[0]!=="FAULT","local rule "+q+" "+h+" "+S.get(h));S.set(h,z[1]);q=z[0];h+=z[2];steps++;extent=Math.max(extent,h)
    }
    maxSteps=Math.max(maxSteps,steps);maxExtent=Math.max(maxExtent,extent-start);cases++;
 }
 for(let n=1;n<=2;n++)for(let k=0;k<2**n;k++)for(let b=0;b<2;b++){
   const B=new Mix.Work(100000000),Q=K.compileQuantifiedMerge(n,0,{gates:[],out:0},BigInt(k),b,B),W=K.mismatchCookTemplate(Q,B);
   for(let j=0;j<2**W.width;j++)test(W,BigInt(j),n===1?2:1,n===2&&!(k===0&&b===0&&j===0))
 }
 // Multi-index hole controls, polarity and repeated selector use, plus invalid core result.
 for(let j=0;j<8;j++)test({width:3,bits:[{i:2,neg:false},1,{i:0,neg:true},0,{i:1,neg:false},{i:2,neg:true}]},BigInt(j),2,false);
 test({width:0,bits:[]},0n,1,false);
 return {cases,materialized,calls,bits,holes,counts,maxSteps,maxExtent,maxStates,maxRules}
}
module.exports={templateMachine,frame,campaign};
if(require.main===module){const M=require('./check_pnp_mixed_source_certificate_20261129.js');console.log(JSON.stringify(campaign(require('./check_pnp_terminal_archive_compiler.js'),require('./check_pnp_section103_full_circuit_hit_20261202.js')(M),M)))}
