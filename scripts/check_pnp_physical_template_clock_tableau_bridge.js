'use strict';
// Johl Brown / DASHI agent-assisted. Same-tape symbolic Cook word -> original
// polynomialClockLocal -> tableauProgram ABI. Each hole is one serialized
// bit irrespective of its unary index. No host bit-count or clock input.
function bridge(K,regs){
 const Z="Y/Z",M="Y/M:",go=(q,s,d=0)=>[q,s,d],bad=s=>go("FAULT",s);
 const base=[...new Set(["_","T/I","T/E","T/F","T/v0","T/v1","T/0","T/1","T/H0","T/H1","T/u","T/h",Z,...K.data,"H",...regs.map(r=>"R/"+r),"I","O","u","e","h+","h-","0","1"])];
 const tags=[...base,...base.map(s=>M+s)],alphabet=new Set(base),actions=[],ids=new Map();
 function emit(s,a,next){const key=JSON.stringify([a,next]);if(!ids.has(key)){ids.set(key,actions.length);actions.push({a,next})}return go("seek/"+ids.get(key),M+s,1)}
 function delta(q,s){
  const [p,i,j]=q.split("/"),n=(q,d=0)=>go(q,s,d),id=Number(i);
  if(p==="seek")return s===Z?n("write/"+id+"/0"):n(q,1);
  if(p==="write"){const {a}=actions[id],k=Number(j);return k===a.length?go("back/"+id,Z,-1):go("write/"+id+"/"+(k+1),a[k],1)}
  if(p==="back")return s.startsWith(M)?go(actions[id].next,s.slice(M.length)):n(q,-1);
  if(p==="clk"){
   if(s!=="_"&&!K.data.includes(s))return bad(s);
   const z=K.delta(q.slice(4),s);
   // The donor enumerates unreachable state/symbol combinations as well:
   // never admit an output outside its declared physical alphabet.
   return !z||z[0]==="reject"||!alphabet.has(z[1])?bad(s):go(z[0]==="done"?"clockEnd":"clk/"+z[0],z[1],z[2])
  }
  switch(p){
   case "start":return s==="T/I"?n("findF",1):bad(s);
   case "findF":return s==="T/F"?n("initEnd",1):s==="_"?bad(s):n(q,1);
   case "initEnd":return s==="_"?go("home",Z,-1):bad(s);
   case "home":return s==="T/I"?emit(s,[K.tag("B",0)],"seedSkip"):n(q,-1);
   case "seedSkip":return s==="T/E"?n("bits",1):["T/I","T/v0","T/v1"].includes(s)?n(q,1):bad(s);
   case "bits":
    if(s==="T/F")return emit(s,["E"],"clockDispatch");
    if(s==="T/0"||s==="T/1")return emit(s,[K.tag("0",0)],"nextBit");
    if(s==="T/H0"||s==="T/H1")return emit(s,[K.tag("0",0)],"nextHole");
    return bad(s);
   case "nextBit":return n("bits",1);
   case "nextHole":return n("hole",1);
   case "hole":return s==="T/u"?n(q,1):s==="T/h"?n("bits",1):bad(s);
   case "clockDispatch":return s===Z?go("clockHome","_",-1):n(q,1);
   case "clockHome":return s===K.tag("B",0)?n("clk/"+K.entry):n(q,-1);
   case "clockEnd":return s==="Z"?n("newEnd",1):n(q,1);
   case "newEnd":return s==="_"?go("metaHome",Z,-1):bad(s);
   case "metaHome":return s==="T/I"?emit(s,["H",...regs.map(r=>"R/"+r),"I"],"seedNext"):n(q,-1);
   case "seedNext":return n("seed",1);
   case "seed":return s==="T/v0"||s==="T/v1"?emit(s,["u"],"seedNext"):s==="T/E"?emit(s,["e"],"findClock"):bad(s);
   case "findClock":return s==="E"?n("clockRead",1):n(q,1);
   case "clockRead":return s==="U"?emit(s,["u"],"clockNext"):s==="Z"?emit(s,["e"],"wordHome"):bad(s);
   case "clockNext":return n("clockRead",1);
   case "wordHome":return s==="T/E"?n("word",1):n(q,-1);
   case "word":
    if(s==="T/0"||s==="T/1")return emit(s,[s.slice(2)],"wordNext");
    if(s==="T/H0"||s==="T/H1")return emit(s,[s==="T/H0"?"h+":"h-"],"wordHoleNext");
    return s==="T/F"?emit(s,["O","Z"],"retire"):bad(s);
   case "wordNext":return n("word",1);
   case "wordHoleNext":return n("wordHole",1);
   case "wordHole":return s==="T/u"?emit(s,["u"],"wordHoleNext"):s==="T/h"?emit(s,["e"],"wordNext"):bad(s);
   case "retire":return s===Z?go("tableauHome","_",-1):n(q,1);
   case "tableauHome":return s==="H"?n("DONE"):n(q,-1);
   default:return bad(s)
  }
 }
 const states=["start"],seen=new Set(states),rules=new Map(),all=new Set(tags);
 for(let i=0;i<states.length;i++)for(const s of tags){const z=delta(states[i],s);if(!all.has(z[1]))throw Error("bridge tag "+z[1]);rules.set(states[i]+"|"+s,z);if(!["DONE","FAULT"].includes(z[0])&&!seen.has(z[0])){seen.add(z[0]);states.push(z[0])}}
 return {entry:"start",rules,states,tags,recipes:Object.freeze(actions.map(r=>Object.freeze({a:Object.freeze([...r.a]),next:r.next})))}
}
function run(B,D,S,h,start,full,cap=100000000,meter=false){
 let q="b/"+B.entry,t=0,extent=h,prepared=null,append=null,appends=0,appendRows=0,clockRows=0,bridgeRows=0,tableauRows=0;
 while(!["DONE","FAULT","REJECT","READY"].includes(q)&&t<cap){
  if(h<start)throw Error("prefix");
  const table=q.startsWith("b/")?B:D,z=table.rules.get(q.slice(2)+"|"+(S.get(h)??"_"));
  if(!z)throw Error("rule "+q+" "+S.get(h));
  if(meter){
   if(q.startsWith("b/")){bridgeRows++;if(q.startsWith("b/clk/"))clockRows++}else tableauRows++;
   if(q.startsWith("b/")&&!q.startsWith("b/seek/")&&z[0].startsWith("seek/")){
    if(append)throw Error("nested append");
    const r=B.recipes[Number(z[0].slice(5))];if(!r)throw Error("missing frozen recipe");
    let e=h+1;while(e<=extent&&S.get(e)!=="Y/Z")e++;
    if(e>extent)throw Error("append delimiter");
    append={t,p:h,e,r,want:2*(e-h+r.a.length)+2,old:S.get(h)};
   }
  }
  S.set(h,z[1]);h+=z[2];t++;extent=Math.max(extent,h);
  if(meter&&append&&q.startsWith("b/back/")&&z[0]===append.r.next){
   if(h!==append.p||S.get(h)!==append.old||t-append.t!==append.want||
     S.get(append.e+append.r.a.length)!=="Y/Z"||
     append.r.a.some((v,i)=>S.get(append.e+i)!==v))throw Error("exact marked append correspondence "+JSON.stringify({append,h,t}));
   appends++;appendRows+=append.want;append=null;
  }
  if(q.startsWith("b/")&&z[0]==="DONE"){
   // Observation only: the next physical state is dispatched at the same H.
   prepared=[];let i=h;while(S.get(i)!=="I"&&i<=extent)i++;if(S.get(i)!=="I")throw Error("input boundary");
   for(i++;i<=extent&&S.get(i)!=="O";i++)prepared.push(S.get(i));
   if(S.get(i)!=="O")throw Error("output boundary");
   q=full?"d/"+D.entry:"READY"
  }else q=["DONE","FAULT","REJECT"].includes(z[0])?z[0]:q.slice(0,2)+z[0]
 }
 let out=[];
 if(q==="DONE"){let i=h;while(S.get(i)!=="O"&&i<=extent)i++;for(i++;i<=extent&&S.get(i)!=="Z";i++)out.push(S.get(i))}
 return {q,prepared,out,steps:t,extent:extent-start,...(meter?{meter:{appends,appendRows,clockRows,bridgeRows,tableauRows,pending:!!append}}:{})}
}
function campaign(A,V,J,Tab,T,G,P,GB,K,Mix){
 const ck=(x,m)=>{if(!x)throw Error(m)};
 const M={states:2,alphabet:3,blank:2,zero:0,one:1,initial:0,accept:1,step(q,a){return q===0?a===0?[1,1,1]:a===1?[0,0,-1]:null:null}};
 const td=Tab.tableauProgram(J.assembler,M),D=V.compiler(td.program,td.regs,td.io);
 let cases=0,bitChecks=0,clockMarkers=0,fullTableaux=0,comparisons=0,maxSteps=0,maxExtent=0;
 function test(W,c,d,full,S=null,h=7,start=7){
  const B=bridge(A.polynomialClockLocal(c,d),td.regs);
  if(S===null)S=new Map([[start-1,"outside"],...T.frame(W,0n).map((s,i)=>[h+i,s])]);
  const time=c*(W.bits.length+1)**d,z=run(B,D,S,h,start,full);
  ck(z.q===(full?"DONE":"READY"),"clock/tableau bridge "+JSON.stringify({c,d,time,q:z.q,steps:z.steps}));
  ck(JSON.stringify(z.prepared)===JSON.stringify(Tab.tableauInput(W,time)),"exact symbolic tableau ABI");
  ck(S.get(start-1)==="outside","outside");
  if(full){
   const F=Tab.parseCNF(z.out),nv=W.width+1+(time+1)*(M.states+(M.alphabet+1)*(2*time+1));
   for(let seed=0n;seed<1n<<BigInt(W.width);seed++){
    const B0=new Mix.Work(10000000),C=K.compile({step:(q,a)=>{let r=M.step(q,a);return r===null?null:[...r,false]}},M.states,1,0,time,B0,true,M.alphabet,"template-clock-nonaccept",{...W,blank:M.blank,zero:M.zero,one:M.one,initial:M.initial,accept:M.accept});
    ck(Tab.propagation(F,seed,W.width,nv)===Mix.valid(C.F,C.extend(seed).x),"actual tableau predicate");comparisons++
   }fullTableaux++
  }
  cases++;bitChecks+=W.bits.length;clockMarkers+=time;maxSteps=Math.max(maxSteps,z.steps);maxExtent=Math.max(maxExtent,z.extent)
 }
 const W={width:2,bits:[{i:1,neg:false},{i:0,neg:true},1]};
 test(W,1,0,true);test(W,2,2,false);test({width:0,bits:[]},1,0,true);
 const gd=G.gateProgram(J.assembler,true,true),GP=V.compiler(gd.program,gd.regs,gd.io),CP=P.producer(A.cookCNFLocal(),false),C=GB.compose(GP,CP);
 const start=7,S=new Map([[start-1,"outside"],...GP.frame(G.gateInput(1,0,0n,0,{gates:[],out:0})).map((s,i)=>[start+i,s])]);
 let q=C.entry,h=start,t=0,prepared;
 while(!["DONE","FAULT","REJECT"].includes(q)&&t<100000000){
  ck(h>=start,"gate prefix");
  if(q==="p/"+CP.entry&&prepared===undefined){prepared=[];for(let i=h;S.get(i)!==undefined&&S.get(i)!=="_";i++)prepared.push(S.get(i))}
  const z=C.delta(q,S.get(h)??"_");S.set(h,z[1]);q=z[0];h+=z[2];t++
 }
 ck(q==="DONE","gate stage");const F=Tab.parseCNF(prepared.slice(prepared.indexOf("B")+1,-1)),B0=new Mix.Work(10000000),Q=K.compileQuantifiedMerge(1,0,{gates:[],out:0},0n,0,B0),actual=K.mismatchCookTemplate({D:{F,selectorInputs:Q.D.selectorInputs}},B0);
 test(actual,1,0,true,S,h,start);
 return {cases,bitChecks,clockMarkers,fullTableaux,comparisons,maxSteps,maxExtent,gateStageSteps:t}
}

 // Exact source-meter controls over original template ABI, including
 // fixed high degree and actual marked return. Only observed tables run.
 function bridgeRowMeterCampaign(A,V,J,Tab,T,Meter){
  const ck=(x,m)=>{if(!x)throw Error(m)};
  const M={states:2,alphabet:3,blank:2,zero:0,one:1,initial:0,accept:1,step(q,a){return [1,a,0]}};
  const td=Tab.tableauProgram(J.assembler,M),D=V.compiler(td.program,td.regs,td.io);
  let cases=[];
  for(const [W,c,d,full] of [
   [{width:0,bits:[]},1,0,true],
   [{width:1,bits:[{i:0,neg:false},1]},1,0,true],
   [{width:2,bits:[{i:1,neg:false},{i:0,neg:true},1]},2,2,false],
   [{width:1,bits:[0]},1,9,false]
  ]){
   const B=bridge(A.polynomialClockLocal(c,d),td.regs),start=7,S=new Map([[6,"outside"],...T.frame(W,0n).map((s,i)=>[start+i,s])]);
   const time=c*(W.bits.length+1)**d,z=run(B,D,S,start,start,full,100000000,true),m=z.meter;
   ck(z.q===(full?"DONE":"READY")&&!m.pending,"bridge terminal");
   ck(JSON.stringify(z.prepared)===JSON.stringify(Tab.tableauInput(W,time)),"original prepared ABI");
   ck(BigInt(m.clockRows)===A.polynomialClockExactSteps(c,d,W.bits.length),"clock exact meter");
   ck(m.bridgeRows+m.tableauRows===z.steps&&m.appendRows+m.clockRows<=m.bridgeRows,"row conservation");
   if(full){const v=Meter.sourceMeter(td,z.prepared);ck(v.q==="DONE"&&v.steps===m.tableauRows&&JSON.stringify(v.out)===JSON.stringify(z.out),"tableau source meter")}
   ck(S.get(6)==="outside","outside");
   cases.push({width:W.width,L:W.bits.length,c,d,time,full,steps:z.steps,extent:z.extent,...m})
  }
  return {cases,rows:cases.reduce((a,b)=>a+b.steps,0),appends:cases.reduce((a,b)=>a+b.appends,0),appendRows:cases.reduce((a,b)=>a+b.appendRows,0),clockRows:cases.reduce((a,b)=>a+b.clockRows,0)}
 }

module.exports={bridge,run,campaign,bridgeRowMeterCampaign};
if(require.main===module){const Mix=require("./check_pnp_mixed_source_certificate_20261129.js");console.log(JSON.stringify(campaign(require("./check_pnp_terminal_archive_compiler.js"),require("./check_pnp_physical_selector_decode.js"),require("./check_pnp_physical_tableau_join.js"),require("./check_pnp_physical_clocked_tableau.js"),require("./check_pnp_physical_mismatch_template.js"),require("./check_pnp_physical_gate_cnf.js"),require("./check_pnp_physical_nested_template_producer.js"),require("./check_pnp_physical_gate_template_bridge.js"),require("./check_pnp_section103_full_circuit_hit_20261202.js")(Mix),Mix)))}
