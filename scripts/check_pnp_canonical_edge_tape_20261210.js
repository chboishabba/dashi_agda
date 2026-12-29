"use strict";
// §161: literal original syntax edge addresses after §160 shared owner ranks.
// Each record is ER (root) or EQ port EU^parentOrdinal EJ.
// Parent ordinals are one-based original preorder syntax positions.
// This is private ingress, not SAT acceptance or complete incidence emission.
const M=require("./check_pnp_fixed_owner_tape_20261210.js"),O=require("./check_pnp_canonical_owner_tape_20261210.js"),C=require("./check_pnp_canonical_cook_cover_20261210.js");
const ck=(b,m)=>{if(!b)throw Error(m)};
function compile(){
 const old=O.compile(),done=["ED2","ED3","ED4","ED5","ED6","ED7"],open=["EO5","EO62","EO61","EO72","EO71"],processed=done.concat(open),active=Array.from({length:6},(_,i)=>"EA"+(i+2));
 const selected=["EK5","EK61","EK6","EK71","EK7"],after={"EK5":"ED5","EK61":"EO61","EK6":"ED6","EK71":"EO71","EK7":"ED7"};
 const finish={"EA2":"ED2","EA3":"ED3","EA4":"ED4","EA5":"EO5","EA6":"EO62","EA7":"EO72"};
 const symbols=old.symbols.concat(processed,active,selected,processed.map(s=>"count/"+s),selected.map(s=>"count/"+s),["ER","EQ","EP0","EP1","EU","EJ"]);
 function delta(q,s){
  const go=(p,d=0,w=s)=>[p,w,d],next=d=>go(q,d),bad=()=>go("FAULT");
  if(old.states.includes(q)){let t=old.rules.get(q+"|"+s);if(!t)return bad();return t[0]==="DONE"?go("edgeScan",t[2],t[1]):t}
  switch(q){
   case "edgeScan":return /^T[2-7]$/.test(s)?go("parent",-1,"EA"+s[1]):s==="E"?go("edgeCleanup",-1):next(1);
   case "parent":
    if(s==="EO5")return go("appendHeader0",1,"EK5");
    if(s==="EO62")return go("appendHeader0",1,"EK61");
    if(s==="EO72")return go("appendHeader0",1,"EK71");
    if(s==="EO61")return go("appendHeader1",1,"EK6");
    if(s==="EO71")return go("appendHeader1",1,"EK7");
    return s==="H"?go("appendRoot",1):next(-1);
   case "appendRoot":return s==="_"?go("rootEnd",-1,"ER"):next(1);
   case "rootEnd":return active.includes(s)?go("edgeScan",1,finish[s]):next(-1);
   case "appendHeader0":return s==="_"?go("port0",1,"EQ"):next(1);
   case "appendHeader1":return s==="_"?go("port1",1,"EQ"):next(1);
   case "port0":return s==="_"?go("edgeHome",-1,"EP0"):bad();
   case "port1":return s==="_"?go("edgeHome",-1,"EP1"):bad();
   case "edgeHome":return s==="H"?go("edgeCount",1):next(-1);
   case "edgeCount":
    if(processed.includes(s))return go("appendRank",1,"count/"+s);
    if(selected.includes(s))return go("appendFinalRank",1,"count/"+s);
    if(active.includes(s)||s==="E")return bad();
    return next(1);
   case "appendRank":return s==="_"?go("edgeHome",-1,"EU"):next(1);
   case "appendFinalRank":return s==="_"?go("appendEnd",1,"EU"):next(1);
   case "appendEnd":return s==="_"?go("edgeRestore",-1,"EJ"):bad();
   case "edgeRestore":
    if(s.startsWith("count/")){let a=s.slice(6);return go(q,-1,after[a]??a)}
    if(active.includes(s))return go(q,-1,finish[s]);
    return s==="H"?go("edgeScan",1):next(-1);
   case "edgeCleanup":return s==="H"?go("DONE",1):done.includes(s)?go(q,-1,"T"+s[2]):open.includes(s)?bad():next(-1);
   default:return bad()
  }
 }
 const states=["boot"],seen=new Set(states),rules=new Map();
 for(let i=0;i<states.length;i++)for(const s of symbols){const t=delta(states[i],s);ck(symbols.includes(t[1])&&[-1,0,1].includes(t[2]),"table");rules.set(states[i]+"|"+s,t);if(!["DONE","FAULT","EMPTY"].includes(t[0])&&!seen.has(t[0])){seen.add(t[0]);states.push(t[0])}}
 return {states,symbols,rules,entry:"boot"}
}
function run(T,w,cap=20000000){
 ck(/^[01]*$/.test(w),"raw input");let tape=new Map([...w].map((s,i)=>[i,s])),q=T.entry,h=0,steps=0,ingress=null,high=Math.max(0,w.length-1);
 while(!["DONE","FAULT","EMPTY"].includes(q)&&steps<cap){let s=tape.get(h)??"_",t=T.rules.get(q+"|"+s);ck(t,"rule");if(t[1]==="_")tape.delete(h);else tape.set(h,t[1]);q=t[0];h+=t[2];steps++;high=Math.max(h,high);if(q==="edgeScan"&&ingress===null)ingress=steps}
 let ranks=null,edges=null;
 if(q==="DONE"){
  ck(h===0&&tape.get(-1)==="H"&&tape.get(w.length)==="E","boundary");
  for(let i=0;i<w.length;i+=3)ck(tape.get(i)==="T"+parseInt(w.slice(i,i+3),2)&&tape.get(i+1)==="P"&&tape.get(i+2)==="P","original tokens");
  ranks=[];edges=[];let i=w.length+1;while(tape.get(i)==="Q"){i++;let n=0;while(tape.get(i)==="U"){n++;i++}ck(n>0&&tape.get(i++)==="J","owner record");ranks.push(n)}
  ck(tape.get(i++)==="ER","root record");edges.push(null);
  while(tape.has(i)){ck(tape.get(i++)==="EQ","edge record");let p=tape.get(i++);ck(p==="EP0"||p==="EP1","edge port");let n=0;while(tape.get(i)==="EU"){n++;i++}ck(n>0&&n<=edges.length&&tape.get(i++)==="EJ","parent ordinal");edges.push([n-1,Number(p[2])])}
  ck([...tape.keys()].every(j=>j>=-1&&j<i),"scratch")
 }
 return {status:q==="DONE"?"EDGES":q==="FAULT"?"MALFORMED":"UNKNOWN",steps,ingress,edgeSteps:ingress===null?null:steps-ingress,ranks,edges,extent:high+2}
}
function campaign(){
 const T=compile(),o={states:T.states.length,symbols:T.symbols.length,rules:T.rules.size,words:0,valid:0,invalid:0,edges:0,occurrences:0,steps:0,edgeSteps:0,caps:0,wide:[]};
 function test(w,cap=true){const p=C.parse(w),z=run(T,w);ck((z.status==="EDGES")===!!p,"strict source "+w);
  if(p){let es=Array(p.nodes.length).fill(null),m=new Map(),r=p.occ.map(v=>{if(!m.has(v))m.set(v,m.size+1);return m.get(v)});
   for(let n of p.nodes)n.kids.forEach((v,i)=>es[v]=[n.id,i]);ck(JSON.stringify(es)===JSON.stringify(z.edges)&&r.join()===z.ranks.join(),"literal original edges");
   let N=w.length,n=p.nodes.length;ck(z.edgeSteps<=32*(N+4)**4&&z.extent<=Math.max(2*N+6,N+4+r.length*(r.length+2)+n*(n+3)),"envelope");
   o.valid++;o.edges+=es.length-1;o.occurrences+=r.length;o.edgeSteps+=z.edgeSteps
  }else o.invalid++;
  if(cap){ck(run(T,w,z.steps-1).status==="UNKNOWN"&&run(T,w,z.steps).status===z.status,"exact cap");o.caps++}o.words++;o.steps+=z.steps;return z
 }
 for(let n=0;n<=10;n++)for(let i=0;i<2**n;i++)test(n?i.toString(2).padStart(n,"0"):"",n<=7);
 let seed=161,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 function gen(d){let t=d?2+rnd(6):2+rnd(3);return t===2?[2,rnd(8)]:t<=4?[t]:t===5?[5,gen(d-1)]:[t,gen(d-1),gen(d-1)]}
 for(let i=0;i<180;i++){let w=C.encode(gen(4));test(w);test(w+"011")}
 for(let n of [4,8,16,24]){let f=[2,0];for(let i=1;i<n;i++)f=[6,f,[2,i%Math.ceil(n/2)]];let w=C.encode(f),z=test(w,false);o.wide.push({n,bits:w.length,steps:z.steps,edgeSteps:z.edgeSteps,extent:z.extent})}
 return o
}
function agdaText(){return M.agdaText(compile()).replaceAll("PNPFixedOwnerTape155","PNPCanonicalEdgeTape161").replace("check_pnp_fixed_owner_tape_20261210.js","check_pnp_canonical_edge_tape_20261210.js").replace("Source-independent prepared-wire machine; NOT terminal SearchCode.","Raw Cook bits to original tokens, owner ranks and parent/port records; private ingress.")}
module.exports={compile,run,campaign,agdaText};
if(require.main===module)console.log(process.argv.includes("--emit-agda")?agdaText():JSON.stringify(campaign(),null,2));
