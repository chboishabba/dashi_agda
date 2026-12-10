"use strict";
// §162 literal local truth alternatives and ordered owner/edge row allocation.
// Actual §158 source schedule. Numeric endpoint join still host-side.
const M=require("./check_pnp_fixed_owner_tape_20261210.js"),E=require("./check_pnp_canonical_edge_tape_20261210.js"),C=require("./check_pnp_canonical_cook_cover_20261210.js");
const ck=(b,m)=>{if(!b)throw Error(m)};
const tables={2:["00","11"],3:["0"],4:["1"],5:["10","01"],6:["000","001","010","111"],7:["000","101","110","111"],8:["0","1"],9:["11"]};
const ports={2:["GV"],3:[],4:[],5:["GE0"],6:["GE0","GE1"],7:["GE0","GE1"],8:[],9:["GR"]};
const kinds=[2,3,4,5,6,7,8,9],edge=["GV","GE0","GE1","GR"];
function compile(){
 const old=E.compile(),os=new Set(old.states),terminal=new Set(["DONE","FAULT","EMPTY"]);
 const rec=t=>["GH","GT"+t,...tables[t].map(a=>"GA"+a),...ports[t],"GJ"];
 const symbols=old.symbols.concat(["GH","GJ","GU","GF","GB","GS","GZ"],edge,edge.map(s=>"done/"+s),kinds.map(t=>"GT"+t),kinds.slice(0,6).map(t=>"GD"+t),[...new Set(kinds.flatMap(t=>tables[t].map(a=>"GA"+a)))]);
 ck(new Set(symbols).size===symbols.length,"alphabet collision");
 function delta(q,s){
  if(os.has(q)){let r=old.rules.get(q+"|"+s);if(!r)return ["FAULT",s,0];return r[0]==="DONE"?["g162/gateScan",r[1],r[2]]:r}
  ck(q.startsWith("g162/"),"private namespace");
  const [k,a,b]=q.slice(5).split("/"),g=(p,d=0,w=s)=>[terminal.has(p)?p:"g162/"+p,w,d],next=d=>[q,s,d],bad=()=>g("FAULT");
  if(k==="emit"){let t=Number(a),i=Number(b),r=rec(t);if(s!=="_")return bad();
   return i+1<r.length?g("emit/"+t+"/"+(i+1),1,r[i]):g(t<=7?"gateHome":t===8?"rankHome":"gateFinish",-1,r[i])
  }
  switch(k){
   case "gateScan":return /^T[2-7]$/.test(s)?g("append/"+s[1],1,"GD"+s[1]):s==="E"?g("rankStart",1):next(1);
   case "append":return s==="_"?g("emit/"+a+"/0"):next(1);
   case "gateHome":return s==="H"?g("gateScan",1):next(-1);
   case "rankHome":return s==="E"?g("rankStart",1):next(-1);
   case "rankStart":return s==="Q"?g("rankDigit/0",1):s==="ER"?g("appendPin",1):bad();
   case "rankDigit":if(s==="GU")return next(1);
    if(s==="U")return g("rankSkip/1",1,"GU");
    if(s==="J")return g("rankNext/"+a,1);
    return bad();
   case "rankSkip":return s==="J"?g("rankNext/"+a,1):s==="U"||s==="GU"?next(1):bad();
   case "rankNext":return s==="Q"?g("rankDigit/"+a,1):s==="ER"?g(a==="1"?"appendVar":"appendPin",1):bad();
   case "appendVar":return s==="_"?g("emit/8/0"):next(1);
   case "appendPin":return s==="_"?g("emit/9/0"):next(1);
   case "gateFinish":return s==="H"?g("rowScan",1):s==="GU"?g(q.slice(5),-1,"U"):/^GD[2-7]$/.test(s)?g(q.slice(5),-1,"T"+s[2]):next(-1);
   case "rowScan":return s==="GH"?g("rowAppend",1,"GF"):s==="_"?g("edgeRowHome",-1):next(1);
   case "rowAppend":return s==="_"?g("rowHome",-1,"GB"):next(1);
   case "rowHome":return s==="H"?g("rowScan",1):next(-1);
   case "edgeRowHome":return s==="H"?g("edgeRowScan",1):next(-1);
   case "edgeRowScan":return edge.includes(s)?g("edgeRowAppend/"+s,1,"GS"):s==="_"?g("restoreRows",-1):next(1);
   case "edgeRowAppend":return s==="_"?g("edgeRowSecond/"+a,1,"GZ"):next(1);
   case "edgeRowSecond":return s==="_"?g("edgeRowReturn/"+a,-1,"GZ"):bad();
   case "edgeRowReturn":return s==="GS"?g("edgeRowScan",1,"done/"+a):next(-1);
   case "restoreRows":return s==="H"?g("DONE",1):s==="GF"?g("restoreRows",-1,"GH"):s.startsWith("done/")?g("restoreRows",-1,s.slice(5)):next(-1);
   default:return bad()
  }
 }
 const states=["boot"],seen=new Set(states),rules=new Map();
 for(let i=0;i<states.length;i++)for(const s of symbols){let t=delta(states[i],s);ck(symbols.includes(t[1])&&[-1,0,1].includes(t[2]),"rule "+t);rules.set(states[i]+"|"+s,t);if(!terminal.has(t[0])&&!seen.has(t[0])){seen.add(t[0]);states.push(t[0])}}
 return {states,symbols,rules,entry:"boot"}
}
function run(T,w,cap=20000000){
 ck(/^[01]*$/.test(w),"raw input");let tape=new Map([...w].map((s,i)=>[i,s])),q=T.entry,h=0,steps=0,ingress=null,high=Math.max(0,w.length-1),fault=null;
 while(!["DONE","FAULT","EMPTY"].includes(q)&&steps<cap){let s=tape.get(h)??"_",t=T.rules.get(q+"|"+s);ck(t,"table");if(t[0]==="FAULT")fault=[q,s,h];if(t[1]==="_")tape.delete(h);else tape.set(h,t[1]);q=t[0];h+=t[2];steps++;high=Math.max(h,high);if(q==="g162/gateScan"&&ingress===null)ingress=steps}
 let owners=null,rowCount=null,ranks=null,edges=null;
 if(q==="DONE"){
  ck(h===0&&tape.get(-1)==="H"&&tape.get(w.length)==="E","endpoint");
  for(let i=0;i<w.length;i+=3)ck(tape.get(i)==="T"+parseInt(w.slice(i,i+3),2)&&tape.get(i+1)==="P"&&tape.get(i+2)==="P","original tokens");
  let i=w.length+1;ranks=[];edges=[];while(tape.get(i)==="Q"){i++;let n=0;while(tape.get(i)==="U"){i++;n++}ck(tape.get(i++)==="J"&&n>0,"rank");ranks.push(n)}
  ck(tape.get(i++)==="ER","root");edges.push(null);
  while(tape.get(i)==="EQ"){i++;let p=tape.get(i++);ck(p==="EP0"||p==="EP1","port");let n=0;while(tape.get(i)==="EU"){i++;n++}ck(tape.get(i++)==="EJ"&&n>0,"edge");edges.push([n-1,Number(p[2])])}
  owners=[];while(tape.get(i)==="GH"){i++;let type=tape.get(i++);ck(/^GT[2-9]$/.test(type),"gate");let alternatives=[],ports=[];while(/^GA[01]+$/.test(tape.get(i)??""))alternatives.push(tape.get(i++).slice(2));while(edge.includes(tape.get(i)))ports.push(tape.get(i++));ck(tape.get(i++)==="GJ","owner end");owners.push({type:Number(type[2]),alternatives,ports})}
  let count=0;while(tape.get(i)==="GB"){i++;count++}ck(count===owners.length,"owner row count");
  let edgeRows=0;while(tape.get(i)==="GZ"){i++;edgeRows++}ck(edgeRows===2*owners.reduce((a,g)=>a+g.ports.length,0),"edge row count");
  rowCount=count+edgeRows;ck([...tape.keys()].every(j=>j>=-1&&j<i),"scratch");
 }
 return {status:q==="DONE"?"ROWS":q==="FAULT"?"MALFORMED":"UNKNOWN",steps,ingress,gateSteps:ingress===null?null:steps-ingress,owners,rowCount,ranks,edges,extent:high+2,fault}
}
function check(w,z){
 const Q=C.lower(w);ck(Q.status!=="MALFORMED","reference");
 ck(z.owners.length===Q.N.length&&z.rowCount===Q.rows,"row count");
 const m=new Map(),r=Q.p.occ.map(v=>{if(!m.has(v))m.set(v,m.size+1);return m.get(v)});ck(z.ranks.join()===r.join(),"rank retention");
 let parent=Array(Q.p.nodes.length).fill(null);for(const n of Q.p.nodes)n.kids.forEach((v,i)=>parent[v]=[n.id,i]);ck(JSON.stringify(parent)===JSON.stringify(z.edges),"parent retention");
 let edges=[],occ=0;
 for(let i=0;i<z.owners.length;i++){const g=z.owners[i];ck(g.type===Q.N[i].t,"type");
  for(const port of g.ports){let b,p=0;if(port==="GV")b=z.edges.length+z.ranks[occ++]-1;else if(port==="GR")b=0;else{p=Number(port[2]);b=z.edges.findIndex(a=>a&&a[0]===i&&a[1]===p);ck(b>=0,"child")};edges.push({a:i,b,port:p,r:z.owners.length+2*edges.length})}
 }
 ck(JSON.stringify(edges)===JSON.stringify(Q.edges),"original numeric edge schedule");
 let cols=[],trueCol=new Map();
 for(let i=0;i<z.owners.length;i++)for(const a of z.owners[i].alternatives){let out=Number(a[0]),args=[...a.slice(1)].map(Number),mask=1n<<BigInt(i);for(const e of edges){if(e.a===i)mask|=1n<<BigInt(e.r+1-args[e.port]);if(e.b===i)mask|=1n<<BigInt(e.r+out)}if(z.owners[i].type===8&&out)trueCol.set(i,cols.length);cols.push(mask)}
 ck(cols.length===Q.cols.length&&cols.every((v,i)=>v===Q.cols[i]),"exact original incidence join");
 ck(z.ranks.map(r=>trueCol.get(z.edges.length+r-1)).join()===Q.occurrenceColumns.join(),"original output address");
 return {columns:cols.length,edges:edges.length}
}
function campaign(){
 const T=compile(),o={states:T.states.length,symbols:T.symbols.length,rules:T.rules.size,words:0,valid:0,invalid:0,rows:0,columns:0,edges:0,steps:0,gateSteps:0,caps:0,wide:[]};
 function test(w,cap=true){const p=C.parse(w),z=run(T,w);ck((z.status==="ROWS")===!!p,"strict "+w+" "+JSON.stringify(z));
 if(p){let a=check(w,z);o.valid++;o.rows+=z.rowCount;o.columns+=a.columns;o.edges+=a.edges;o.gateSteps+=z.gateSteps;ck(z.gateSteps<=64*(w.length+4)**4,"gate bound")}else o.invalid++;
 if(cap){ck(run(T,w,z.steps-1).status==="UNKNOWN"&&run(T,w,z.steps).status===z.status,"cap");o.caps++}o.words++;o.steps+=z.steps;return z}
 for(let n=0;n<=9;n++)for(let i=0;i<2**n;i++)test(n?i.toString(2).padStart(n,"0"):"",n<=7);
 let seed=162,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 function gen(d){let t=d?2+rnd(6):2+rnd(3);return t===2?[2,rnd(8)]:t<=4?[t]:t===5?[5,gen(d-1)]:[t,gen(d-1),gen(d-1)]}
 for(let i=0;i<160;i++){let w=C.encode(gen(4));test(w);test(w+"011")}
 for(let n of [4,8,16,24]){let f=[2,0];for(let i=1;i<n;i++)f=[6,f,[2,i%Math.ceil(n/2)]];let w=C.encode(f),z=test(w,false);o.wide.push({n,bits:w.length,steps:z.steps,gateSteps:z.gateSteps,rows:z.rowCount,extent:z.extent})}
 return o
}
function agdaText(){return M.agdaText(compile()).replaceAll("PNPFixedOwnerTape155","PNPCanonicalGateSchedule162").replace("check_pnp_fixed_owner_tape_20261210.js","check_pnp_canonical_gate_schedule_20261210.js").replace("Source-independent prepared-wire machine; NOT terminal SearchCode.","Raw Cook bits to actual owner alternatives and ordered incidence row schedule; private ingress.")}
module.exports={compile,run,check,campaign,agdaText};
if(require.main===module)console.log(process.argv.includes("--emit-agda")?agdaText():JSON.stringify(campaign(),null,2));
