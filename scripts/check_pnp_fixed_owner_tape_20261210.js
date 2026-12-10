"use strict";
// §155. Fixed one-tape finite control for original exact-one owner events.
// Prepared source wire, not canonical Cook input. Classical DFS/backtracking
// and serial marked-cell transport; reuse §123 binary sweep discipline.
// All execution after wire construction is a lookup in one finite table.
const ck=(b,m)=>{if(!b)throw Error(m)},bit=j=>1n<<BigInt(j);
function compile(local=false){
 const symbols=["_","H","I","E","G0","G1","G2","A0","A1","A2"];
 for(let b=0;b<2;b++)for(let m=0;m<2;m++)symbols.push("B/"+b+"/"+m);
 for(let f=0;f<9;f++)for(let b=0;b<2;b++)for(let m=0;m<2;m++)symbols.push("D/"+f+"/"+b+"/"+m);
 const terminal=new Set(["DONE","EMPTY","FAULT"]);
 function delta(q,s){
  const [k,m,e,v]=q.split("/"),[type,f,b,c]=s.split("/");
  const go=(p,d=0,z=s)=>[p,z,d],bad=()=>go("FAULT"),next=(p,d)=>go(p,d);
  const D=(saved,mark)=>"D/"+f+"/"+saved+"/"+mark;
  switch(k){
   case "boot":if(s==="G0")return go(local?"enter":"find",1,"G1");if(s==="E")return go("DONE");return s==="H"||type==="B"||s==="I"?go(q,1):bad();
   case "enter":return s==="I"?go("find",1):type==="B"?go(q,1):bad();
   case "find":if(s==="A0")return go(local?"home/G/0":"home/T/0",-1,"A1");if(s==="A2"||type==="D")return go(q,1);
    return s==="G0"||s==="E"?go("exhaust",-1):bad();
   case "exhaust":if(s==="G1")return go("parent",-1,"G0");if(s==="A2")return go(q,-1,"A0");return type==="D"||local&&(type==="B"||s==="I")?go(q,-1):bad();
   case "parent":if(s==="G2")return go(local?"parentBank":"parentFind",1,"G1");if(!local&&s==="I")return go("emptyHome",-1);if(local&&s==="H")return go("EMPTY");return type==="D"||s==="A0"||s==="A1"||s==="A2"||local&&(type==="B"||s==="I")?go(q,-1):bad();
   case "parentBank":return s==="I"?go("parentFind",1):type==="B"?go(q,1):bad();
   case "emptyHome":return s==="H"?go("EMPTY"):type==="B"?go(q,-1):bad();
   case "parentFind":if(s==="A1")return go("home/R/0",-1);return s==="A0"||s==="A2"||type==="D"?go(q,1):bad();
   case "home":return s===(local?"G1":"H")?go("bank/"+m+"/"+e,1):s==="_"?bad():go(q,-1);
   case "bank":if(s==="I")return go((local?"resetAlt/":"resetGroup/")+m+"/"+e,1);if(type!=="B"||b!=="0")return bad();
    return go("toGroup/"+m+"/"+e+"/"+f,1,"B/"+f+"/1");
   case "toGroup":if(s===(local?"I":"G1"))return go("toAlt/"+m+"/"+e+"/"+v,1);return s==="E"||s==="_"?bad():go(q,1);
   case "toAlt":if(s==="A1")return go("data/"+m+"/"+e+"/"+v,1);return type==="D"||s==="A0"||s==="A2"?go(q,1):bad();
   case "data":{
    if(type!=="D")return bad();if(c==="1")return go(q,1);
    let old=Number(v),out=m==="R"?Number(b):Math.floor(Number(f)/(old?3:1))%3-1;
    let error=e==="1"||out<0?"1":"0";if(m==="G"){if(out<0)return go("guardFailBack",-1);return go("back/G/0/"+old,-1,D(Number(b),1))}if(out<0)out=old;
    return go("back/"+m+"/"+error+"/"+out,-1,D(m==="R"?0:old,1));
   }
   case "guardFailBack":if(type==="B"&&b==="1")return go("guardFailToI",1,"B/"+f+"/0");return s==="H"||s==="_"?bad():go(q,-1);
   case "guardFailToI":return s==="I"?go("guardFailAlt",1):type==="B"?go(q,1):bad();
   case "guardFailAlt":if(s==="A1")return go("guardFailReset",1);return type==="D"||s==="A0"||s==="A2"?go(q,1):bad();
   case "guardFailReset":if(type==="D")return go(q,1,D(b,0));return s==="A0"||s==="A2"||s==="G0"||s==="E"?go("endAlt/R/0",-1):bad();
   case "back":if(type==="B"&&b==="1")return go("bank/"+m+"/"+e,1,"B/"+v+"/0");return s==="H"||s==="_"?bad():go(q,-1);
   case "resetGroup":if(s==="G1")return go("resetAlt/"+m+"/"+e,1);return s==="E"||s==="_"?bad():go(q,1);
   case "resetAlt":if(s==="A1")return go("resetData/"+m+"/"+e,1);return type==="D"||s==="A0"||s==="A2"?go(q,1):bad();
   case "resetData":if(type==="D")return c==="1"?go(q,1,D(b,0)):bad();
    return s==="A0"||s==="A2"||s==="G0"||s==="E"?go("endAlt/"+m+"/"+e,-1):bad();
   case "endAlt":if(type==="D")return go(q,-1);if(s!=="A1")return bad();
    if(m==="R")return go("find",1,"A2");if(m==="G")return go("home/T/0",-1);if(e==="1")return go("home/R/0",-1);return go(local?"lookNext":"commit",local?1:-1);
   case "lookNext":if(s==="E")return go("DONE");if(s==="G0")return go("copyHome",-1);return type==="D"||s==="A0"||s==="A2"?go(q,1):bad();
   case "copyHome":if(s==="G1")return go("copyBank",1,"G2");return s==="_"||s==="H"?bad():go(q,-1);
   case "copyBank":if(s==="I")return go("copyFinish",1);if(type!=="B"||b!=="0")return bad();return go("copyToChild/"+f,1,"B/"+f+"/1");
   case "copyToChild":if(s==="G0")return go("copyChild/"+m,1);return s==="E"||s==="_"?bad():go(q,1);
   case "copyChild":if(type!=="B")return bad();if(b==="1")return go(q,1);return go("copyBackToParent",-1,"B/"+m+"/1");
   case "copyBackToParent":if(s==="G0")return go("copyBack",-1);return type==="B"?go(q,-1):bad();
   case "copyBack":if(type==="B"&&b==="1")return go("copyBank",1,"B/"+f+"/0");return s==="H"||s==="_"?bad():go(q,-1);
   case "copyFinish":if(s==="G0")return go("copyClear",1,"G1");return s==="E"||s==="_"?bad():go(q,1);
   case "copyClear":if(s==="I")return go("find",1);return type==="B"&&b==="1"?go(q,1,"B/"+f+"/0"):bad();
   case "commit":if(s==="G1")return go("nextGroup",1,"G2");return type==="D"||s==="A0"||s==="A2"?go(q,-1):bad();
   case "nextGroup":if(s==="G0")return go("find",1,"G1");if(s==="E")return go("DONE");return type==="D"||s==="A0"||s==="A1"||s==="A2"?go(q,1):bad();
   default:return bad();
  }
 }
 let states=["boot"],seen=new Set(states),rules=new Map();
 for(let i=0;i<states.length;i++)for(const s of symbols){let r=delta(states[i],s);ck(symbols.includes(r[1])&&[-1,0,1].includes(r[2]),"literal rule");rules.set(states[i]+"|"+s,r);if(!terminal.has(r[0])&&!seen.has(r[0])){seen.add(r[0]);states.push(r[0])}}
 return {symbols,states,rules,entry:"boot"}
}
// Source-derived natural owner order. No answer or marked path supplied.
// Retain old/new scope explicitly. Charge construction separately from
// literal execution; no claim this host construction is already lowered.
function prepare(rows,cols,cap=100000000,local=false){
 let work=0,pay=(n=1)=>{if(work+n>cap)throw "budget";work+=n},W=1+Math.ceil(rows/32);
 try{
 ck(Number.isSafeInteger(rows)&&rows>=1,"rows");
 let all=(1n<<BigInt(rows))-1n,post=Array.from({length:rows},()=>[]),degree=Array(rows).fill(0),owned=new Set(),groups=[],rs=[];
 pay(rows+cols.length+1);
 for(let v=0;v<cols.length;v++){const u=cols[v];pay(W);ck(u>0n&&!(u&~all),"support");let r=[];for(let j=0;j<rows;j++){pay(W);if(u&bit(j)){r.push(j);post[j].push(v);degree[j]++}}rs.push(r)}
 if(degree.some(x=>!x))return {status:"UNSUPPORTED",reason:"uncovered row",work};
 let future=all;
 for(let j=0;j<rows;j++){pay();let vs=[];for(const v of post[j]){pay();if(!owned.has(v))vs.push(v)}if(!vs.length)continue;
  let before=future;for(const v of vs){pay();owned.add(v);for(const r of rs[v]){pay(W);if(--degree[r]===0)future&=~bit(r)}}
  groups.push({j,vs,ret:before&~future,keep:future,before})
 }
 ck(owned.size===cols.length&&future===0n,"complete owners");
 const tape=local?["H"]:["H",...Array(rows).fill("B/0/0"),"I"],slots=[];
 pay(tape.length);
 for(const g of groups){pay();tape.push("G0");if(local){pay(rows+1);tape.push(...Array(rows).fill("B/0/0"),"I")}let a=[];
  for(const v of [-1,...g.vs]){pay();a.push({v,at:tape.length});tape.push("A0");let u=v<0?0n:cols[v];
   for(let j=0;j<rows;j++){pay(W);let b=bit(j),flag=0;
    for(let old=0;old<=1;old++){let ok=(!old||!!(g.before&b))&&!(old&&!!(u&b))&&(!(g.ret&b)||old||!!(u&b))&&(j!==g.j||old===Number(v<0));
     let val=ok?1+Number(!!(g.keep&b)&&(!!old||!!(u&b))):0;flag+=val*(old?3:1)}
    tape.push("D/"+flag+"/0/0")
   }
  }slots.push(a)
 }
 pay();tape.push("E");return {status:"ADMITTED",tape,slots,groups,work,rows,cols:cols.slice()}
 }catch(e){if(e==="budget")return {status:"UNKNOWN",work};throw e}
}
function run(P,Q,cap=100000000){
 ck(Q.status==="ADMITTED"&&Number.isSafeInteger(cap)&&cap>=0,"run admission");
 let tape=Q.tape.slice(),h=0,q=P.entry,steps=0,visits={}; // visits is passive instrumentation only
 while(!["DONE","EMPTY","FAULT"].includes(q)&&steps<cap){
  const r=P.rules.get(q+"|"+tape[h]);ck(r,"finite table");
  visits[q.split("/")[0]]=(visits[q.split("/")[0]]??0)+1;
  tape[h]=r[1];q=r[0];h+=r[2];steps++;ck(h>=0&&h<tape.length,"literal span")
 }
 if(q==="FAULT")throw Error("machine fault "+h+" "+tape[h]);
 if(q!=="DONE"&&q!=="EMPTY")return {status:"UNKNOWN",steps,cells:tape.length};
 if(q==="EMPTY")return {status:"EMPTY",steps,cells:tape.length,visits};
 let selected=0n,choices=[];
 for(const a of Q.slots){const v=a.filter(x=>tape[x.at]==="A1");ck(v.length===1,"terminal owner");choices.push(v[0].v);if(v[0].v>=0)selected|=bit(v[0].v)}
 let seen=0n;for(let v=0;v<Q.cols.length;v++)if(selected&bit(v)){ck(!(seen&Q.cols[v]),"independent overlap");seen|=Q.cols[v]}
 ck(seen===(1n<<BigInt(Q.rows))-1n,"independent coverage");
 return {status:"WITNESS",steps,cells:tape.length,witness:String(selected),choices,visits}
}
function campaign(D){
 const P=compile(),L=compile(true);let seed=155,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 let cases=0,unsupported=0,positive=0,empty=0,steps=0,refusals=0,rollbacks=0,scales=[];
 for(let t=0;t<400;t++){
  const rows=1+rnd(6),cols=Array.from({length:1+rnd(9)},()=>BigInt(1+rnd((1<<rows)-1)));
  const Q=prepare(rows,cols),want=D.liveFold(rows,cols,1000000,{first:true,demand:true});
  if(Q.status!=="ADMITTED"){ck(want.status==="EMPTY","uncovered");unsupported++;continue}
  const z=run(P,Q,20000000);ck(z.status===want.status,"literal truth "+JSON.stringify({rows,cols:cols.map(String),z,want}));
  const l=run(L,prepare(rows,cols,100000000,true),20000000);ck(l.status===z.status&&l.witness===z.witness,"local literal equivalence");
  if(z.status==="WITNESS")positive++;else empty++;
  if(z.visits.parentFind)rollbacks++;
  if(run(P,Q,z.steps-1).status==="UNKNOWN")refusals++;else throw Error("one-step refusal");
  ck(run(P,Q,z.steps).status===z.status,"exact cap");cases++;steps+=z.steps
 }
 for(let [n,d] of [[3,1],[6,1],[9,1],[3,2],[6,2],[9,2],[3,3]]){
  const a=D.coupled(n,d,Array(d).fill(0)),Q=prepare(a.rows,a.cols),z=run(P,Q,90000000);
  if(z.status==="WITNESS"){let want=D.liveFold(a.rows,a.cols,4000000,{first:true,demand:true});ck(want.status==="WITNESS","coupled reference")}
  const local=run(L,prepare(a.rows,a.cols,100000000,true),90000000);if(z.status!=="UNKNOWN")ck(local.status===z.status&&local.witness===z.witness,"local scale equivalence");if(local.status==="WITNESS")ck(D.liveFold(a.rows,a.cols,4000000,{first:true,demand:true}).status==="WITNESS","local scale reference");
  scales.push({n,d,rows:a.rows,cols:a.cols.length,groups:Q.groups.length,setup:Q.work,status:z.status,steps:z.steps,cells:z.cells,local:{status:local.status,steps:local.steps,cells:local.cells}});steps+=z.steps
 }
 return {states:P.states.length,symbols:P.symbols.length,rules:P.rules.size,localStates:L.states.length,localRules:L.rules.size,cases,unsupported,positive,empty,steps,refusals,rollbacks,scales}
}
module.exports={compile,prepare,run,campaign};
if(require.main===module)console.log(JSON.stringify(campaign(require("./check_pnp_ndim_boundary_fabric_20261210.js")),null,2));
