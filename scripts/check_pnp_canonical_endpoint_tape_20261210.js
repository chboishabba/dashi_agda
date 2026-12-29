"use strict";
// §163: literal numerical endpoint join in original §158 outgoing order.
// Raw Cook bits -> §162 schedule -> one-based (parent,port,child) records.
// Row pair ordinal implicit in record order. Column-incidence materialization
// and prepared acquisition wire are still separate stages.
const M=require("./check_pnp_fixed_owner_tape_20261210.js"),G=require("./check_pnp_canonical_gate_schedule_20261210.js"),C=require("./check_pnp_canonical_cook_cover_20261210.js");
const ck=(b,m)=>{if(!b)throw Error(m)};
function compile(){
 const old=G.compile(),os=new Set(old.states),term=new Set(["DONE","FAULT","EMPTY"]),ports=["GV","GE0","GE1","GR"];
 const extra=["JH","JD","JC","JF","JA","JB","JP0","JP1","JU","JM","JS","JT","JQ","JE","Jskip","Jmatch","JER","JEC","JES","JEM","Jused","Jvar","JUV","Jnew","Jold",...ports.map(s=>"jdone/"+s),...ports.map(s=>"jactive/"+s)];
 const symbols=old.symbols.concat(extra);ck(new Set(symbols).size===symbols.length,"alphabet collision");
 function delta(q,s){
  if(os.has(q)){let r=old.rules.get(q+"|"+s);return !r?["FAULT",s,0]:r[0]==="DONE"?["j163/scan",r[1],r[2]]:r}
  const [k,a,b]=q.slice(5).split("/"),g=(p,d=0,w=s)=>[term.has(p)?p:"j163/"+p,w,d],next=d=>[q,s,d],bad=()=>g("FAULT");
  switch(k){
   case "scan":return s==="GH"?g("owner",1,"JH"):s==="_"?g("clean",-1):next(1);
   case "owner":return ports.includes(s)?g("append/"+s,1,"jactive/"+s):s==="GJ"?g("close",-1):next(1);
   case "close":return s==="JH"?g("scan",1,"JD"):next(-1);
   case "append":return s==="_"?g("parentHome/"+a,-1,"Jnew"):next(1);
   case "parentHome":return s==="H"?g("parentCount/"+a,1):next(-1);
   case "parentCount":return s==="JD"?g("parentDigit/"+a,1,"JC"):s==="JH"?g("lastParent/"+a,1,"JF"):next(1);
   case "parentDigit":return s==="_"?g("parentHome/"+a,-1,"JU"):next(1);
   case "lastParent":return s==="_"?g("port/"+a,1,"JU"):next(1);
   case "port":return s==="_"?g("parentRestore/"+a,-1,a==="GE1"?"JP1":"JP0"):bad();
   case "parentRestore":return s==="H"?g(a==="GR"?"rootAppend":a==="GV"?"varFind":"findEQ/"+a,1):s==="JC"?g("parentRestore/"+a,-1,"JD"):s==="JF"?g("parentRestore/"+a,-1,"JH"):next(-1);
   case "rootAppend":return s==="_"?g("end/GR",1,"JU"):next(1);
   // Select first unconsumed occurrence-rank record, in original order.
   case "varFind":return s==="Q"?g("varHome",-1,"Jvar"):s==="ER"?bad():next(1);
   case "varHome":return s==="H"?g("varBase",1):next(-1);
   case "varBase":return s==="ER"?g("varBaseDigit",1,"JER"):s==="EQ"?g("varBaseDigit",1,"JEC"):s==="GH"||s==="JH"||s==="JD"?g("varRankHome",-1):next(1);
   case "varBaseDigit":return s==="_"?g("varHome",-1,"JU"):next(1);
   case "varRankHome":return s==="Jvar"?g("varRank",1):next(-1);
   case "varRank":return s==="JUV"?next(1):s==="U"?g("varDigit",1,"JUV"):s==="J"?g("varRestore",-1):bad();
   case "varDigit":return s==="_"?g("varRankHome",-1,"JU"):next(1);
   case "varRestore":return s==="H"?g("varFinish",1):s==="JUV"?g("varRestore",-1,"U"):s==="Jvar"?g("varRestore",-1,"Jused"):next(-1);
   case "varFinish":return s==="_"?g("end/GV"):s==="JER"?g("varFinish",1,"ER"):s==="JEC"?g("varFinish",1,"EQ"):next(1);
   // Match the original parent ordinal and requested input port in EQ.
   case "findEQ":return s==="EQ"?g("testPort/"+a,1,"JQ"):s==="GH"||s==="JD"||s==="JH"?bad():next(1);
   case "testPort":return s===(a==="GE1"?"EP1":"EP0")?g("compareLeft/"+a,1):g("portMiss/"+a,-1);
   case "portMiss":return s==="JQ"?g("findEQ/"+a,1,"Jskip"):bad();
   case "compareLeft":return s==="JE"?next(1):s==="EU"?g("toRight/"+a,1,"JE"):s==="EJ"?g("checkEnd/"+a,1):bad();
   case "toRight":return s==="Jnew"?g("compareRight/"+a,1):next(1);
   case "compareRight":return s==="JM"?next(1):s==="JU"?g("backLeft/"+a,-1,"JM"):s==="JP0"||s==="JP1"?g("restoreCompare/"+a+"/0",-1):bad();
   case "backLeft":return s==="JQ"?g("testPortAgain/"+a,1):next(-1);
   case "testPortAgain":return s==="EP0"||s==="EP1"?g("compareLeft/"+a,1):bad();
   case "checkEnd":return s==="Jnew"?g("rightEnd/"+a,1):next(1);
   case "rightEnd":return s==="JM"?next(1):s==="JU"?g("restoreCompare/"+a+"/0",-1):s==="JP0"||s==="JP1"?g("restoreCompare/"+a+"/1",-1):bad();
   case "restoreCompare":return s==="JM"?g("restoreCompare/"+a+"/"+b,-1,"JU"):s==="JE"?g("restoreCompare/"+a+"/"+b,-1,"EU"):s==="JQ"?g(b==="1"?"childHome/"+a:"findEQ/"+a,b==="1"?-1:1,b==="1"?"Jmatch":"Jskip"):next(-1);
   // Count all original syntax records up to matched child, including root.
   case "childHome":return s==="H"?g("childCount/"+a,1):next(-1);
   case "childCount":return s==="ER"?g("childDigit/"+a,1,"JER"):s==="EQ"?g("childDigit/"+a,1,"JEC"):s==="Jskip"?g("childDigit/"+a,1,"JES"):s==="Jmatch"?g("childLast/"+a,1,"JEM"):next(1);
   case "childDigit":return s==="_"?g("childHome/"+a,-1,"JU"):next(1);
   case "childLast":return s==="_"?g("childRestore/"+a,-1,"JU"):next(1);
   case "childRestore":return s==="H"?g("childFinish/"+a,1):s==="JER"?g("childRestore/"+a,-1,"ER"):["JEC","JES","JEM","Jskip"].includes(s)?g("childRestore/"+a,-1,"EQ"):next(-1);
   case "childFinish":return s==="_"?g("end/"+a):next(1);
   case "end":return s==="_"?g("resume/"+a,-1,"JT"):bad();
   case "resume":return s==="Jnew"?g("resume/"+a,-1,"Jold"):s==="jactive/"+a?g("owner",1,"jdone/"+a):next(-1);
   case "clean":return s==="H"?g("DONE",1):s==="JD"?g("clean",-1,"GH"):s==="Jused"?g("clean",-1,"Q"):s.startsWith("jdone/")?g("clean",-1,s.slice(6)):s==="Jold"?g("clean",-1,"JB"):next(-1);
   default:return bad()
  }
 }
 const states=["boot"],seen=new Set(states),rules=new Map();
 for(let i=0;i<states.length;i++)for(const s of symbols){let t=delta(states[i],s);ck(symbols.includes(t[1])&&[-1,0,1].includes(t[2]),"rule "+t);rules.set(states[i]+"|"+s,t);if(!term.has(t[0])&&!seen.has(t[0])){seen.add(t[0]);states.push(t[0])}}
 return {states,symbols,rules,entry:"boot"}
}
function run(T,w,cap=40000000){
 ck(/^[01]*$/.test(w),"bits");let tape=new Map([...w].map((s,i)=>[i,s])),q=T.entry,h=0,steps=0,ingress=null,high=Math.max(0,w.length-1),fault=null;
 while(!["DONE","FAULT","EMPTY"].includes(q)&&steps<cap){let s=tape.get(h)??"_",t=T.rules.get(q+"|"+s);ck(t,"rule");if(t[0]==="FAULT")fault=[q,s,h];if(t[1]==="_")tape.delete(h);else tape.set(h,t[1]);q=t[0];h+=t[2];steps++;high=Math.max(h,high);if(q==="j163/scan"&&ingress===null)ingress=steps}
 let joined=null,wire=null;
 if(q==="DONE"){
  ck(h===0&&tape.get(-1)==="H"&&tape.get(w.length)==="E","boundary");let i=w.length+1;while(tape.has(i)&&tape.get(i)!=="JB")i++;wire=Array.from({length:i+1},(_,j)=>tape.get(j-1));joined=[];
  while(tape.has(i)){ck(tape.get(i++)==="JB","header");let a=0,b=0;while(tape.get(i)==="JU"){a++;i++}let p=tape.get(i++);ck(a&&["JP0","JP1"].includes(p),"parent/port");while(tape.get(i)==="JU"){b++;i++}ck(b&&tape.get(i++)==="JT","child");joined.push({a:a-1,b:b-1,port:Number(p[2])})}
  ck([...tape.keys()].every(j=>j>=-1&&j<i),"scratch");
 }
 return {status:q==="DONE"?"JOINED":q==="FAULT"?"MALFORMED":"UNKNOWN",steps,ingress,joinSteps:ingress===null?null:steps-ingress,extent:high+2,joined,wire,fault}
}
function campaign(){
 const T=compile(),o={states:T.states.length,symbols:T.symbols.length,rules:T.rules.size,words:0,valid:0,invalid:0,edges:0,steps:0,joinSteps:0,caps:0,wide:[]};
 function test(w,cap=true){const Q=C.lower(w),z=run(T,w);ck((z.status==="JOINED")===(Q.status!=="MALFORMED"),"strict "+w+" "+JSON.stringify({...z,wire:undefined}));
  if(Q.status!=="MALFORMED"){ck(JSON.stringify(z.joined)===JSON.stringify(Q.edges.map(({a,b,port})=>({a,b,port}))),"original numeric join "+w+" "+JSON.stringify(z.joined)+" expected "+JSON.stringify(Q.edges));
   o.valid++;o.edges+=z.joined.length;o.joinSteps+=z.joinSteps;ck(z.joinSteps<=128*(w.length+4)**4,"join envelope")
  }else o.invalid++;
  if(cap){ck(run(T,w,z.steps-1).status==="UNKNOWN"&&run(T,w,z.steps).status===z.status,"cap");o.caps++}o.words++;o.steps+=z.steps;return z
 }
 for(let n=0;n<=9;n++)for(let i=0;i<2**n;i++)test(n?i.toString(2).padStart(n,"0"):"",n<=7);
 let seed=163,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 function gen(d){let t=d?2+rnd(6):2+rnd(3);return t===2?[2,rnd(8)]:t<=4?[t]:t===5?[5,gen(d-1)]:[t,gen(d-1),gen(d-1)]}
 for(let i=0;i<120;i++){let w=C.encode(gen(4));test(w);test(w+"011")}
 for(let n of [4,8,12]){let f=[2,0];for(let i=1;i<n;i++)f=[6,f,[2,i%Math.ceil(n/2)]];let w=C.encode(f),z=test(w,false);o.wide.push({n,bits:w.length,steps:z.steps,joinSteps:z.joinSteps,edges:z.joined.length,extent:z.extent})}
 return o
}
function agdaText(){return M.agdaText(compile()).replaceAll("PNPFixedOwnerTape155","PNPCanonicalEndpointTape163").replace("check_pnp_fixed_owner_tape_20261210.js","check_pnp_canonical_endpoint_tape_20261210.js").replace("Source-independent prepared-wire machine; NOT terminal SearchCode.","Raw Cook bits to original ordered numerical endpoint records; private ingress.")}
module.exports={compile,run,campaign,agdaText};
if(require.main===module)console.log(process.argv.includes("--emit-agda")?agdaText():JSON.stringify(campaign(),null,2));
