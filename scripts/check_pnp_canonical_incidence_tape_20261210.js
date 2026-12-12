"use strict";
// §163 literal dense incidence columns from original endpoint records.
// Actual source order. Query-address and prepared wire emission separate.
const M=require("./check_pnp_fixed_owner_tape_20261210.js"),J=require("./check_pnp_canonical_endpoint_tape_20261210.js"),C=require("./check_pnp_canonical_cook_cover_20261210.js");
const ck=(b,m)=>{if(!b)throw Error(m)};
function compile(){
 const old=J.compile(),os=new Set(old.states),term=new Set(["DONE","FAULT","EMPTY"]),alts=old.symbols.filter(s=>/^GA[01]+$/.test(s));
 const symbols=old.symbols.concat(["IO","ID","IC","IF","IG","IH","IP","IU","IM","IT","IE","I0","I1","IJ","IZ","IK",...alts.map(s=>"ia/"+s),...alts.map(s=>"ix/"+s)]);
 ck(new Set(symbols).size===symbols.length,"alphabet collision");
 function delta(q,s){
  if(os.has(q)){let r=old.rules.get(q+"|"+s);return !r?["FAULT",s,0]:r[0]==="DONE"?["i163/scan",r[1],r[2]]:r}
  const [k,a,b]=q.slice(5).split("/"),g=(p,d=0,w=s)=>[term.has(p)?p:"i163/"+p,w,d],next=d=>[q,s,d],bad=()=>g("FAULT");
  switch(k){
   case "scan":return s==="GH"?g("alt",1,"IO"):s==="_"?g("clean",-1):next(1);
   case "alt":return alts.includes(s)?g("appendHeader",1,"ia/"+s):s==="GJ"?g("close",-1):next(1);
   case "close":return s==="IO"?g("scan",1,"ID"):next(-1);
   case "appendHeader":return s==="_"?g("rankHome",-1,"IH"):next(1);
   case "rankHome":return s==="H"?g("rankCount",1):next(-1);
   case "rankCount":return s==="ID"?g("rankDigit",1,"IC"):s==="IO"?g("rankLast",1,"IF"):next(1);
   case "rankDigit":return s==="_"?g("rankHome",-1,"IU"):next(1);
   case "rankLast":return s==="_"?g("rankEnd",1,"IU"):next(1);
   case "rankEnd":return s==="_"?g("rankRestore",-1,"IT"):bad();
   case "rankRestore":return s==="H"?g("rowScan",1):s==="IC"?g("rankRestore",-1,"ID"):s==="IF"?g("rankRestore",-1,"IO"):next(-1);
   case "rowScan":return s==="ID"?g("rowAppend/0",1,"IC"):s==="IO"?g("rowAppend/1",1,"IF"):s==="GH"?g("rowAppend/0",1,"IG"):s==="_"?g("rowRestore",-1):next(1);
   case "rowAppend":return s==="_"?g("rowHome",-1,"I"+a):next(1);
   case "rowHome":return s==="H"?g("rowScan",1):next(-1);
   case "rowRestore":return s==="H"?g("edgeScan",1):s==="IC"?g("rowRestore",-1,"ID"):s==="IF"?g("rowRestore",-1,"IO"):s==="IG"?g("rowRestore",-1,"GH"):next(-1);
   case "edgeScan":return s==="JB"?g("left/P",1,"IJ"):s==="_"?g("columnEnd",0):next(1);
   case "left":return s==="IK"?next(1):s==="JU"?g("toRight/"+a,1,"IK"):(a==="P"&&(s==="JP0"||s==="JP1")||a==="C"&&s==="JT")?g("checkEnd/"+a,1):bad();
   case "toRight":return s==="IH"?g("right/"+a,1):next(1);
   case "right":return s==="IM"?next(1):s==="IU"?g("back/"+a,-1,"IM"):s==="IT"?g("restore/"+a+"/0",-1):bad();
   case "back":return s==="IJ"?g(a==="P"?"left/P":"childStart",1):next(-1);
   case "childStart":return s==="JP0"||s==="JP1"?g("left/C",1):next(1);
   case "checkEnd":return s==="IH"?g("rightEnd/"+a,1):next(1);
   case "rightEnd":return s==="IM"?next(1):s==="IU"?g("restore/"+a+"/0",-1):s==="IT"?g("restore/"+a+"/1",-1):bad();
   case "restore":return s==="IM"?g("restore/"+a+"/"+b,-1,"IU"):s==="IK"?g("restore/"+a+"/"+b,-1,"JU"):s==="IJ"?g(a==="P"?(b==="1"?"parentPort":"childStart"):(b==="1"?"seekAlt/C":"appendPair/00"),b==="1"&&a==="C"?-1:1):next(-1);
   case "parentPort":return s==="JP0"?g("seekAlt/0",-1):s==="JP1"?g("seekAlt/1",-1):next(1);
   case "seekAlt":if(s.startsWith("ia/GA")){let bits=s.slice(5),v=a==="C"?Number(bits[0]):1-Number(bits[1+Number(a)]);return v===0||v===1?g("appendPair/"+(v===0?"10":"01"),1):bad()}return next(-1);
   case "appendPair":return s==="_"?g("second/"+a,1,"I"+a[0]):next(1);
   case "second":return s==="_"?g("edgeReturn",-1,"I"+a[1]):bad();
   case "edgeReturn":return s==="IJ"?g("edgeScan",1,"IZ"):next(-1);
   case "columnEnd":return s==="_"?g("colRestore",-1,"IE"):bad();
   case "colRestore":return s==="IH"?g("colRestore",-1,"IP"):s==="IZ"?g("colRestore",-1,"JB"):s.startsWith("ia/")?g("alt",1,"ix/"+s.slice(3)):next(-1);
   case "clean":return s==="H"?g("DONE",1):s==="ID"?g("clean",-1,"GH"):s.startsWith("ix/")?g("clean",-1,s.slice(3)):s==="IP"?g("clean",-1,"IH"):next(-1);
   default:return bad()
  }
 }
 const states=["boot"],seen=new Set(states),rules=new Map();
 for(let i=0;i<states.length;i++)for(const s of symbols){let t=delta(states[i],s);ck(symbols.includes(t[1])&&[-1,0,1].includes(t[2]),"rule");rules.set(states[i]+"|"+s,t);if(!term.has(t[0])&&!seen.has(t[0])){seen.add(t[0]);states.push(t[0])}}
 return {states,symbols,rules,entry:"boot"}
}
function run(T,w,cap=100000000){
 ck(/^[01]*$/.test(w),"bits");let tape=new Map([...w].map((s,i)=>[i,s])),q=T.entry,h=0,steps=0,ingress=null,high=Math.max(0,w.length-1),fault=null;
 while(!["DONE","FAULT","EMPTY"].includes(q)&&steps<cap){let s=tape.get(h)??"_",t=T.rules.get(q+"|"+s);ck(t,"rule");if(t[0]==="FAULT")fault=[q,s,h];if(t[1]==="_")tape.delete(h);else tape.set(h,t[1]);q=t[0];h+=t[2];steps++;high=Math.max(high,h);if(q==="i163/scan"&&ingress===null)ingress=steps}
 let columns=null,owners=null,rowCounts=null;
 if(q==="DONE"){
  ck(h===0&&tape.get(-1)==="H"&&tape.get(w.length)==="E","boundary");let i=w.length+1;while(tape.has(i)&&tape.get(i)!=="IH")i++;columns=[];owners=[];rowCounts=[];
  while(tape.has(i)){ck(tape.get(i++)==="IH","header");let a=0;while(tape.get(i)==="IU"){a++;i++}ck(a>0&&tape.get(i++)==="IT","owner");let mask=0n,r=0;while(["I0","I1"].includes(tape.get(i))){if(tape.get(i)==="I1")mask|=1n<<BigInt(r);i++;r++}ck(tape.get(i++)==="IE","column end");columns.push(String(mask));owners.push(a-1);rowCounts.push(r)}
  ck([...tape.keys()].every(j=>j>=-1&&j<i),"scratch");
 }
 return {status:q==="DONE"?"INCIDENCE":q==="FAULT"?"MALFORMED":"UNKNOWN",steps,ingress,incidenceSteps:ingress===null?null:steps-ingress,extent:high+2,columns,owners,rowCounts,fault}
}
function campaign(){
 const T=compile(),o={states:T.states.length,symbols:T.symbols.length,rules:T.rules.size,words:0,valid:0,invalid:0,columns:0,rows:0,bits:0,steps:0,incidenceSteps:0,caps:0,wide:[]};
 function test(w,cap=true){const Q=C.lower(w),z=run(T,w);ck((z.status==="INCIDENCE")===(Q.status!=="MALFORMED"),"strict "+w+" "+JSON.stringify(z));
  if(Q.status!=="MALFORMED"){ck(z.columns.join()===Q.cols.map(String).join()&&z.owners.join()===Q.meta.map(x=>x.node).join()&&z.rowCounts.every(r=>r===Q.rows),"actual incidence "+w+" "+JSON.stringify(z)+" expected "+Q.cols.map(String).join());o.valid++;o.columns+=z.columns.length;o.rows+=Q.rows;o.bits+=Q.rows*z.columns.length;o.incidenceSteps+=z.incidenceSteps}else o.invalid++;
  if(cap){ck(run(T,w,z.steps-1).status==="UNKNOWN"&&run(T,w,z.steps).status===z.status,"cap");o.caps++}o.words++;o.steps+=z.steps;return z
 }
 for(let n=0;n<=6;n++)for(let i=0;i<2**n;i++)test(n?i.toString(2).padStart(n,"0"):"");
 let seed=1633,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 function gen(d){let t=d?2+rnd(6):2+rnd(3);return t===2?[2,rnd(4)]:t<=4?[t]:t===5?[5,gen(d-1)]:[t,gen(d-1),gen(d-1)]}
 for(let f of [[3],[4],[2,0],[5,[2,1]],[6,[2,1],[5,[2,1]]],[7,[2,2],[5,[2,2]]]])test(C.encode(f));
 for(let i=0;i<40;i++){let w=C.encode(gen(2));test(w);test(w+"011")}
 for(let n of [2,3,4]){let f=[2,0];for(let i=1;i<n;i++)f=[6,f,[2,i%2]];let w=C.encode(f),z=test(w,false);o.wide.push({n,bits:w.length,steps:z.steps,incidenceSteps:z.incidenceSteps,columns:z.columns.length,extent:z.extent})}
 return o
}
function agdaText(){return M.agdaText(compile()).replaceAll("PNPFixedOwnerTape155","PNPCanonicalIncidenceTape163").replace("check_pnp_fixed_owner_tape_20261210.js","check_pnp_canonical_incidence_tape_20261210.js").replace("Source-independent prepared-wire machine; NOT terminal SearchCode.","Raw Cook bits to actual original dense incidence columns; private ingress.")}
module.exports={compile,run,campaign,agdaText};
if(require.main===module)console.log(process.argv.includes("--emit-agda")?agdaText():JSON.stringify(campaign(),null,2));
