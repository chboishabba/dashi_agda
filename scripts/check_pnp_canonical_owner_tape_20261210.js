"use strict";
// §160 literal first-occurrence allocation after §159 strict parsing.
// Q U^rank J per variable occurrence, 1-based rank of first occurrence.
// All original tokens restored; no host label construction.
const M=require("./check_pnp_fixed_owner_tape_20261210.js"),P=require("./check_pnp_canonical_prefix_tape_20261210.js"),C=require("./check_pnp_canonical_cook_cover_20261210.js");
const ck=(b,m)=>{if(!b)throw Error(m)};
function compile(){
 const old=P.compile(),symbols=old.symbols.concat(["A","F","D","C","L","R","G","B","V","N","Q","J"]);
 function delta(q,s){
  const go=(p,d=0,w=s)=>[p,w,d],next=d=>go(q,d),bad=()=>go("FAULT");
  if(old.states.includes(q)){let t=old.rules.get(q+"|"+s);if(!t)return bad();return t[0]==="DONE"?go("ownerScan",t[2],t[1]):t}
  switch(q){
   case "ownerScan":return s==="T2"?go("toHome",-1,"A"):s==="E"?go("cleanup",-1):next(1);
   case "toHome":return s==="H"?go("candidate",1):next(-1);
   case "candidate":return s==="F"?go("leftLabel",1,"C"):s==="A"?go("appendQ",1,"N"):next(1);
   case "leftLabel":return s==="P"||s==="L"?next(1):s==="T1"?go("seekA1",1,"L"):s==="T0"?go("seekA0",1):bad();
   case "seekA1":return s==="A"?go("right1",1):next(1);
   case "seekA0":return s==="A"?go("right0",1):next(1);
   case "right1":return s==="P"||s==="R"?next(1):s==="T1"?go("returnC",-1,"R"):s==="T0"?go("mismatch",-1):bad();
   case "right0":return s==="P"||s==="R"?next(1):s==="T1"?go("mismatch",-1):s==="T0"?go("match",-1):bad();
   case "returnC":return s==="C"?go("leftLabel",1):next(-1);
   case "mismatch":return s==="C"?go("candidate",1,"F"):s==="L"||s==="R"?go(q,-1,"T1"):next(-1);
   case "match":return s==="C"?go("appendQ",1):s==="L"||s==="R"?go(q,-1,"T1"):next(-1);
   // Count earlier representatives, terminating at C (match) or N (new).
   case "appendQ":return s==="_"?go("rankHome",-1,"Q"):next(1);
   case "rankHome":return s==="H"?go("rankScan",1):next(-1);
   case "rankScan":return s==="F"?go("appendU",1,"G"):s==="C"?go("appendLast",1,"B"):s==="N"?go("appendLast",1,"V"):next(1);
   case "appendU":return s==="_"?go("rankHome",-1,"U"):next(1);
   case "appendLast":return s==="_"?go("appendJ",1,"U"):next(1);
   case "appendJ":return s==="_"?go("restoreOwners",-1,"J"):bad();
   case "restoreOwners":return s==="H"?go("ownerScan",1):s==="G"||s==="B"||s==="V"?go(q,-1,"F"):s==="A"?go(q,-1,"D"):next(-1);
   case "cleanup":return s==="H"?go("DONE",1):s==="D"||s==="F"?go(q,-1,"T2"):next(-1);
   default:return bad()
  }
 }
 const states=["boot"],seen=new Set(states),rules=new Map();
 for(let i=0;i<states.length;i++)for(const s of symbols){const t=delta(states[i],s);ck(symbols.includes(t[1])&&[-1,0,1].includes(t[2]),"table");rules.set(states[i]+"|"+s,t);if(!["DONE","FAULT","EMPTY"].includes(t[0])&&!seen.has(t[0])){seen.add(t[0]);states.push(t[0])}}
 return {states,symbols,rules,entry:"boot"}
}
function run(T,w,cap=20000000){
 ck(/^[01]*$/.test(w),"raw bits");let tape=new Map([...w].map((s,i)=>[i,s])),q=T.entry,h=0,steps=0,parse=null,high=Math.max(0,w.length-1);
 while(!["DONE","FAULT","EMPTY"].includes(q)&&steps<cap){const s=tape.get(h)??"_",t=T.rules.get(q+"|"+s);ck(t,"rule");if(t[1]==="_")tape.delete(h);else tape.set(h,t[1]);q=t[0];h+=t[2];steps++;high=Math.max(h,high);if(q==="ownerScan"&&parse===null)parse=steps}
 let ranks=null;
 if(q==="DONE"){ck(h===0&&tape.get(-1)==="H"&&tape.get(w.length)==="E","boundary");for(let i=0;i<w.length;i+=3)ck(tape.get(i)==="T"+parseInt(w.slice(i,i+3),2)&&tape.get(i+1)==="P"&&tape.get(i+2)==="P","original token restoration");
  ranks=[];let i=w.length+1;while(tape.has(i)){ck(tape.get(i++)==="Q","rank header");let n=0;while(tape.get(i)==="U"){n++;i++}ck(n>0&&tape.get(i++)==="J","rank terminal");ranks.push(n)}ck([...tape.keys()].every(j=>j>=-1&&j<i),"no scratch");
 }
 return {status:q==="DONE"?"OWNERS":q==="FAULT"?"MALFORMED":"UNKNOWN",steps,parse,owner:parse===null?null:steps-parse,ranks,extent:high+2}
}
function campaign(){
 const T=compile(),o={states:T.states.length,symbols:T.symbols.length,rules:T.rules.size,words:0,valid:0,invalid:0,occurrences:0,steps:0,ownerSteps:0,caps:0,wide:[]};
 function test(w,cap=true){let z=run(T,w),p=C.parse(w);ck((z.status==="OWNERS")===!!p,"strict source "+w);
  if(p){const m=new Map(),r=p.occ.map(v=>{if(!m.has(v))m.set(v,m.size+1);return m.get(v)});ck(r.join()===z.ranks.join(),"original first occurrence ranks");o.valid++;o.occurrences+=r.length;o.ownerSteps+=z.owner;
   const N=w.length;ck(z.extent<=Math.max(2*N+6,N+4+r.length*(r.length+2))&&z.owner<=32*(N+4)**4,"envelope "+JSON.stringify({N,r,z}))
  }else o.invalid++;
  if(cap){ck(run(T,w,z.steps-1).status==="UNKNOWN"&&run(T,w,z.steps).status===z.status,"exact cap");o.caps++}o.words++;o.steps+=z.steps;return z}
 for(let n=0;n<=10;n++)for(let i=0;i<2**n;i++)test(n?i.toString(2).padStart(n,"0"):"",n<=7);
 let seed=160,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 function gen(d){let t=d?2+rnd(6):2+rnd(3);return t===2?[2,rnd(12)]:t<=4?[t]:t===5?[5,gen(d-1)]:[t,gen(d-1),gen(d-1)]}
 for(let i=0;i<240;i++){let w=C.encode(gen(4));test(w);test(w+"011")}
 for(let n of [4,8,16,24]){let f=[2,0];for(let i=1;i<n;i++)f=[6,f,[2,i%Math.ceil(n/2)]];let w=C.encode(f),z=test(w,false);o.wide.push({n,bits:w.length,steps:z.steps,owner:z.owner,extent:z.extent})}
 return o
}
function agdaText(){return M.agdaText(compile()).replaceAll("PNPFixedOwnerTape155","PNPCanonicalOwnerTape160").replace("check_pnp_fixed_owner_tape_20261210.js","check_pnp_canonical_owner_tape_20261210.js").replace("Source-independent prepared-wire machine; NOT terminal SearchCode.","Raw canonical bits to original tokens and first-occurrence owner ranks; private stage.")}
module.exports={compile,run,campaign,agdaText};
if(require.main===module)console.log(process.argv.includes("--emit-agda")?agdaText():JSON.stringify(campaign(),null,2));
