"use strict";
// §159: actual fixed single-tape strict Cook triple decoder and prefix parser.
// Existing canonical grammar, not an alternative SAT solver. Classical
// pending-child-slot prefix validation. No prepared input or host parser.
const M=require("./check_pnp_fixed_owner_tape_20261210.js"),C=require("./check_pnp_canonical_cook_cover_20261210.js");
const ck=(b,m)=>{if(!b)throw Error(m)};
function compile(){
 const symbols=["_","0","1","H","E","P","U","Z",...Array.from({length:8},(_,i)=>"T"+i),...Array.from({length:8},(_,i)=>"K"+i)];
 function delta(q,s){
  const [k,a,b]=q.split("/"),go=(p,d=0,w=s)=>[p,w,d],bad=()=>go("FAULT"),next=d=>go(q,d),bit=s==="0"||s==="1",tok=/^T[0-7]$/.test(s);
  switch(k){
   case "boot":return go("left",-1);
   case "left":return s==="_"?go("triple",1,"H"):bad();
   case "triple":return bit?go("second/"+s,1):s==="_"?go("initU",1,"E"):bad();
   case "second":return bit?go("third/"+(2*Number(a)+Number(s)),1):bad();
   case "third":return bit?go("pad/"+(2*Number(a)+Number(s)),-1,"P"):bad();
   case "pad":return bit?go("put/"+a,-1,"P"):bad();
   case "put":return bit?go("skip1",1,"T"+a):bad();
   case "skip1":return s==="P"?go("skip2",1):bad();
   case "skip2":return s==="P"?go("triple",1):bad();
   case "initU":return s==="_"?go("initZ",1,"U"):bad();
   case "initZ":return s==="_"?go("home",-1,"Z"):bad();
   case "home":return s==="H"?go("formula",1):next(-1);
   case "formula":
    if(s==="P")return next(1);
    if(s==="E")return go("end",1);
    if(!tok||s==="T0"||s==="T1")return bad();
    return go("toCounter/"+s[1],1,"K"+s[1]);
   case "nat":if(s==="P"||s==="T1")return next(1);return s==="T0"?go("formula",1):bad();
   case "toCounter":return s==="E"?go("nonzero/"+a,1):next(1);
   case "nonzero":
    if(s!=="U")return bad();
    return Number(a)<=4?go("decSeek/"+a,1):Number(a)===5?go("restore/"+a,-1):go("incSeek/"+a,1);
   case "decSeek":return s==="U"?next(1):s==="Z"?go("dec",-1,"_"):bad();
   // Preserve the active token kind by reading its K marker on return.
   case "dec":return s==="U"?go("restore/any",-1,"Z"):bad();
   case "incSeek":return s==="U"?next(1):s==="Z"?go("newZ/"+a,1,"U"):bad();
   case "newZ":return s==="_"?go("restore/"+a,-1,"Z"):bad();
   case "restore":
    if(/^K[0-7]$/.test(s))return go(s==="K2"?"nat":"formula",1,"T"+s[1]);
    return next(-1);
   case "end":return s==="Z"?go("finish",-1,"_"):bad();
   case "finish":return s==="H"?go("DONE",1):next(-1);
   default:return bad();
  }
 }
 const states=["boot"],seen=new Set(states),rules=new Map();for(let i=0;i<states.length;i++)for(const s of symbols){let r=delta(states[i],s);ck(symbols.includes(r[1])&&[-1,0,1].includes(r[2]),"table");rules.set(states[i]+"|"+s,r);if(!["DONE","EMPTY","FAULT"].includes(r[0])&&!seen.has(r[0])){seen.add(r[0]);states.push(r[0])}}
 return {states,symbols,rules,entry:"boot"};
}
function run(P,w,cap=10000000){
 ck(typeof w==="string"&&/^[01]*$/.test(w),"binary input");let tape=new Map([...w].map((s,i)=>[i,s])),q=P.entry,h=0,steps=0,high=Math.max(0,w.length-1),low=0;
 while(!["DONE","FAULT","EMPTY"].includes(q)&&steps<cap){let s=tape.get(h)??"_",r=P.rules.get(q+"|"+s);ck(r,"transition");if(r[1]==="_")tape.delete(h);else tape.set(h,r[1]);q=r[0];h+=r[2];steps++;high=Math.max(high,h);low=Math.min(low,h)}
 let tokens=null;if(q==="DONE"){ck(h===0&&tape.get(-1)==="H"&&tape.get(w.length)==="E","endpoint");tokens=[];for(let i=0;i<w.length;i+=3){let a=tape.get(i);ck(/^T[0-7]$/.test(a)&&tape.get(i+1)==="P"&&tape.get(i+2)==="P","token wire");tokens.push(Number(a[1]))}ck([...tape.keys()].every(i=>i>=-1&&i<=w.length),"scratch retired")}
 const N=w.length;ck(steps<=(2*N+20)*(2*N+10)&&low>=-1&&high<=2*N+4,"clock/extent envelope");
 return {status:q==="DONE"?"PARSED":q==="FAULT"?"MALFORMED":"UNKNOWN",steps,tokens,high,low};
}
function campaign(){
 const P=compile(),out={states:P.states.length,symbols:P.symbols.length,rules:P.rules.size,words:0,accepted:0,rejected:0,steps:0,caps:0,wide:[]};
 function test(w,cap=true){let r=run(P,w),p=C.parse(w);ck((r.status==="PARSED")===!!p,"strict original grammar");if(p){ck(r.tokens.map(t=>t.toString(2).padStart(3,"0")).join("")===w,"original bit recovery");out.accepted++}else out.rejected++;out.words++;out.steps+=r.steps;if(cap){ck(run(P,w,r.steps-1).status==="UNKNOWN"&&run(P,w,r.steps).status===r.status,"exact cap");out.caps++}return r}
 for(let n=0;n<=12;n++)for(let x=0;x<2**n;x++)test(n?x.toString(2).padStart(n,"0"):"",n<=9);
 let seed=159,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 function gen(d){let t=d?2+rnd(6):2+rnd(3);return t===2?[2,rnd(24)]:t<=4?[t]:t===5?[5,gen(d-1)]:[t,gen(d-1),gen(d-1)]}
 for(let i=0;i<250;i++){let w=C.encode(gen(5));test(w);test(w+"0");test(w+"011");let j=rnd(w.length);test(w.slice(0,j)+(w[j]==="0"?"1":"0")+w.slice(j))}
 for(let n of [32,64,128,256,512]){let w="110".repeat(n)+"100".repeat(n+1),r=test(w,false);out.wide.push({n,bits:w.length,steps:r.steps,extent:r.high-r.low+1})}
 return out
}
function agdaText(){return M.agdaText(compile()).replaceAll("PNPFixedOwnerTape155","PNPCanonicalPrefixTape159").replace("check_pnp_fixed_owner_tape_20261210.js","check_pnp_canonical_prefix_tape_20261210.js").replace("Source-independent prepared-wire machine; NOT terminal SearchCode.","Canonical binary ingress -> strict original token tape; NOT SAT SearchCode.")}
module.exports={compile,run,campaign,agdaText};
if(require.main===module)console.log(process.argv.includes("--emit-agda")?agdaText():JSON.stringify(campaign(),null,2));
