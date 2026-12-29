"use strict";
// §155. Fixed one-tape finite control for original exact-one owner events.
// Prepared source wire, not canonical Cook input. Classical DFS/backtracking
// and serial marked-cell transport; reuse §123 binary sweep discipline.
// All execution after wire construction is a lookup in one finite table.
const ck=(b,m)=>{if(!b)throw Error(m)},bit=j=>1n<<BigInt(j);
function compile(local=false,memo=false){
 ck(!memo||local,"memo frame");
 const symbols=["_","H","I","E","G0","G1","G2","A0","A1","A2"];
 if(memo)symbols.push("M0","M1");
 for(let b=0;b<2;b++)for(let m=0;m<2;m++)if(memo){for(let d=0;d<2;d++)symbols.push("B/"+b+"/"+m+"/"+d)}else symbols.push("B/"+b+"/"+m);
 for(let f=0;f<9;f++)for(let b=0;b<2;b++)for(let m=0;m<2;m++)symbols.push("D/"+f+"/"+b+"/"+m);
 const terminal=new Set(["DONE","EMPTY","FAULT"]);
 function delta(q,s){
  const [k,m,e,v]=q.split("/"),[type,f,b,c]=s.split("/");
  const go=(p,d=0,z=s)=>[p,z,d],bad=()=>go("FAULT"),next=(p,d)=>go(p,d);
  const D=(saved,mark)=>"D/"+f+"/"+saved+"/"+mark,B=(x,mark,saved=c)=>"B/"+x+"/"+mark+(memo?"/"+saved:"");
  switch(k){
   case "boot":if(s==="G0")return go(local?"enter":"find",1,"G1");if(s==="E")return go("DONE");return s==="H"||type==="B"||s==="I"?go(q,1):bad();
   case "enter":if(memo&&(s==="M0"||s==="M1"))return go("memoCheck/"+Number(s==="M1"),1);return s==="I"?go("find",1):type==="B"?go(q,1):bad();
   case "memoCheck":if(s==="I")return m==="1"?go("memoHit",-1):go("find",1);return type==="B"?go("memoCheck/"+Number(m==="1"&&f===c),1):bad();
   case "memoHit":return go("exhaust");
   case "find":if(s==="A0")return go(local?"home/G/0":"home/T/0",-1,"A1");if(s==="A2"||type==="D")return go(q,1);
    return s==="G0"||s==="E"?go("exhaust",-1):bad();
   case "exhaust":if(s==="G1")return go("parent",-1,"G0");if(s==="A2")return go(q,-1,"A0");if(memo&&type==="B")return go(q,-1,B(f,0,f));if(memo&&(s==="M0"||s==="M1"))return go(q,-1,"M1");return type==="D"||local&&(type==="B"||s==="I")?go(q,-1):bad();
   case "parent":if(s==="G2")return go(local?"parentBank":"parentFind",1,"G1");if(!local&&s==="I")return go("emptyHome",-1);if(local&&s==="H")return go("EMPTY");return type==="D"||s==="A0"||s==="A1"||s==="A2"||local&&(type==="B"||s==="I")||memo&&(s==="M0"||s==="M1")?go(q,-1):bad();
   case "parentBank":return s==="I"?go("parentFind",1):type==="B"||memo&&(s==="M0"||s==="M1")?go(q,1):bad();
   case "emptyHome":return s==="H"?go("EMPTY"):type==="B"?go(q,-1):bad();
   case "parentFind":if(s==="A1")return go("home/R/0",-1);return s==="A0"||s==="A2"||type==="D"?go(q,1):bad();
   case "home":return s===(local?"G1":"H")?go("bank/"+m+"/"+e,1):s==="_"?bad():go(q,-1);
   case "bank":if(memo&&(s==="M0"||s==="M1"))return go(q,1);if(s==="I")return go((local?"resetAlt/":"resetGroup/")+m+"/"+e,1);if(type!=="B"||b!=="0")return bad();
    return go("toGroup/"+m+"/"+e+"/"+f,1,B(f,1));
   case "toGroup":if(s===(local?"I":"G1"))return go("toAlt/"+m+"/"+e+"/"+v,1);return s==="E"||s==="_"?bad():go(q,1);
   case "toAlt":if(s==="A1")return go("data/"+m+"/"+e+"/"+v,1);return type==="D"||s==="A0"||s==="A2"?go(q,1):bad();
   case "data":{
    if(type!=="D")return bad();if(c==="1")return go(q,1);
    let old=Number(v),out=m==="R"?Number(b):Math.floor(Number(f)/(old?3:1))%3-1;
    let error=e==="1"||out<0?"1":"0";if(m==="G"){if(out<0)return go("guardFailBack",-1);return go("back/G/0/"+old,-1,D(Number(b),1))}if(out<0)out=old;
    return go("back/"+m+"/"+error+"/"+out,-1,D(m==="R"?0:old,1));
   }
   case "guardFailBack":if(type==="B"&&b==="1")return go("guardFailToI",1,B(f,0));return s==="H"||s==="_"?bad():go(q,-1);
   case "guardFailToI":return s==="I"?go("guardFailAlt",1):type==="B"?go(q,1):bad();
   case "guardFailAlt":if(s==="A1")return go("guardFailReset",1);return type==="D"||s==="A0"||s==="A2"?go(q,1):bad();
   case "guardFailReset":if(type==="D")return go(q,1,D(b,0));return s==="A0"||s==="A2"||s==="G0"||s==="E"?go("endAlt/R/0",-1):bad();
   case "back":if(type==="B"&&b==="1")return go("bank/"+m+"/"+e,1,B(v,0));return s==="H"||s==="_"?bad():go(q,-1);
   case "resetGroup":if(s==="G1")return go("resetAlt/"+m+"/"+e,1);return s==="E"||s==="_"?bad():go(q,1);
   case "resetAlt":if(s==="A1")return go("resetData/"+m+"/"+e,1);return type==="D"||s==="A0"||s==="A2"?go(q,1):bad();
   case "resetData":if(type==="D")return c==="1"?go(q,1,D(b,0)):bad();
    return s==="A0"||s==="A2"||s==="G0"||s==="E"?go("endAlt/"+m+"/"+e,-1):bad();
   case "endAlt":if(type==="D")return go(q,-1);if(s!=="A1")return bad();
    if(m==="R")return go("find",1,"A2");if(m==="G")return go("home/T/0",-1);if(e==="1")return go("home/R/0",-1);return go(local?"lookNext":"commit",local?1:-1);
   case "lookNext":if(s==="E")return go("DONE");if(s==="G0")return go("copyHome",-1);return type==="D"||s==="A0"||s==="A2"?go(q,1):bad();
   case "copyHome":if(s==="G1")return go("copyBank",1,"G2");return s==="_"||s==="H"?bad():go(q,-1);
   case "copyBank":if(memo&&(s==="M0"||s==="M1"))return go(q,1);if(s==="I")return go("copyFinish",1);if(type!=="B"||b!=="0")return bad();return go("copyToChild/"+f,1,B(f,1));
   case "copyToChild":if(s==="G0")return go("copyChild/"+m,1);return s==="E"||s==="_"?bad():go(q,1);
   case "copyChild":if(memo&&(s==="M0"||s==="M1"))return go(q,1);if(type!=="B")return bad();if(b==="1")return go(q,1);return go("copyBackToParent",-1,B(m,1));
   case "copyBackToParent":if(s==="G0")return go("copyBack",-1);return type==="B"||memo&&(s==="M0"||s==="M1")?go(q,-1):bad();
   case "copyBack":if(type==="B"&&b==="1")return go("copyBank",1,B(f,0));return s==="H"||s==="_"?bad():go(q,-1);
   case "copyFinish":if(s==="G0")return go("copyClear",1,"G1");return s==="E"||s==="_"?bad():go(q,1);
   case "copyClear":if(memo&&(s==="M0"||s==="M1"))return go(q,1);if(s==="I")return go(memo?"checkHome":"find",memo?-1:1);return type==="B"&&b==="1"?go(q,1,B(f,0)):bad();
   case "checkHome":if(s==="G1")return go("enter",1);return type==="B"||s==="M0"||s==="M1"?go(q,-1):bad();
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
function prepare(rows,cols,cap=100000000,local=false,memo=false){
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
 for(const g of groups){pay();tape.push("G0");if(local){pay(rows+1+Number(memo));if(memo)tape.push("M0");tape.push(...Array(rows).fill(memo?"B/0/0/0":"B/0/0"),"I")}let a=[];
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

// Independent source authority. Reconstruct the complete wire from the
// caller's original incidence, not from the compiler's cached groups.
// A valid wire must contain every original alternative exactly once.
function auditWire(rows,cols,Q,local=false,cap=100000000,memo=false){
 let work=0,W=1+Math.ceil(rows/32),pay=(n=1)=>{if(work+n>cap)throw "budget";work+=n};
 try{
 ck(Q.status==="ADMITTED"&&Q.rows===rows&&Q.cols.length===cols.length,"wire scope");
 let all=(1n<<BigInt(rows))-1n,left=new Set(cols.map((_,i)=>i)),union=0n;
 for(let i=0;i<cols.length;i++){pay(W);ck(cols[i]===Q.cols[i]&&cols[i]>0n&&!(cols[i]&~all),"wire source");union|=cols[i]}
 ck(union===all,"wire uncovered");
 let at=0,group=0;function read(s){pay();ck(Q.tape[at++]===s,"wire symbol")}
 const bank=()=>{if(memo)read("M0");for(let j=0;j<rows;j++)read(memo?"B/0/0/0":"B/0/0");read("I")};
 read("H");if(!local)bank();
 for(let j=0;j<rows;j++){
  let vs=[],before=0n;for(let v of left){pay(W);before|=cols[v];if(cols[v]&bit(j))vs.push(v)}
  if(!vs.length)continue;
  for(let v of vs)left.delete(v);
  let keep=0n;for(let v of left){pay(W);keep|=cols[v]}let retire=before&~keep;
  let g=Q.groups[group],slots=Q.slots[group];ck(g.j===j&&g.before===before&&g.keep===keep&&g.ret===retire&&g.vs.join(",")===vs.join(","),"wire groups");
  read("G0");if(local)bank();
  let choices=[-1,...vs];ck(slots.length===choices.length,"wire slots");
  for(let i=0;i<choices.length;i++){let v=choices[i],u=v<0?0n:cols[v];ck(slots[i].v===v&&slots[i].at===at,"wire choice");read("A0");
   for(let k=0;k<rows;k++){pay(W);let b=bit(k),digits=[];
    for(let x=0;x<2;x++){let C=x?b:0n;
     let fail=(C&~before)||(C&u&b)||(retire&b&~(C|u))||(k===j&&(!!C!==(v<0)));
     digits.push(fail?0:((C|u)&keep&b)?2:1)}
    read("D/"+(digits[0]+3*digits[1])+"/0/0")
   }
  }group++
 }
 read("E");ck(!left.size&&at===Q.tape.length&&group===Q.groups.length&&group===Q.slots.length,"wire end");
 return {status:"VERIFIED",work}
 }catch(e){if(e==="budget")return {status:"UNKNOWN",work};throw e}
}
// Generate the literal finite Agda table for the existing standard
// machine compiler. Terminal states have no transitions.
function agdaText(P){
 const qs=[...P.states,"DONE","EMPTY","FAULT"],as=P.symbols,qi=new Map(qs.map((v,i)=>[v,i])),ai=new Map(as.map((v,i)=>[v,i]));
 let lines=["module DASHI.Mathematics.Complexity.PNPFixedOwnerTape155 where","","-- Generated by scripts/check_pnp_fixed_owner_tape_20261210.js.","-- Source-independent prepared-wire machine; NOT terminal SearchCode.","open import Agda.Builtin.Nat using (Nat; zero; suc)","open import Agda.Builtin.Equality using (_≡_)","open import Agda.Builtin.List using (List; []; _∷_)","open import Data.Maybe.Base using (Maybe; nothing; just)","import Data.Fin.Base as Fin","import DASHI.Mathematics.Complexity.ConcreteTapeMachineLocalityExact as Local","import DASHI.Mathematics.Complexity.StandardSingleTapeMachineExact as TM","import DASHI.Mathematics.Complexity.CodedFiniteStandardMachineExact as Code","import DASHI.Mathematics.Complexity.StandardFiniteTapePresentationExact as Presented","","State : Set","State = Fin.Fin "+qs.length,"Symbol : Set","Symbol = Fin.Fin "+as.length,"","-- All generated numerals are in range; this total conversion saturates.","clip : ∀ {k} → Nat → Fin.Fin (suc k)","clip {zero} n = Fin.zero","clip {suc k} zero = Fin.zero","clip {suc k} (suc n) = Fin.suc (clip {k} n)","","record Entry : Set where","  constructor entry","  field","    target write : Nat","    direction : Local.Direction","","row : Nat → List Entry"];
 for(let i=0;i<P.states.length;i++){
  let entries=as.map(a=>{let [q,b,d]=P.rules.get(qs[i]+"|"+a);return "entry "+qi.get(q)+" "+ai.get(b)+" Local."+({[-1]:"moveLeft",0:"stayPut",1:"moveRight"}[d])+" ∷"});
  lines.push("row "+i+" = -- "+qs[i]);for(let j=0;j<entries.length;j+=5)lines.push("  "+entries.slice(j,j+5).join(" "));lines.push("  []")
 }
 lines.push("row _ = []","","lookup : Nat → List Entry → Maybe Entry","lookup n [] = nothing","lookup zero (x ∷ xs) = just x","lookup (suc n) (x ∷ xs) = lookup n xs","","transition : State → Symbol → Maybe (TM.StandardTransition State Symbol)","transition q a with lookup (Fin.toℕ a) (row (Fin.toℕ q))","... | nothing = nothing","... | just (entry q′ b d) = just (TM.standard-transition (clip q′) (clip b) d)","","machine : TM.StandardSingleTapeMachine State Symbol","machine = record","  { TM.blank = clip 0","  ; TM.initialState = clip 0","  ; TM.acceptingState = clip "+qi.get("DONE"),"  ; TM.transition = transition","  }","","code : Code.CodedFiniteStandardTM","code = Code.compileFiniteStandard machine","","transitionPreserved : ∀ q a →","  TM.transition (Presented.finitePresentedStandardMachine","    (Code.decodeCodedStandardTM code)) q a ≡ transition q a","transitionPreserved = Code.compiledTransitionExact machine","");
 return lines.join("\n")
}
function qualification(D,K){
 const P=compile(true);let seed=1558,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},cases=0,comparisons=0,steps=0,refusals=0,tamper=0,unsupported=0;
 for(let t=0;t<240;t++){
  let rows=1+rnd(6),cols=Array.from({length:1+rnd(9)},()=>BigInt(1+rnd((1<<rows)-1))),Q=prepare(rows,cols,10000000,true),exists=false;
  for(let x=0n;x<1n<<BigInt(cols.length);x++){let seen=0n,ok=true;for(let v=0;v<cols.length;v++)if(x&bit(v)){if(seen&cols[v])ok=false;seen|=cols[v]}if(ok&&seen===(1n<<BigInt(rows))-1n)exists=true;comparisons++}
  if(Q.status!=="ADMITTED"){ck(!exists,"uncovered");unsupported++;continue}
  ck(auditWire(rows,cols,Q,true).status==="VERIFIED","source wire audit");
  let z=run(P,Q,10000000);ck((z.status==="WITNESS")===exists&&z.status!=="UNKNOWN","literal independent truth");steps+=z.steps;cases++;
  ck(run(P,Q,z.steps-1).status==="UNKNOWN"&&run(P,Q,z.steps).status===z.status,"literal exact boundary");refusals++;
  for(let i of [Q.slots[0][0].at,Q.slots[0][0].at+1,Q.tape.length-1]){let T={...Q,tape:Q.tape.slice()};T.tape[i]="_";let bad=false;try{auditWire(rows,cols,T,true)}catch{bad=true}ck(bad,"wire tamper");tamper++}
 }
 // Original CNF generated independently from incidence; read original
 // signed formula through the real compact pull and verify emitted choices.
 let integrated=[];
 for(let [n,d] of [[3,1],[6,1],[9,1],[3,2],[6,2],[9,2],[3,3]]){
  let a=D.coupled(n,d,Array(d).fill(0)),rows=Array.from({length:a.rows},()=>[]);for(let v=0;v<a.cols.length;v++)for(let j=0;j<a.rows;j++)if(a.cols[v]&bit(j))rows[j].push(v+1);
  let F=[];for(let c of rows){F.push(c);for(let i=0;i<c.length;i++)for(let j=i+1;j<c.length;j++)F.push([-c[i],-c[j]])}
  let ingress=D.pullExactOne(a.cols.length,F,10000000);ck(ingress.status==="ADMITTED","original ingress");
  let Q=prepare(ingress.rows.length,ingress.cols,10000000,true),audit=auditWire(ingress.rows.length,ingress.cols,Q,true),z=run(P,Q,90000000);ck(audit.status==="VERIFIED"&&z.status==="WITNESS","original literal");
  let x=0n,w=BigInt(z.witness);for(let i=0;i<ingress.ids.length;i++)if(w&bit(i))x|=bit(ingress.ids[i]-1);
  ck(K.valid(F,x),"original CNF output");integrated.push({n,d,clauses:F.length,ingress:ingress.work,setup:Q.work,audit:audit.work,cells:z.cells,steps:z.steps});steps+=z.steps
 }
 return {cases,comparisons,steps,refusals,tamper,unsupported,integrated}
}

function memoCampaign(D){
 let seed=1559,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},cases=0,checks=0,hits=0,beneficial=0,steps=0,baseSteps=0,example=null;
 const P=compile(true,true),L=compile(true);
 // Parallel original alternatives produce a common failed suffix.
 // Retain both original choice identities, but reuse the checked failure.
 const fixture=[1n,1n,6n,10n,12n];
 for(let t=-1;t<400;t++){
  let rows=t<0?4:1+rnd(7),cols=t<0?fixture:Array.from({length:1+rnd(10)},()=>BigInt(1+rnd((1<<rows)-1)));
  let Q=prepare(rows,cols,10000000,true,true);if(Q.status!=="ADMITTED")continue;
  ck(auditWire(rows,cols,Q,true,10000000,true).status==="VERIFIED","memo audit");
  let a=run(P,Q,20000000),b=run(L,prepare(rows,cols,10000000,true),20000000);
  ck(a.status===b.status&&a.witness===b.witness&&a.status!=="UNKNOWN","memo equivalence");
  let hit=a.visits.memoHit??0;hits+=hit;if(a.steps<b.steps)beneficial++;
  if(hit&&!example)example={rows,cols:cols.map(String),status:a.status,steps:a.steps,base:b.steps,hits:hit};
  ck(run(P,Q,a.steps-1).status==="UNKNOWN","memo cap");checks++;cases++;steps+=a.steps;baseSteps+=b.steps
 }
 ck(hits>0,"memo never exercised");
 return {states:P.states.length,symbols:P.symbols.length,rules:P.rules.size,cases,checks,hits,beneficial,steps,baseSteps,example}
}
module.exports={compile,prepare,run,campaign,auditWire,agdaText,qualification,memoCampaign};
if(require.main===module){
 const D=require("./check_pnp_ndim_boundary_fabric_20261210.js");
 if(process.argv.includes("--emit-agda"))process.stdout.write(agdaText(compile(true,true)));
 else console.log(JSON.stringify(process.argv.includes("--memo")?memoCampaign(D):process.argv.includes("--qualify")?qualification(D,require("./check_pnp_mixed_source_certificate_20261129.js")):campaign(D),null,2))
}
