"use strict";
// §157: literal occurrence output after §156 acquisition. Unary ordinal
// lookup is intentionally a simple paid reference, not efficient ingress.
// Reuse §155 finite table, original occurrence ABI and §156 slot wire.
const M=require("./check_pnp_fixed_owner_tape_20261210.js"),S=require("./check_pnp_interval_owner_tape_20261210.js");
const ck=(x,m)=>{if(!x)throw Error(m)},bit=i=>1n<<BigInt(i);
function compile(local=true){
 const P=M.compile(local,local),symbols=P.symbols.concat(["O","P","0","1","Q","QX","QD","U","V","J","Z","X0","X1","X2"]);
 const terminal=new Set(["DONE","EMPTY","FAULT"]);
 const old=new Set(P.states),as=new Set(["A0","A1","A2"]);
 function delta(q,s){
  if(old.has(q)){const r=P.rules.get(q+"|"+s);if(!r)return ["FAULT",s,0];return r[0]==="DONE"?["outStart",r[1],r[2]]:r}
  const [k,b]=q.split("/"),go=(p,d=0,z=s)=>[p,z,d],bad=()=>go("FAULT");
  switch(k){
   case "outStart":return s==="E"?go("seekQ",1):bad();
   case "seekQ":if(s==="Q")return go("query/0",1,"QX");if(s==="Z")return go("finish", -1);return go(q,1);
   case "query":if(s==="V")return go(q,1);if(s==="U")return go("toHome",-1,"V");if(s==="J")return go("restore/"+b,-1);return bad();
   case "toHome":return s==="H"?go("findAlt",1):go(q,-1);
   case "findAlt":if(as.has(s))return go("return/"+Number(s==="A1"),1,"X"+s[1]);return s==="E"?bad():go(q,1);
   case "return":return s==="QX"?go("query/"+b,1):go(q,1);
   case "restore":if(s==="H")return go("toOut/"+b,1);return /^X[012]$/.test(s)?go(q,-1,"A"+s[1]):go(q,-1);
   case "toOut":return s==="O"?go("publish/"+b,1):go(q,1);
   case "publish":if(s==="P")return go("complete",1,b);return s==="0"||s==="1"?go(q,1):bad();
   case "complete":return s==="QX"?go("seekQ",1,"QD"):go(q,1);
   case "finish":return s==="O"?go("DONE",1):go(q,-1);
   default:return bad();
  }
 }
 const states=["boot"],seen=new Set(states),rules=new Map();
 for(let i=0;i<states.length;i++)for(const s of symbols){const r=delta(states[i],s);ck(symbols.includes(r[1])&&[-1,0,1].includes(r[2]),"rule");rules.set(states[i]+"|"+s,r);if(!terminal.has(r[0])&&!seen.has(r[0])){seen.add(r[0]);states.push(r[0])}}
 return {states,symbols,rules,entry:"boot"};
}
// Prepared wire includes only source-derived occurrence addresses, not bits.
// ids map incidence column IDs to original variable labels.
// The unary address counts ALL original alternatives, including skips.
function prepareOutput(Q,ids,occ){
 ck(Q.status==="ADMITTED"&&ids.length===Q.cols.length&&new Set(ids).size===ids.length,"ids");
 const ranks=new Map();let rank=0;
 for(const group of Q.slots)for(const s of group){rank++;if(s.v>=0)ranks.set(ids[s.v],rank)}
 const tape=Q.tape.concat(["O",...Array(occ.length).fill("P"),"_"]);
 for(const v of occ){const r=ranks.get(v);ck(r>0,"unsupported occurrence");tape.push("Q",...Array(r).fill("U"),"J")}
 tape.push("Z");return {...Q,tape,outputAt:Q.tape.length+1,occ:occ.slice()};
}
function auditOutput(Q,T,ids,occ){
 let at=0;const read=x=>ck(T.tape[at++]===x,"output wire");
 for(const s of Q.tape)read(s);
 read("O");for(const _ of occ)read("P");read("_");
 const byLabel=new Map(ids.map((id,v)=>[id,v]));
 // Independently derive original ordinal from actual source choice slots.
 for(const label of occ){read("Q");let n=0,found=false;for(const group of Q.slots){for(const s of group){n++;if(s.v===byLabel.get(label)){found=true;break}}if(found)break}
  ck(found,"source occurrence");for(let j=0;j<n;j++)read("U");read("J")}
 read("Z");ck(at===T.tape.length&&T.outputAt===Q.tape.length+1,"wire boundary");return true;
}
// Exact publication clock from original prepared address layout. For
// each unary step i at marker q, the full round trip costs 2q+2i,
// independent of the chosen alternative's physical position.
// Restoring and publishing costs 2q+2r+2. The outer sweeps telescope.
function publicationClock(Q){
 const e=Q.outputAt-2,z=Q.tape.length-1;let n=2*(z-e);
 for(let q=Q.outputAt;q<z;q++)if(Q.tape[q]==="Q"){
  let r=0;while(Q.tape[q+1+r]==="U")r++;
  ck(Q.tape[q+1+r]==="J"&&r>0,"query clock layout");
  n+=(r+1)*(2*q+r+2);
 }
 return n;
}
function run(P,Q,cap){
 let tape=Q.tape.slice(),q=P.entry,h=0,steps=0,acquisition=null;
 while(!["DONE","EMPTY","FAULT"].includes(q)&&steps<cap){
  const r=P.rules.get(q+"|"+tape[h]);ck(r,"table");
  tape[h]=r[1];q=r[0];h+=r[2];steps++;ck(h>=0&&h<tape.length,"span");
  if(q==="outStart")acquisition=steps;
 }
 ck(q!=="FAULT","fault "+h+" "+tape[h]);if(q!=="DONE")return {status:q==="EMPTY"?"EMPTY":"UNKNOWN",steps,acquisition};
 // Same terminal head-to-first-blank ABI; no source-dependent host decoder.
 let out="";for(let j=h;tape[j]!=="_";j++){ck(tape[j]==="0"||tape[j]==="1","output ABI");out+=tape[j]}
 ck(h===Q.outputAt,"output head");
 ck(steps-acquisition===publicationClock(Q),"exact publication clock");
 return {status:"WITNESS",out,steps,acquisition,publication:steps-acquisition,cells:tape.length};
}
function campaign(){
 const P=compile(),B=M.compile(true,true);let seed=157,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 let z={states:P.states.length,symbols:P.symbols.length,rules:P.rules.size,cases:0,positive:0,empty:0,occurrences:0,steps:0,acquisition:0,publication:0,caps:0,tamper:0,example:null};
 for(let t=0;t<140;t++){
  const rows=1+rnd(5),cols=Array.from({length:1+rnd(7)},()=>BigInt(1+rnd((1<<rows)-1))),Q=S.prepareSparse(rows,S.supportsFromMasks(rows,cols));
  if(Q.status!=="ADMITTED")continue;
  const ids=cols.map((_,i)=>1000000000+17*i),occ=Array.from({length:1+rnd(12)},()=>ids[rnd(ids.length)]);
  const T=prepareOutput(Q,ids,occ);auditOutput(Q,T,ids,occ);
  const a=M.run(B,Q,10000000),b=run(P,T,10000000);ck(a.status===b.status&&b.status!=="UNKNOWN","status");
  if(b.status==="WITNESS"){const want=occ.map(v=>Number(!!(BigInt(a.witness)&bit(ids.indexOf(v))))).join("");ck(b.out===want&&b.acquisition===a.steps,"original occurrence / clock");
   z.positive++;z.occurrences+=occ.length;z.acquisition+=b.acquisition;z.publication+=b.publication;if(!z.example)z.example={rows,cols:cols.map(String),occ,...b};
  }else z.empty++;
  ck(run(P,T,b.steps-1).status==="UNKNOWN"&&run(P,T,b.steps).status===b.status,"cap");z.caps++;
  for(const pos of [T.outputAt,T.tape.length-1]){let U={...T,tape:T.tape.slice()};U.tape[pos]="X0";let bad=false;try{auditOutput(Q,U,ids,occ)}catch{bad=true}ck(bad,"tamper");z.tamper++}
  z.cases++;z.steps+=b.steps;
 }return z;
}
function originalCampaign(D){
 const P=compile(),B=M.compile(true,true);let out=[];
 for(const [rows,cols] of [[2,[1n,2n,3n]],[3,[3n,5n,6n]],[3,[1n,2n,4n,7n]],[4,[1n,1n,6n,10n,12n]],[4,[1n,2n,4n,8n,3n,12n]]]){
  const F=[],rr=Array.from({length:rows},()=>[]);
  for(let v=0;v<cols.length;v++)for(let r=0;r<rows;r++)if(cols[v]&bit(r))rr[r].push(v+1);
  for(const c of rr){F.push(c);for(let i=0;i<c.length;i++)for(let j=i+1;j<c.length;j++)F.push([-c[i],-c[j]])}
  const I=D.pullExactOne(cols.length,F,1000000);ck(I.status==="ADMITTED","original ingress");
  const Q=S.prepareSparse(I.rows.length,S.supportsFromMasks(I.rows.length,I.cols));
  const dense=M.prepare(I.rows.length,I.cols,1000000,true,true);S.audit(Q,dense);
  // CNF tree uses original clause and literal order, including negative
  // occurrences, whose output is the VARIABLE value (not literal truth).
  const occ=F.flat().map(Math.abs),T=prepareOutput(Q,I.ids,occ);auditOutput(Q,T,I.ids,occ);
  const a=M.run(B,Q,10000000),b=run(P,T,90000000);ck(a.status===b.status,"original status");
  if(b.status==="WITNESS"){
   const values=new Map();for(let i=0;i<occ.length;i++){const x=b.out[i]==="1";ck(!values.has(occ[i])||values.get(occ[i])===x,"repeat occurrence");values.set(occ[i],x)}
   ck(F.every(c=>c.some(l=>values.get(Math.abs(l))===(l>0))),"original signed CNF");
   ck(a.steps===b.acquisition,"acquisition unchanged");
  }
  ck(run(P,T,b.steps-1).status==="UNKNOWN"&&run(P,T,b.steps).status===b.status,"original cap");
  out.push({rows,columns:cols.length,clauses:F.length,occurrences:occ.length,...b})
 }
 return out;
}
function rigidityCampaign(){
 let pairs=0,inhabited=0,counts=[];
 // k independent prefix choices, suffix singletons. Each live coverage
 // has exactly one complementary suffix. The family has an easy witness.
 for(let k=1;k<=10;k++){
  const F=(1n<<BigInt(2*k))-1n,seen=new Set();
  for(let x=0;x<2**k;x++){let c=0n;for(let i=0;i<k;i++)c|=bit(2*i+((x>>i)&1));const suffix=F^c;ck(!(suffix&c)&&(suffix|c)===F&&!seen.has(suffix),"unique complement");seen.add(suffix);inhabited++}
  // all pairs of different incoming configurations: suffix of a rejects b
  for(const s of seen)for(const t of seen)if(s!==t){ck((F^t)&s,"cross rejection");pairs++}
  counts.push({k,width:2*k,productive:seen.size});
 }return {pairs,inhabited,counts};
}
function agdaText(){return M.agdaText(compile()).replaceAll("PNPFixedOwnerTape155","PNPOccurrenceOutputTape157").replace("check_pnp_fixed_owner_tape_20261210.js","check_pnp_occurrence_output_tape_20261210.js").replace("Source-independent prepared-wire machine; NOT terminal SearchCode.","Prepared acquisition + literal occurrence output; NOT canonical input SearchCode.")}
module.exports={compile,prepareOutput,auditOutput,publicationClock,run,campaign,originalCampaign,rigidityCampaign,agdaText};
if(require.main===module){if(process.argv.includes("--emit-agda"))process.stdout.write(agdaText());else console.log(JSON.stringify({output:campaign(),rigidity:rigidityCampaign(),original:originalCampaign(require('./check_pnp_ndim_boundary_fabric_20261210.js'))},null,2))}
