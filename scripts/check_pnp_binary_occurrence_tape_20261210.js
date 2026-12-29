"use strict";
// §158: source-ordinal sweep, binary countdown and literal compact output.
// Reuse §157 output ABI, §125 binary arithmetic, §158 component retirement.
const M=require("./check_pnp_fixed_owner_tape_20261210.js"),S=require("./check_pnp_interval_owner_tape_20261210.js"),C=require("./check_pnp_component_retirement_tape_20261210.js"),U=require("./check_pnp_occurrence_output_tape_20261210.js");
const ck=(x,m)=>{if(!x)throw Error(m)},bit=i=>1n<<BigInt(i);
function compile(){
 const P=C.compile(),old=new Set(P.states),symbols=P.symbols.concat(["O","P","0","1","Q","Q0","Q1","J","Z","B0","B1","Y0","Y1","X0","X1","X2","K0","K1"]);
 // B0/B1 are binary LSB-first address digits, disjoint from B/... bank.
 const terminal=new Set(["DONE","EMPTY","FAULT"]);
 function delta(q,s){
  if(old.has(q)){const r=P.rules.get(q+"|"+s);return !r?["FAULT",s,0]:r[0]==="DONE"?["outStart",r[1],r[2]]:r}
  const [k,b,c,d]=q.split("/"),go=(p,v=0,w=s)=>[p,w,v],bad=()=>go("FAULT"),next=v=>go(q,v);
  switch(k){
   case "outStart":return s==="E"?go("home",-1):bad();
   case "home":return s==="H"?go("nextAlt",1):next(-1);
   case "nextAlt":if(/^A[012]$/.test(s))return go("seekE/"+Number(s==="A1"),1,"X"+s[1]);if(s==="E")return go("compactFind",1);return next(1);
   case "seekE":return s==="E"?go("scan/"+b,1):next(1);
   case "scan":if(s==="Q")return go("sub/"+b+"/1/0",1);if(s==="Z")return go("back",-1);return next(1);
   // decrement positive binary rank, tracking borrow and whether output nonzero.
   case "sub":if(s==="B0"||s==="B1"){let x=Number(s[1])-Number(c),v=(x+2)%2;return go("sub/"+b+"/"+Number(x<0)+"/"+(Number(d)|v),1,"B"+v)}
    if(s!=="J"||c==="1")return bad();
    return d==="0"?go("mark/"+b,-1):go("scan/"+b,1);
   case "mark":return s==="Q"?go("skipJ/"+b,1,"Q"+b):next(-1);
   case "skipJ":return s==="J"?go("scan/"+b,1):next(1);
   case "back":return /^X[012]$/.test(s)?go("nextAlt",1,"Y"+s[1]):next(-1);
   // completed query headers are copied in original occurrence order.
   case "compactFind":if(s==="Q0"||s==="Q1")return go("write/"+s[1],-1,"K"+s[1]);if(s==="Z")return go("finish",-1);return next(1);
   case "write":return s==="O"?go("writeBit/"+b,1):next(-1);
   case "writeBit":if(s==="P")return go("resume",1,b);return s==="0"||s==="1"?next(1):bad();
   case "resume":return s==="K0"||s==="K1"?go("compactFind",1,"J"):next(1);
   case "finish":if(s==="O")return go("DONE",1);return /^Y[012]$/.test(s)?bad():next(-1);
   default:return bad();
  }
 }
 // include three visited alternative markers; preserve original selected IDs.
 symbols.push("Y2");
 // restore Y markers before output, without affecting acquisition history.
 const delta0=delta;
 function full(q,s){
  if(q==="nextAlt"&&s==="E")return ["restoreAlts",s,-1];
  if(q==="restoreAlts"){if(s==="H")return ["toCompact",s,1];if(/^Y[012]$/.test(s))return [q,"A"+s[1],-1];return [q,s,-1]}
  if(q==="toCompact")return s==="E"?["compactFind",s,1]:[q,s,1];
  return delta0(q,s)
 }
 const states=["boot"],seen=new Set(states),rules=new Map();
 for(let i=0;i<states.length;i++)for(const s of symbols){const r=full(states[i],s);ck(symbols.includes(r[1])&&[-1,0,1].includes(r[2]),"rule");rules.set(states[i]+"|"+s,r);if(!terminal.has(r[0])&&!seen.has(r[0])){seen.add(r[0]);states.push(r[0])}}
 return {states,symbols,rules,entry:"boot"};
}
function prepare(Q,ids,occ){
 ck(Q.status==="ADMITTED"&&ids.length===Q.cols.length&&new Set(ids).size===ids.length,"ids");
 const ranks=new Map();let A=0;for(const group of Q.slots)for(const s of group){A++;if(s.v>=0)ranks.set(ids[s.v],A)}
 const w=Math.ceil(Math.log2(A+1)),tape=Q.tape.concat(["O",...Array(occ.length).fill("P"),"_"]);
 for(const v of occ){const r=ranks.get(v);ck(r>0,"original occurrence");tape.push("Q",...Array.from({length:w},(_,i)=>"B"+Number((BigInt(r)>>BigInt(i))&1n)),"J")}
 tape.push("Z");return {...Q,tape,outputAt:Q.tape.length+1,occ:occ.slice(),A,w};
}
function audit(Q,T,ids,occ){
 let at=0;const read=x=>ck(T.tape[at++]===x,"binary wire");
 for(const s of Q.tape)read(s);read("O");for(const _ of occ)read("P");read("_");
 const byLabel=new Map(ids.map((id,v)=>[id,v])),A=Q.slots.reduce((n,g)=>n+g.length,0),w=Math.ceil(Math.log2(A+1));
 for(const label of occ){read("Q");let n=0,found=false;for(const g of Q.slots){for(const s of g){n++;if(s.v===byLabel.get(label)){found=true;break}}if(found)break}ck(found,"original occurrence");for(let i=0;i<w;i++)read("B"+Number((BigInt(n)>>BigInt(i))&1n));read("J")}
 read("Z");ck(at===T.tape.length&&T.outputAt===Q.tape.length+1&&T.A===A&&T.w===w,"wire boundary");return true
}
function run(P,Q,cap){
 let tape=Q.tape.slice(),q=P.entry,h=0,steps=0,acquisition=null;
 while(!["DONE","EMPTY","FAULT"].includes(q)&&steps<cap){
  const r=P.rules.get(q+"|"+tape[h]);ck(r,"table");tape[h]=r[1];q=r[0];h+=r[2];steps++;ck(h>=0&&h<tape.length,"span");if(q==="outStart")acquisition=steps
 }
 ck(q!=="FAULT","fault "+h+" "+tape[h]);if(q!=="DONE")return {status:q==="EMPTY"?"EMPTY":"UNKNOWN",steps,acquisition};
 let out="";for(let i=h;tape[i]!=="_";i++){ck(tape[i]==="0"||tape[i]==="1","output");out+=tape[i]}
 ck(h===Q.outputAt&&out.length===Q.occ.length,"output head");
 const publication=steps-acquisition,F=tape.length;
 ck(publication<=(5*Q.A+2*Q.occ.length+8)*F,"publication envelope");
 return {status:"WITNESS",out,steps,acquisition,publication,cells:F};
}
function campaign(D){
 const P=compile(),B=C.compile(),V=U.compile();let seed=1582,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 const out={states:P.states.length,symbols:P.symbols.length,rules:P.rules.size,cases:0,positive:0,empty:0,occurrences:0,publication:0,unary:0,cells:0,unaryCells:0,caps:0,tamper:0,scales:[]};
 for(let t=0;t<180;t++){
  let rows=1+rnd(6),cols=Array.from({length:1+rnd(9)},()=>BigInt(1+rnd((1<<rows)-1))),Q=C.prepare(rows,cols);if(Q.status!=="ADMITTED")continue;
  C.audit(rows,cols,Q);const ids=cols.map((_,i)=>1000000000+17*i),occ=Array.from({length:rnd(18)},()=>ids[rnd(ids.length)]),T=prepare(Q,ids,occ);audit(Q,T,ids,occ);
  const a=C.run(B,Q,10000000),b=run(P,T,10000000),u=U.run(V,U.prepareOutput({...Q,tape:Q.baseTape},ids,occ),10000000);
  ck(a.status===b.status&&b.status===u.status&&b.status!=="UNKNOWN","status");
  if(b.status==="WITNESS"){const want=occ.map(v=>Number(!!(BigInt(a.witness)&bit(ids.indexOf(v))))).join("");ck(b.out===want&&b.out===u.out&&b.acquisition===a.steps,"original bits");out.positive++;out.occurrences+=occ.length;out.publication+=b.publication;out.unary+=u.publication;out.cells+=b.cells;out.unaryCells+=u.cells}else out.empty++;
  ck(run(P,T,b.steps-1).status==="UNKNOWN"&&run(P,T,b.steps).status===b.status,"cap");out.caps++;
  let W={...T,tape:T.tape.slice()};W.tape[T.tape.length-1]="J";let bad=false;try{audit(Q,W,ids,occ)}catch{bad=true}ck(bad,"tamper");out.tamper++;out.cases++
 }
 for(const [n,d] of [[3,1],[6,1],[9,1],[3,2],[6,2],[9,3]]){
  const a=D.coupled(n,d,Array(d).fill(0)),F=[],rr=Array.from({length:a.rows},()=>[]);
  for(let v=0;v<a.cols.length;v++)for(let r=0;r<a.rows;r++)if(a.cols[v]&bit(r))rr[r].push(v+1);
  for(const c of rr){F.push(c);for(let i=0;i<c.length;i++)for(let j=i+1;j<c.length;j++)F.push([-c[i],-c[j]])}
  const I=D.pullExactOne(a.cols.length,F,10000000);ck(I.status==="ADMITTED","ingress");
  const Q=C.prepare(I.rows.length,I.cols),occ=F.flat().map(Math.abs);
  // Cap publication on a source-derived prefix of occurrences, not a
  // claim of complete output for the larger source.
  const prefix=occ.slice(0,Math.min(occ.length,128)),T=prepare(Q,I.ids,prefix),b=run(P,T,90000000);
  if(b.status==="WITNESS"){let z=C.run(B,Q,90000000);ck(z.status==="WITNESS"&&prefix.map(v=>Number(!!(BigInt(z.witness)&bit(I.ids.indexOf(v))))).join("")===b.out,"prefix output")}
  out.scales.push({n,d,totalOccurrences:occ.length,published:prefix.length,A:T.A,w:T.w,...b,out:undefined})
 }return out
}
function agdaText(){return M.agdaText(compile()).replaceAll("PNPFixedOwnerTape155","PNPBinaryOccurrenceTape158").replace("check_pnp_fixed_owner_tape_20261210.js","check_pnp_binary_occurrence_tape_20261210.js")}
module.exports={compile,prepare,audit,run,campaign,agdaText};
if(require.main===module)console.log(process.argv.includes("--emit-agda")?agdaText():JSON.stringify(campaign(require("./check_pnp_ndim_boundary_fabric_20261210.js")),null,2));
