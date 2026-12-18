'use strict';
// Johl Brown / DASHI, agent-assisted. Original archive compiler owns input,
// power-of-two initialization, one-cell relocation and EOF. This local
// adapter retains the address and incumbent to the left of disposable
// Section 76 scratch. Fixed diagnostic budget s, not calibrated s(n).
const ck=(x,m)=>{if(!x)throw Error(m)};
const enc=s=>s==="_"?"_":"D:"+s;
function local(F,header,alphabet,sBudget=0){
 const calibrated=typeof sBudget==='object'&&sBudget!==null;
 const K=calibrated?require('./check_pnp_physical_threshold_init.js').threshold(sBudget.b):null;
 ck(calibrated||Number.isSafeInteger(sBudget)&&sBudget>=0,"fixed diagnostic s or fixed denominator");
 const go=(q,s,d=0)=>[q,s,d],bad=s=>go("unknown",s),Z="W/Z",M="W/M:";
 const circ=["G","A","R","N","u","e","o"],ct=circ.map(x=>"W/c:"+x);
 const init=["W/e",...Array(calibrated?0:sBudget).fill("W/S"),"W/e","W/old","W/c:o","W/c:e","W/end"];
 const recipes=[],ids=new Map();
 function add(a,next){const k=JSON.stringify([a,next]);if(!ids.has(k)){ids.set(k,recipes.length);recipes.push({a,next})}return ids.get(k)}
 add(header,"nStart");add(["u"],"nNext");add(["e"],"sStart");add(["u"],"sNext");add(["e"],"addressHome");
 for(const b of ["0","1"]){add([b],"addrNext");add([b],"findOld")}
 for(const c of circ)add([c],"oldNext");add(["O","Z"],"dispatch");
 const emit=(s,a,next)=>{const id=ids.get(JSON.stringify([a,next]));ck(id!==undefined,"fixed recipe");return go("seek/"+id,M+s,1)};
 const ws=["W/H","W/full","W/0","W/1","W/e","W/S","W/old","W/end",Z,"W/sourceHome","W/dest","W/src","W/clearEnd",...ct];
 const tags=[...new Set(["_",...alphabet,...header,...ws,...ws.map(x=>M+x),...(K?.tags??[])])];
 const data=tags.filter(x=>x!=="_").map(enc);
 const fixed=new Set(["init","initN","prepare","prepBlank","prepHome","nStart","nNext","n","sStart","sNext","s","addressHome","addr","addrNext","findOld","old","oldNext","dispatch","chainHome","commitLeft","commitDest","commitSource","sourceRead","commitAppend","returnSource","clearLeft","clear","incHome","carry","back","overflow"]);
 function raw(q,s,b){
  const n=(q,d=0)=>go(q,s,d);
  if(q.startsWith('threshold/')){const z=K.delta(q.slice(10),s);return go(z[0]==='done'||z[0]==='unknown'?z[0]:'threshold/'+z[0],z[1],z[2])}
  if(q.startsWith("initWrite/")){const i=Number(q.slice(10));return s==="_"?go(i+1===init.length?"back":"initWrite/"+(i+1),init[i],i+1===init.length?-1:1):bad(s)}
  if(q.startsWith("chain/")){
   const z=F.delta(q.slice(6),s);
   if(z[0]==="DONE")return go("commitLeft","W/sourceHome",-1);
   if(z[0]==="EMPTY")return go("reject",z[1],z[2]);
   if(["UNKNOWN","FAULT","REJECT"].includes(z[0]))return go("unknown",z[1],z[2]);
   return go("chain/"+z[0],z[1],z[2])
  }
  const [p,ii,jj]=q.split("/"),id=Number(ii),j=Number(jj);
  if(p==="seek")return s===Z?n("write/"+id+"/0"):n(q,1);
  if(p==="write"){const a=recipes[id].a;return j===a.length?go("return/"+id,Z,-1):go("write/"+id+"/"+(j+1),a[j],1)}
  if(p==="return")return s.startsWith(M)?go(recipes[id].next,s.slice(M.length)):n(q,-1);
  if(p==="copy"){
   const v=circ[id];if(s==="W/dest")return go("commitAppend","W/c:"+v,1);
   return s==="W/old"?bad(s):n(q,-1)
  }
  switch(q){
   case "init":return s==="U"?go("initN","W/H",1):bad(s);
   case "initN":return s==="U"?go(q,"W/0",1):s==="_"?go("initWrite/0","W/0",1):bad(s);
   case "prepare":return s==="W/H"?n(q,1):s==="W/end"?n("prepBlank",1):s==="W/full"?bad(s):n(q,1);
   case "prepBlank":return s==="_"?go("prepHome",Z,-1):bad(s);
   case "prepHome":return s==="W/H"?emit(s,header,"nStart"):n(q,-1);
   case "nStart":case "nNext":return n("n",1);
   case "n":return s==="W/0"||s==="W/1"?emit(s,["u"],"nNext"):s==="W/e"?emit(s,["e"],"sStart"):bad(s);
   case "sStart":case "sNext":return n("s",1);
   case "s":return s==="W/S"?emit(s,["u"],"sNext"):s==="W/e"?emit(s,["e"],"addressHome"):bad(s);
   case "addressHome":return s==="W/H"?n("addr",1):n(q,-1);
   case "addr":return s==="W/0"||s==="W/1"?emit(s,[s.at(-1)],"addrNext"):s==="W/e"&&(b===0||b===1)?emit(s,[String(b)],"findOld"):bad(s);
   case "addrNext":return n("addr",1);
   case "findOld":return s==="W/old"?n("old",1):n(q,1);
   case "old":return ct.includes(s)?emit(s,[s.slice(4)],"oldNext"):s==="W/end"?emit(s,["O","Z"],"dispatch"):bad(s);
   case "oldNext":return n("old",1);
   case "dispatch":return s===Z?go("chainHome","_",-1):n(q,1);
   case "chainHome":return s==="H"?n("chain/"+F.entry):n(q,-1);
   case "commitLeft":return s==="W/old"?n("commitDest",1):n(q,-1);
   case "commitDest":return go("commitSource","W/dest",1);
   case "commitSource":return s==="W/sourceHome"?n("sourceRead",1):n(q,1);
   case "sourceRead":return s==="Q/incEnd"?go("clearLeft","W/clearEnd",-1):circ.includes(s)?go("copy/"+circ.indexOf(s),"W/src",-1):bad(s);
   case "commitAppend":return s==="W/src"||s==="W/clearEnd"?bad(s):go("returnSource","W/dest",1);
   case "returnSource":return s==="W/src"?go("sourceRead","_",1):n(q,1);
   case "clearLeft":return s==="W/dest"?go("clear","W/end",1):n(q,-1);
   case "clear":return s==="W/clearEnd"?go("incHome","_",-1):go(q,"_",1);
   case "incHome":return s==="W/H"?n("carry",1):n(q,-1);
   case "carry":return s==="W/0"?go("back","W/1",-1):s==="W/1"?go(q,"W/0",1):s==="W/e"?n("overflow",-1):bad(s);
   case "back":return s==="W/H"?go("done",s):n(q,-1);
   case "overflow":return s==="W/H"?go("done","W/full"):n(q,-1);
   default:return bad(s)
  }
 }
 const chain=F.controlStates??(Array.isArray(F.states)?F.states:null);
 const controlStates=chain?[...new Set([...fixed,...chain.map(q=>"chain/"+q),...(K?.states??[]).map(q=>"threshold/"+q),...init.map((_,i)=>"initWrite/"+i),...circ.map((_,i)=>"copy/"+i),...recipes.flatMap((r,i)=>["seek/"+i,"return/"+i,...Array.from({length:r.a.length+1},(_,j)=>"write/"+i+"/"+j)])])]:null;
 const stateSet=controlStates?new Set(controlStates):null,tagSet=new Set(tags);
 const hasState=q=>{
  if(stateSet)return stateSet.has(q);
  // Legacy standalone diagnostic adapters without a supplied inventory.
  if(fixed.has(q)||q.startsWith("chain/"))return true;
  if(q.startsWith('threshold/'))return !!K&&K.states.includes(q.slice(10));
  let [p,i,j]=q.split("/");i=Number(i);j=Number(j);
  return p==="initWrite"&&Number.isInteger(i)&&i>=0&&i<init.length||p==="copy"&&Number.isInteger(i)&&i>=0&&i<circ.length||
   ["seek","write","return"].includes(p)&&Number.isInteger(i)&&i>=0&&i<recipes.length&&(p!=="write"||Number.isInteger(j)&&j>=0&&j<=recipes[i].a.length)
 };
 return {data,states:controlStates,init:K?'threshold/'+K.entry:'init',update:"prepare",eof:s=>s===enc("W/full"),abortSafe:q=>q.startsWith("chain/"),abortBoundary:s=>s===enc("W/end"),hasState,delta(q,s,b){
  const v=s==="U"?"U":s==="_"?"_":s.startsWith("D:")?s.slice(2):null;
  if(v===null||!hasState(q))return ["unknown",s,0];
  const z=raw(q,v,b),out=enc(z[1]);
  // All malformed state/symbol pairs have a diagnostic refusal; never
  // invent an exact negative or a new unbounded control name.
  if(!tagSet.has(z[1])||!["done","reject","unknown"].includes(z[0])&&!hasState(z[0]))return ["unknown",s,0];
  return [z[0],out,z[2]]
 }}
}
// Interpret the ORIGINAL symbolic archive dispatch on the indexed product
// tape. Input take is never contracted. No host-side per-bit frame writes.
function run(M,word,Index,cap=10000000000,observe=null,stop=null,resume=null){
 const T=new Index.Tape(128),blank=JSON.stringify(M.blank);
 const cell=s=>s===blank?"_":s,uncell=s=>s==="_"?M.blank:JSON.parse(s);
 let q=JSON.stringify(M.entry),h=0,t=0,cursor=0,extent=0,dispatch=0,lookups=0,rowQ=null,rowInput=-1,row=new Map(),skips=0,shifts=0;
 if(resume){
  ck(resume.word===word.join('')&&Number.isSafeInteger(resume.t)&&resume.t>=0&&resume.t<=cap&&Number.isSafeInteger(resume.h)&&resume.h>=0&&Number.isSafeInteger(resume.cursor)&&resume.cursor>=0&&resume.cursor<=word.length&&Number.isSafeInteger(resume.extent)&&resume.extent>=resume.h&&Array.isArray(resume.runs),'checkpoint shape');
  ({q,h,t,cursor,extent,dispatch,lookups,skips,shifts}=resume);
  let p=0;for(let [len,s] of resume.runs){ck(Number.isSafeInteger(len)&&len>0&&p+len<=extent+1,'checkpoint run');if(s!=='_'){let v=uncell(s);ck(M.symbols.some(w=>JSON.stringify(w)===JSON.stringify(v)),'checkpoint alphabet');for(let i=0;i<len;i++)T.set(p+i,s)}p+=len}ck(p===extent+1,'checkpoint extent');
 }
 const lookup=(q,s)=>{
  const b=cursor<word.length?word[cursor]:2;
  if(q!==rowQ||b!==rowInput){rowQ=q;rowInput=b;row=new Map()}
  if(row.has(s))return row.get(s);
  const z=M.dispatch(JSON.parse(q),uncell(s),b),r=[JSON.stringify(z[0]),cell(JSON.stringify(z[1])),z[2],z[3]];
  row.set(s,r);lookups++;return r
 };
 const guard=(q,s)=>{const z=lookup(q,s);return z[3]?["input-take",z[1],z[2]]:z};
 while(!["-1","-2","-3"].includes(q)&&t<cap){
  ck(h>=0,"archive left");const phase=JSON.parse(q)[0];
  if(stop&&stop({q:JSON.parse(q),h,t,cursor,T,uncell}))break;
  if(observe&&(phase==="read"||phase==="sub"&&JSON.parse(q)[1]==="prepare"))observe({q:JSON.parse(q),h,t,cursor,T,uncell});
  if(phase==="clearOldL")shifts++;
  const s=T.get(h),z=lookup(q,s);dispatch++;
  if(!z[3]&&z[0]===q&&z[1]===s&&[-1,1].includes(z[2])){
   const k=T.scan(q,h,z[2],cap-t,0,guard);ck(k>0,"archive scan");h+=z[2]*k;t+=k;skips+=k-1
  }else{T.set(h,z[1]);q=z[0];h+=z[2];t++;if(z[3])cursor++}
  extent=Math.max(extent,h)
 }
 return {q,h,t,cursor,extent,dispatch,lookups,skips,shifts,work:T.work,T,uncell}
}
// Host checkpoint of an already executed configuration, not a proof of
// its reachability. Bind to the same immutable machine and word at caller.
function checkpoint(r,word){
 const {q,h,t,cursor,extent,dispatch,lookups,skips,shifts,T}=r,runs=[];
 for(let i=0;i<=extent;i++){let s=T.get(i),last=runs.at(-1);if(last&&last[1]===s)last[0]++;else runs.push([1,s])}
 return {q,h,t,cursor,extent,dispatch,lookups,skips,shifts,word:word.join(''),runs};
}

 // Freeze ONE total deterministic table before either compiler sees it.
 // Accept must be absorbing so exact-clock acceptance is equivalent to
 // acceptance by that clock. This validates shape, NOT SAT correctness.
function freezeDecision(M){
 const {states,alphabet,blank,zero,one,initial,accept}=M;
 ck(Number.isSafeInteger(states)&&states>0&&Number.isSafeInteger(alphabet)&&alphabet>=3,"decision dimensions");
 const inRange=(v,n)=>Number.isSafeInteger(v)&&v>=0&&v<n;
 ck([blank,zero,one].every(v=>inRange(v,alphabet))&&new Set([blank,zero,one]).size===3&&[initial,accept].every(v=>inRange(v,states)),"decision ABI");
 const rows=[];
 for(let q=0;q<states;q++){
  const row=[];for(let a=0;a<alphabet;a++){
   const z=M.step(q,a);ck(Array.isArray(z)&&z.length===3&&inRange(z[0],states)&&inRange(z[1],alphabet)&&[-1,0,1].includes(z[2]),"total decision rule");
   ck(q!==accept||z[0]===accept&&z[1]===a&&z[2]===0,"absorbing acceptance");
   row.push(Object.freeze([...z]))
  }rows.push(Object.freeze(row))
 }
 Object.freeze(rows);
 return Object.freeze({states,alphabet,blank,zero,one,initial,accept,step(q,a){return rows[q]?.[a]??null}})
}
function decisionFreezeCampaign(){
 let reads=0;const M={states:3,alphabet:3,blank:2,zero:0,one:1,initial:0,accept:1,step(q,a){reads++;return [q===0?2:q,a,0]}};
 let F=freezeDecision(M);ck(reads===9,"one table materialization");
 M.step=()=>null;let checks=0;for(let r=0;r<10;r++)for(let q=0;q<3;q++)for(let a=0;a<3;a++){ck(JSON.stringify(F.step(q,a))===JSON.stringify([q===0?2:q,a,0]),"frozen decision");checks++}
 let refused=0;for(let bad of [{...M,step:()=>null},{...M,step(q,a){return [3,a,0]}},{...M,step(q,a){return [q,a,2]}},{...M,step(q,a){return [0,a,0]}},{...M,zero:2,step(q,a){return [q,a,0]}}]){
  try{freezeDecision(bad)}catch(e){refused++;continue}throw Error("bad table admitted")
 }
 return {reads,checks,refused}
}

function buildRecurrent(Base,G,V,J,Tab,P,Arc,GB,CB,Sel,Tem,Outer,Decode,Publish,mode="success",options={}){
 const a=G.gateProgram(J.assembler,false,false,true),A=V.compiler(a.program,a.regs,a.io);
 const d=G.gateProgram(J.assembler,true,true),D=V.compiler(d.program,d.regs,d.io),IP=P.producer(Arc.cookCNFLocal(),false),DP=GB.compose(D,IP);
 const shared=options.machine?freezeDecision(options.machine):null,clock=options.clock??{c:1,d:0};
 ck(!shared||options.b!==undefined,"shared decision table requires calibrated mode");
 const inner=shared??{states:2,alphabet:3,blank:2,zero:0,one:1,initial:0,accept:1,step(q,a){return q===0?[0,a,0]:null}};
 const td=Tab.tableauProgram(J.assembler,inner),T=V.compiler(td.program,td.regs,td.io),B=CB.bridge(Arc.polynomialClockLocal(clock.c,clock.d),td.regs);
 const jd=J.joinProgram(),JM=V.compiler(jd.program,jd.regs,jd.io),C=Base.compose(A,D,DP,B,T,JM,d.regs,jd.regs);
 const outer=shared??{states:2,alphabet:3,blank:2,zero:0,one:1,initial:0,accept:1,step(q,a){return mode==="unknown"?null:[mode==="empty"?0:1,a,0]}};
 const OP=P.producer(Arc.cookCNFLocal(),true),JP=GB.compose(JM,OP),TP=Tem.templateMachine(Arc.canonicalStandardCall(outer,clock.c,clock.d),clock.d),S=Sel.selectorMachine(TP),Q=Outer.compose(C,JP,S);
 const dd=V.decoderProgram(),DC=V.compiler(dd.program,dd.regs,dd.io);
 const extra=[...A.tags,...D.tags,...T.tags,...JM.tags,...IP.tags,...OP.tags,...B.tags,...TP.tags,"Q/AH","Q/AO","Q/AZ","Q/TH","Q/TO","Q/TZ","Q/end"];
 const DB=Decode.bridge(DC,dd.regs,TP.tags.flatMap(s=>[s,...["-","U","T","D"].map(m=>s+"@"+m)]),true,extra);
 const F=Publish.compose(Q,DB,DC,Publish.retirement());
 const tags=[...extra,...DB.tags,...DC.tags,...TP.tags.flatMap(s=>["U","T","D"].map(m=>s+"@"+m)),"Q/inc","Q/incEnd","Q/source","Q/new","Q/copied","Q/right",
 ...[...extra,"Q/AH","Q/AO","Q/AZ","Q/TH","Q/TO","Q/TZ"].map(s=>"Q/mark:"+s)];
 ck(Array.isArray(F.controlStates)&&F.controlStates.includes(F.entry),"finite composed inventory");
 const L=local(F,A.frame([]).slice(0,-2),tags,options.b===undefined?0:{b:options.b}),M=options.indexed?Arc.compileIndexed(L):Arc.compile(L,{symbolic:true});
 return {L,M,shared:!!shared,clock};
}
function campaign(Base,G,V,J,Tab,P,Arc,GB,CB,Sel,Tem,Outer,Index,Decode,Publish,mode="success",options={}){
 const {M,shared,clock}=buildRecurrent(Base,G,V,J,Tab,P,Arc,GB,CB,Sel,Tem,Outer,Decode,Publish,mode,options),reads=options.priorReads?.slice()??[],stages=options.priorStages?.slice()??[];
 const word=options.word??[0,1],seen=new Set(),stageNames=["outer/base/A/","outer/base/D/","outer/base/B/","outer/base/T/","outer/base/J/","outer/outer/","outer/sel/","decodeBridge/","decode/","retire/"];
 const result=run(M,word,Index,options.cap??10000000000,({q,h,t,cursor,T,uncell})=>{
  if(q[0]!=="read")return;
  const view=[];for(let i=h;i<h+10000;i++){let s=uncell(T.get(i))[2];view.push(s);if(s===enc("W/end"))break}
  reads.push({h,t,cursor,view});
 },options.b===undefined?null:({q,h,t,cursor,T,uncell})=>{
  if(q[0]!=="sub"||!q[1].startsWith("chain/"))return false;
  const name=stageNames.find(p=>q[1].slice(6).startsWith(p));if(name&&!seen.has(reads.length+":"+name)){seen.add(reads.length+":"+name);stages.push({name,q:q[1],h,t,cursor,update:reads.length})}
  return !!options.stopStage&&name===options.stopStage;
 },options.resume??null);
 const {T:mem,uncell,...r}=result;
 if(options.b!==undefined){
  const n=Math.log2(word.length);ck(Number.isInteger(n)&&n>=1,"positive threshold fixture");
  const initial=reads[0]?.view;ck(initial?.[0]===enc("W/H"),"calibrated initial frame");
  let s=initial.filter(v=>v===enc("W/S")).length;ck(BigInt(s)**BigInt(options.b)<=1n<<BigInt(n)&&BigInt(s+1)**BigInt(options.b)>1n<<BigInt(n),"original threshold");
  for(let i=0;i<word.length;i++)ck(uncell(mem.get(i+1))[0]===String(word[i]),"original archive immutable");
  mem.audit();
  // Verify every observed incumbent against the original prefix, even
  // though the decision machines in this diagnostic are synthetic.
  const bitval=(a,k)=>Number(a[k]);
  function circuit(view){let p=view.indexOf(enc("W/old"))+1,gates=[];const take=()=>view[p++]?.slice(6),unary=()=>{let i=0,a;while((a=take())==="u")i++;ck(a==="e","incumbent unary");return i};let a;while((a=take())==="G"){let op=take(),x=unary(),y=unary();ck(["A","R","N"].includes(op)&&x<n+gates.length&&y<n+gates.length,"incumbent gate");gates.push([op,x,y])}ck(a==="o","incumbent output");let out=unary();ck(out<n+gates.length&&gates.length<=s&&view[p]===enc("W/end"),"incumbent bound");return {gates,out}}
  let checked=0;for(let i=0;i<reads.length;i++){let a=reads[i].view,C=circuit(a),address=a.slice(1,n+1).reduce((v,z,j)=>v+(z===enc("W/1")?2**j:0),0);ck(address===(i%word.length)&&a[0]===enc(i===word.length?"W/full":"W/H"),"prefix address");for(let k=0;k<i;k++){let v=Array.from({length:n},(_,j)=>(k>>j)&1);for(let [op,x,y] of C.gates)v.push(op==="A"?v[x]&v[y]:op==="R"?v[x]|v[y]:1-v[x]);ck(v[C.out]===word[k],"original prefix circuit");checked++}}
  if(r.q==="-1")ck(reads.length===word.length+1&&r.shifts===word.length,"complete recurrence");
  return {...r,mode,reads,stages,fixture:{n,s,b:options.b,word,synthetic:!shared,decisionCorrectness:"not established by this diagnostic",decisionTable:shared?"shared frozen supplied table":"distinct diagnostic tables",clock},checked,complete:r.q==="-1",bounded:r.t===(options.cap??10000000000),...(options.checkpoint?{checkpoint:checkpoint(result,word)}:{})};
 }
 ck(r.q===(mode==="success"?"-1":mode==="empty"?"-2":"-3"),"archive result "+JSON.stringify(r));
 ck(r.cursor===2&&reads.length===(mode==="success"?3:1),"archive read count");
 for(let i=0;i<reads.length;i++){
  const want=[enc(i===2?"W/full":"W/H"),enc(i===1?"W/1":"W/0"),enc("W/e"),enc("W/e"),enc("W/old"),enc("W/c:o"),enc("W/c:e"),enc("W/end")];
  ck(JSON.stringify(reads[i].view)===JSON.stringify(want),"persistent state "+JSON.stringify(reads[i]))
 }
 for(let i=0;i<word.length;i++)ck(uncell(mem.get(i+1))[0]===String(word[i]),"archive immutability");
 ck(uncell(mem.get(3))[0]===">","exact EOF");
 if(mode!=="success"){
  for(let i=0;i<8;i++)ck(uncell(mem.get(i+1))[2]===reads[0].view[i],"failed incumbent retained");
  ck(r.h===8,"abort returns to persistent end");
  for(let i=9;i<=r.extent;i++)ck(["_","R"].includes(uncell(mem.get(i))[2]),"failed scratch retired");
 }
 if(mode==="success"){ck(r.shifts===2,"original relocation twice");mem.audit()}
 return {...r,mode,reads,fixture:{n:1,s:0,word,synthetic:true}}
}

function localInventoryCampaign(){
 const F={entry:"a",controlStates:["a","b"],delta(q,s){return q==="a"?["b",s,0]:["DONE",s,0]}};
 const rows=[];for(let s of [0,1,2]){
  let P=local(F,["H","I"],["H","I","O","Z","U","Q/incEnd","G","A","u","e","o"],s),checks=0,unknown=0;
  let symbols=["_","U",...P.data],set=new Set(symbols);
  for(let q of P.states)for(let a of symbols)for(let b of [0,1,2]){
   let z=P.delta(q,a,b);ck(set.has(z[1])&&[-1,0,1].includes(z[2])&&(["done","reject","unknown"].includes(z[0])||P.hasState(z[0])),"inventory closure");
   checks++;unknown+=Number(z[0]==="unknown")
  }
  for(let q of ["chain/invented/99","threshold/fake","write/0/999999","copy/0.5"]){ck(!P.hasState(q)&&P.delta(q,"_",0)[0]==="unknown","unbounded state refused")}
  rows.push({s,states:P.states.length,symbols:symbols.length,checks,unknown})
 }return rows
}


 // §92: exact indexed dispatch on ONE original composed local table.
 // Sample global rows, then compare actual physical prefix and
 // checkpoint through the first prepared gate entry. No full recurrence.
 function indexedRecurrentEntryCampaign(Base,G,V,J,Tab,P,Arc,GB,CB,Sel,Tem,Outer,Index,Decode,Publish){
  const M={states:2,alphabet:3,blank:2,zero:0,one:1,initial:0,accept:1,step(q,a){return [1,a,0]}};
  const {L,M:A}=buildRecurrent(Base,G,V,J,Tab,P,Arc,GB,CB,Sel,Tem,Outer,Decode,Publish,"success",
    {machine:M,b:101,clock:{c:1,d:0}});
  const I=Arc.compileIndexed(L),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  let stateRoundtrips=0,rowChecks=0;
  const states=[0,1,2,3,4,5,8,12,17,20,24,28,I.stateCount-1];
  for(let q=0;q<I.stateCount;q+=7919)states.push(q);
  for(const q of new Set(states)){
   const Q=I.decodeState(q);ck(I.encodeState(Q)===q,"actual state roundtrip");stateRoundtrips++;
   for(const w of [0,1,2,3,4,5,7,11,17,31,I.symbolCount-1])for(let b of [0,1,2]){
    let r=I.step(q,w,b),x=A.dispatch(Q,I.decodeSymbol(w),b);
    ck(eq(x,[I.decodeState(r[0]),I.decodeSymbol(r[1]),r[2],r[3]]),"actual numeric product row");rowChecks++
   }
  }
  const word=[0,1],stop=({q})=>q[0]==="sub"&&q[1].startsWith("chain/outer/base/A/");
  const x=run(A,word,Index,2000000,null,stop),y=run(I,word,Index,2000000,null,stop);
  ck(stop({q:JSON.parse(x.q)})&&stop({q:JSON.parse(y.q)}),"original prepared gate entry");
  ck(eq(checkpoint(x,word),checkpoint(y,word)),"original numeric/symbolic checkpoint");
  return {localStates:L.states.length,localSymbols:L.data.length+2,productStates:I.stateCount,productSymbols:I.symbolCount,
   possibleRows:String(BigInt(I.stateCount)*BigInt(I.symbolCount)*3n),stateRoundtrips,rowChecks,
   entry:{q:JSON.parse(x.q),t:x.t,h:x.h,cursor:x.cursor,extent:x.extent,checkpointRuns:checkpoint(x,word).runs.length}};
 }

module.exports={indexedRecurrentEntryCampaign,local,run,checkpoint,freezeDecision,decisionFreezeCampaign,localInventoryCampaign,buildRecurrent,campaign};
if(require.main===module)console.log(JSON.stringify(campaign(require("./check_pnp_physical_archive_join_bridge.js"),require("./check_pnp_physical_gate_cnf.js"),require("./check_pnp_physical_selector_decode.js"),require("./check_pnp_physical_tableau_join.js"),require("./check_pnp_physical_clocked_tableau.js"),require("./check_pnp_physical_nested_template_producer.js"),require("./check_pnp_terminal_archive_compiler.js"),require("./check_pnp_physical_gate_template_bridge.js"),require("./check_pnp_physical_template_clock_tableau_bridge.js"),require("./check_pnp_physical_guarded_selector.js"),require("./check_pnp_physical_mismatch_template.js"),require("./check_pnp_physical_archive_outer_bridge.js"),require("./check_pnp_physical_interval_tape.js"),require("./check_pnp_physical_selector_decode_bridge.js"),require("./check_pnp_physical_archive_publish_bridge.js"),process.argv[2]??"success")));
