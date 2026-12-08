'use strict';
// Johl Brown / DASHI, ChatGPT assisted. Compose §125 original-coordinate sweep with fixed-table canonical publication; no host merge. Classical binary tape arithmetic.
function canonical(P){
 const ck=(b,m)=>{if(!b)throw Error(m)},tag=P.tags,order=P.d===1?[1,2,0]:[0,2,1],symbols=[...new Set([...P.symbols,...tag.flatMap((_,i)=>[3,4,5].map(j=>"R/"+i+"/"+j)),...tag.flatMap((_,i)=>[0,1,2].map(j=>"A/"+i+"/"+j)),...tag.flatMap((_,i)=>[0,1].map(j=>"C/"+i+"/"+j)),...Array.from({length:4},(_,i)=>"U/"+(i>>1)+"/"+(i&1))])];
 const idx=tag.map(s=>tag.indexOf(P.table.get(s).w));
 function delta(q,s){
  const [_,kind,a,b,c]=q.split("/"),[type,v,m]=s.split("/"),x=Number(v),mark=Number(m),go=(k,d=0,w=s)=>["c/"+k,w,d],bad=()=>["FAULT",s,0],n=(d)=>[q,s,d];
  if(kind==="start")return s==="H"?go("find",1):bad();
  if(kind==="find"){
   if(s==="E")return go("finish",-1);
   if(type==="R"&&mark>=2&&mark<=4){let j=mark-2,t=order[j]===2?idx[x]:x;if(t<0)return bad();return go("nz/"+j+"/"+t+"/0",1,"A/"+x+"/"+j)}
   if(type==="A"||type==="R"&&mark!==5||s==="_")return bad();
   return n(1)
  }
  if(kind==="nz"){
   if(type==="D"&&mark===0)return go("nz/"+a+"/"+b+"/"+(Number(c)|(x>>order[Number(a)]&1)),1);
   if(type!=="R"&&s!=="E")return bad();
   return Number(c)?(s==="E"?go("choose/"+b,1):go("seekE/"+b,1)):go("zero",-1);
  }
  if(kind==="zero")return type==="A"?go("home",-1,"R/"+x+"/"+(mark+3)):s==="H"||s==="_"?bad():n(-1);
  if(kind==="seekE")return s==="E"?go("choose/"+a,1):s==="_"?bad():n(1);
  if(kind==="choose"){
   if(s==="_")return go("back/0",-1,"C/"+a+"/1");
   if(type==="C"&&mark===1)return x===Number(a)?go("back/0",-1):go("append/"+a,1,"C/"+x+"/0");
   return n(1)
  }
  if(kind==="append")return s==="_"?go("back/0",-1,"C/"+a+"/1"):n(1);
  if(kind==="back")return type==="A"?go("data/"+mark+"/"+a,1):s==="H"||s==="_"?bad():n(-1);
  if(kind==="data"){
   if(type==="D"){if(mark===1)return n(1);return go("toE/"+(x>>order[Number(a)]&1)+"/"+b,1,"D/"+x+"/1")}
   if(type!=="R"&&s!=="E"||Number(b)!==0)return bad();
   return s==="E"?go("resetFind",1):go("resetE",1)
  }
  if(kind==="toE")return s==="E"?go("outFind/"+a+"/"+b,1):s==="_"?bad():n(1);
  if(kind==="outFind")return type==="C"&&mark===1?go("outBit/"+a+"/"+b,1):s==="_"?bad():n(1);
  if(kind==="outBit"){
   if(type==="U"&&mark===1)return n(1);
   if(s!=="_"&&(type!=="U"||mark!==0))return bad();
   let z=(s==="_"?0:x)+Number(a)+Number(b);
   return go("back/"+(z>>1),-1,"U/"+(z&1)+"/1")
  }
  if(kind==="resetE")return s==="E"?go("resetFind",1):s==="_"?bad():n(1);
  if(kind==="resetFind")return type==="C"&&mark===1?go("resetOut",1):s==="_"?bad():n(1);
  if(kind==="resetOut")return type==="U"&&mark===1?go("resetOut",1,"U/"+x+"/0"):s==="_"?go("resetBack",-1):bad();
  if(kind==="resetBack")return type==="A"?go("resetData",1,"R/"+x+"/"+(mark+3)):s==="H"?bad():n(-1);
  if(kind==="resetData")return type==="D"&&mark===1?go("resetData",1,"D/"+x+"/0"):type==="R"||s==="E"?go("home",-1):bad();
  if(kind==="home")return s==="H"?go("find",1):s==="_"?bad():n(-1);
  if(kind==="finish")return s==="H"?["DONE",s,0]:s==="_"?bad():n(-1);
  return bad()
 }
 const states=["c/start"],seen=new Set(states),rules=new Map();
 for(let i=0;i<states.length;i++)for(let s of symbols){let z=delta(states[i],s);ck(symbols.includes(z[1]),"canonical symbol");rules.set(states[i]+"|"+s,z);if(!["DONE","FAULT"].includes(z[0])&&!seen.has(z[0])){seen.add(z[0]);states.push(z[0])}}
 return {states,symbols,rules,entry:"c/start"}
}

function runFull(P,C,runs,h,lo,hi,cap,w,limit=100000000,compactStage=null){
 const ck=(b,m)=>{if(!b)throw Error(m)},total=runs.reduce((a,[n])=>a+n,0n),bound=1n<<BigInt(w),bit=(x,i)=>Number(x>>BigInt(i)&1n);
 ck(P.raw&&w>=1&&total<bound&&0n<=lo&&lo<=h&&h<=hi&&hi<total&&cap>=0n&&cap<bound&&runs.every(([n,s])=>n>0n&&P.tags.includes(s)),"ABI");
 let tape=["H",...Array.from({length:w},(_,i)=>"B/"+(bit(h,i)|bit(cap,i)<<1|bit(lo,i)<<2|bit(hi,i)<<3|bit(total,i)<<4)+"/0"),"I"];
 for(let [n,s] of runs)tape.push("R/"+P.tags.indexOf(s)+"/0",...Array.from({length:w},(_,i)=>"D/"+bit(n,i)+"/0"));
 tape.push("E");let S=tape.length,at=0,q=P.entry,t=0,core=0,post=0,pack=0;
 const R=runs.length,F=S+(R+2)*(w+1)+1;
 while(q!=="DONE"&&q!=="FAULT"&&t<limit){
  const canon=q.startsWith("c/"),packing=q.startsWith("p/"),s=tape[at]??"_",z=(packing?compactStage:canon?C:P).rules.get(q+"|"+s);ck(z,"row "+q+" "+s);tape[at]=z[1];q=z[0]==="DONE"&&!canon&&!packing?C.entry:z[0]==="DONE"&&canon&&compactStage?compactStage.entry:z[0];at+=z[2];t++;if(packing)pack++;else if(canon)post++;else core++;
  ck(at>=0&&at<F,"span "+at)
 }
 ck(q==="DONE"&&at===0,"terminal "+q);
 let clock=0n,head=0n;for(let i=0;i<w;i++){let z=Number(tape[1+i].split("/")[1]);clock|=BigInt(z>>2&1)<<BigInt(i);head|=BigInt(z>>6&1)<<BigInt(i)}
 let out=[];if(compactStage){let p=w+2;for(;tape[p]!=="E";p+=w+1){let [tag,s,mark]=tape[p].split("/");ck(tag==="R"&&mark==="0","compact record");let n=0n;for(let i=0;i<w;i++){let [v,b,m]=tape[p+1+i].split("/");ck(v==="D"&&m==="0"&&(b==="0"||b==="1"),"compact bits");n|=BigInt(b)<<BigInt(i)}ck(n>0n&&out.at(-1)?.[1]!==P.tags[Number(s)],"canonical");out.push([n,P.tags[Number(s)]])}ck(tape.slice(p+1).every(x=>x==="_"),"retired scratch")}else for(let p=S;p<tape.length;){if(tape[p]==="_")break;let [k,s,m]=tape[p].split("/");ck(k==="C"&&Number(m)===Number(p+w+1>=tape.length||tape[p+w+1]==="_"),"output header");let n=0n;for(let i=0;i<w;i++){let [v,b,mark]=tape[p+1+i].split("/");ck(v==="U"&&mark==="0","output bits");n|=BigInt(b)<<BigInt(i)}ck(n>0n&&out.at(-1)?.[1]!==P.tags[Number(s)],"noncanonical output");out.push([n,P.tags[Number(s)]]);p+=w+1}
 ck(out.length<=R+2&&out.reduce((a,[n])=>a+n,0n)===total,"output total");
 const coreBound=(R+1)*((4*w+14)*S+64*w+128),postBound=(3*R+1)*((2*w+12)*F+8*w+16);
 const packBound=(2*(R+2)*(w+1)+12)*F+16;
 ck(core<=coreBound&&post<=postBound&&pack<=packBound,"clock envelope");
 return {clock,head,runs:out,steps:t,core,post,pack,coreBound,postBound,packBound,cells:tape.length,compactCells:(out.length+1)*(w+1)+2}
}

function campaign(B,A,Q,packing=false){
 const ck=(b,m)=>{if(!b)throw Error(m)},eq=(a,b)=>JSON.stringify(a,(_,v)=>typeof v==="bigint"?String(v):v)===JSON.stringify(b,(_,v)=>typeof v==="bigint"?String(v):v),M=Q.retirement(),alphabet=["_","G","e","Q/right","Q/inc"],rows=d=>alphabet.map(s=>[s,...M.delta(d===1?"clear":"home",s),false]);
 let cases=0,steps=0,core=0,post=0,pack=0,seed=125369,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n},tables=[],wide=[],merged=0;
 for(let d of [1,-1]){let P=B.compile(rows(d),d===1?"clear":"home",d,true),C=canonical(P),D=packing?compact(C):null;tables.push({d,coreStates:P.states.length,postStates:C.states.length,packStates:D?.states.length??0,alphabet:(D??C).symbols.length,coreRows:P.rules.size,postRows:C.rules.size,packRows:D?.rules.size??0});
  for(let j=0;j<240;j++){let r=[];for(let i=0,n=1+rnd(8);i<n;i++){let s=alphabet[rnd(alphabet.length)],k=BigInt(1+rnd(8));if(r.at(-1)?.[1]===s)r.at(-1)[0]+=k;else r.push([k,s])}let total=r.reduce((a,[n])=>a+Number(n),0),h=rnd(total),lo=rnd(h+1),hi=h+rnd(total-h),cap=rnd(total+1),w=1+Math.ceil(Math.log2(total+1)),z=runFull(P,C,r,BigInt(h),BigInt(lo),BigInt(hi),BigInt(cap),w,100000000,D),U=A.owner(r,rows(d),d===1?"clear":"home",d),rec=U.issue(BigInt(h),BigInt(cap),BigInt(lo),BigInt(hi)),want=U.reopen(rec,rec.k);
   let literal=r.flatMap(([n,s])=>Array(Number(n)).fill(s)),at=h,k=0;while(k<cap&&at+d>=lo&&at+d<=hi){let [q,s,v]=M.delta(d===1?"clear":"home",literal[at]);if(q!==(d===1?"clear":"home")||v!==d)break;literal[at]=s;at+=d;k++}let out=[];for(let s of literal){if(out.at(-1)?.[1]===s)out.at(-1)[0]++;else out.push([1n,s])}
   ck(z.clock===rec.k&&z.head===want.h&&eq(z.runs,want.runs)&&z.clock===BigInt(k)&&z.head===BigInt(at)&&eq(z.runs,out),"full differential");if(z.runs.length<r.length)merged++;cases++;steps+=z.steps;core+=z.core;post+=z.post;pack+=z.pack
  }
  if(d===1)for(let bits of [32,64,128,256]){let N=1n<<BigInt(bits),z=runFull(P,C,[[1n,"Q/inc"],[N,"G"],[N,"e"],[1n,"Q/right"]],1n,0n,2n*N+1n,2n*N+1n,bits+3,100000000,D);ck(z.head===2n*N+1n&&z.clock===2n*N&&eq(z.runs,[[1n,"Q/inc"],[2n*N,"_"],[1n,"Q/right"]]),"wide");wide.push({bits,steps:z.steps,core:z.core,post:z.post,pack:z.pack,cells:z.cells,compactCells:z.compactCells,clockBits:z.clock.toString(2).length});steps+=z.steps;core+=z.core;post+=z.post;pack+=z.pack}
 }return {cases,merged,steps,core,post,pack,tables,wide}
}
function compact(C){
 // Same leftward source/destination transport as §122 recurrent commit.
 // Final output is the original R/D record grammar, bank retained.
 const ck=(b,m)=>{if(!b)throw Error(m)},symbols=[...C.symbols,"Y","X"],go=(q,s,d=0)=>[q,s,d];
 function delta(q,s){let [_,kind,a]=q.split("/"),[tag,x,m]=s.split("/"),n=d=>go(q,s,d),bad=()=>go("FAULT",s);
  if(kind==="start")return s==="H"?go("p/seekI",s,1):bad();
  if(kind==="seekI")return s==="I"?go("p/dest",s,1):s==="_"?bad():n(1);
  if(kind==="dest")return tag==="R"&&m==="5"?go("p/seekE","Y",1):bad();
  if(kind==="seekE")return s==="E"?go("p/read",s,1):s==="_"?bad():n(1);
  if(kind==="read"){
   if(s==="_")return go("p/end","X",-1);
   if(tag==="C")return go("p/left/"+C.symbols.indexOf("R/"+x+"/0"),"X",-1);
   if(tag==="U"&&m==="0")return go("p/left/"+C.symbols.indexOf("D/"+x+"/0"),"X",-1);
   return bad()
  }
  if(kind==="left")return s==="Y"?go("p/append",C.symbols[Number(a)],1):s==="H"?bad():n(-1);
  if(kind==="append")return s==="X"?bad():go("p/right","Y",1);
  if(kind==="right")return s==="X"?go("p/read","_",1):n(1);
  if(kind==="end")return s==="Y"?go("p/clear","E",1):s==="H"?bad():n(-1);
  if(kind==="clear")return s==="X"?go("p/home","_",-1):go(q,"_",1);
  if(kind==="home")return s==="H"?go("DONE",s):n(-1);
  return bad()
 }
 const states=["p/start"],seen=new Set(states),rules=new Map();
 for(let i=0;i<states.length;i++)for(let s of symbols){let z=delta(states[i],s);ck(symbols.includes(z[1]),"compact symbol");rules.set(states[i]+"|"+s,z);if(!["DONE","FAULT"].includes(z[0])&&!seen.has(z[0])){seen.add(z[0]);states.push(z[0])}}
 return {states,symbols,rules,entry:"p/start"}
}
module.exports={canonical,compact,runFull,campaign};
if(require.main===module)console.log(JSON.stringify(campaign(...["check_pnp_binary_sweep_machine_20261208.js","check_pnp_ranked_sweep_receipts_20261208.js","check_pnp_physical_archive_publish_bridge.js"].map(n=>require('./'+n)),true),null,2));
