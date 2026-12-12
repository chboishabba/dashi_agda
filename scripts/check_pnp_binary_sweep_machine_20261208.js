'use strict';
// Johl Brown / DASHI, ChatGPT assisted. Binary aligned-register literal tape lowering of §123; no unary expansion. Classical serial binary arithmetic. Original fixed row slices retained.
function compile(rows,q,d,raw=false){
 // Six aligned binary registers (LSB first) O,B,K,N,P,T, fixed width.
 // Record cells have input/remaining, prefix, transformed bits. One marked
 // record and two cursors transport each bit by literal one-cell motions.
 const ck=(b,m)=>{if(!b)throw Error(m)},table=new Map(rows.map(([s,u,w,v,take])=>[s,{admit:u===q&&v===d&&!take,w}]));
 ck(table.size===rows.length&&[-1,1].includes(d),"fixed rows");
 const tags=[...table.keys()],regs={O:0,B:1,K:2,N:3,P:4,T:5,J:6};
 const pc=[],lab=new Map();let count=0;const fresh=()=>"$"+count++,label=x=>{ck(!lab.has(x),"label");lab.set(x,pc.length)},put=(...op)=>pc.push(op);
 function seq(op,...args){let k=fresh();put(op,...args,k);label(k)}
 const clear=r=>seq("clear",regs[r]),copy=(a,b)=>seq("copy",regs[a],regs[b]),add=(a,b)=>seq("add",regs[a],regs[b]),sub=(a,b)=>seq("sub",regs[a],regs[b]),jmp=l=>put("jmp",l),lt=(a,b,y,n)=>put("lt",regs[a],regs[b],y,n);
 if(raw){
  copy("O","J");
  const clip=()=>{let yes=fresh(),end=fresh();lt("T","B",yes,end);label(yes);copy("T","B");label(end)};
  if(d===1){copy("N","T");sub("O","T");clip()}
  else{copy("O","T");sub("K","T");clip();sub("O","P");seq("one",regs.K);sub("K","P");copy("P","O")}
  clear("K");
 }
 label("start");put("record","finish",...tags.map((_,i)=>"r"+i));
 for(let i=0;i<tags.length;i++){
  label("r"+i);seq("load");clear("P");clear("T");
  let before=fresh(),active=fresh(),rewrite=fresh(),short=fresh(),long=fresh(),publish=fresh();
  lt("O","N",active,before);
  label(before);sub("N","O");jmp(publish);
  label(active);copy("O","P");sub("O","N");clear("O");
  if(table.get(tags[i]).admit){lt("N","B",short,long);label(short);copy("N","T");jmp(rewrite);label(long);copy("B","T");label(rewrite);sub("T","B");sub("T","N");add("T","K")}
  else clear("B");
  label(publish);seq("store");jmp("start");
 }
 label("finish");if(raw){if(d===1)add("K","J");else sub("K","J")}put("halt","DONE");
 const resolve=x=>{ck(lab.has(x),"unresolved "+x);return lab.get(x)};
 const program=pc.map(op=>op[0]==="record"?[op[0],...op.slice(1).map(resolve)]:op[0]==="lt"?[...op.slice(0,3),resolve(op[3]),resolve(op[4])]:op[0]==="halt"?op:[...op.slice(0,-1),resolve(op.at(-1))]);
 // Symbol alphabet: H, bank terminator I, E; bank B/<bits>/<mark>;
 // record R/<tag index>/<status>, data D/<3bits>/<mark>, blank.
 const symbols=["_","H","I","E",...Array.from({length:raw?256:128},(_,i)=>"B/"+(i>>1)+"/"+(i&1)),...tags.flatMap((_,i)=>[0,1,2].map(m=>"R/"+i+"/"+m)),...Array.from({length:16},(_,i)=>"D/"+(i>>1)+"/"+(i&1))];
 const bit=(x,i)=>x>>i&1,set=(x,i,b)=>(x&~(1<<i))|(b<<i),go=(q,s,d=0)=>[q,s,d],bad=s=>go("FAULT",s);
 function delta(state,s){
  let [kind,i,c,v]=state.split("/"),op=program[Number(i)],a=s.split("/"),type=a[0],bits=Number(a[1]),mark=Number(a[2]),next=op?.at(-1),home=j=>"home/"+j;
  const n=(p,d=0)=>go(p,s,d),B=(x,m)=>"B/"+x+"/"+m,D=(x,m)=>"D/"+x+"/"+m;
  if(kind==="home")return s==="H"?n("exec/"+i):s==="_"?bad(s):n(state,-1);
  if(!op)return bad(s);
  if(kind==="exec"){
   if(s!=="H")return bad(s);
   if(op[0]==="halt")return n(op[1]);
   if(op[0]==="jmp")return n("exec/"+op[1]);
   if(op[0]==="record")return n("record/"+i,1);
   if(op[0]==="load"||op[0]==="store")return n("first/"+i,1);
   return n("arith/"+i+"/0",1);
  }
  if(kind==="arith"){
   const [k,x,y]=op;let carry=Number(c);
   if(s==="I"){
    if(k==="lt")return n(home(carry?op[3]:op[4]),-1);
    if((k==="add"||k==="sub")&&carry)return bad(s);
    return n(home(next),-1);
   }
   if(type!=="B"||mark)return bad(s);
   let u=bit(bits,x),w=y===undefined?0:bit(bits,y),b=bits,t=carry;
   if(k==="clear")b=set(bits,x,0);
   else if(k==="one"){b=set(bits,x,carry===0?1:0);t=1}
   else if(k==="copy")b=set(bits,y,u);
   else if(k==="add"){let z=u+w+carry;b=set(bits,y,z&1);t=z>>1}
   else if(k==="sub"){let z=w-u-carry;b=set(bits,y,z&1);t=Number(z<0)}
   else if(k==="lt")t=Number(u-w-carry<0);
   else return bad(s);
   return go("arith/"+i+"/"+t,B(b,0),1)
  }
  if(kind==="record"&&raw&&d===-1)return s==="E"?n("recordBack/"+i,-1):s==="_"?bad(s):n(state,1);
  if(kind==="recordBack"){
   if(s==="I")return n(home(op[1]),-1);
   if(type==="R"&&mark===0)return go(home(op[2+bits]),"R/"+bits+"/1",-1);
   if(type==="R"&&mark===1||s==="_")return bad(s);
   return n(state,-1)
  }
  if(kind==="record"){
   if(s==="E")return n(home(op[1]),-1);
   if(type==="R"&&mark===0)return go(home(op[2+bits]),"R/"+bits+"/1",-1);
   if(type==="R"&&mark===1||s==="_")return bad(s);
   return n(state,1)
  }
  const loading=op[0]==="load";
  if(kind==="first")return type==="B"&&mark===0?go("toRecord/"+i+"/0/"+(loading?0:(bit(bits,regs.N)|(bit(bits,regs.P)<<1)|(bit(bits,regs.T)<<2))),B(bits,1),1):s==="I"?bad(s):bad(s);
  if(kind==="toRecord")return type==="R"&&mark===1?n("data/"+i+"/"+c+"/"+v,1):s==="E"||s==="_"?bad(s):n(state,1);
  if(kind==="data"){
   if(type!=="D")return bad(s);
   if(mark===1)return n(state,1); // previously transported input positions
   return go("returnBank/"+i+"/"+(loading?bit(bits,0):0),D(loading?bits:Number(v),1),-1);
  }
  if(kind==="returnBank"){
   if(type==="B"&&mark===1)return go("advance/"+i,B(loading?set(bits,regs.N,Number(c)):bits,0),1);
   return s==="H"||s==="_"?bad(s):n(state,-1)
  }
  if(kind==="advance"){
   if(type==="B"&&mark===0)return go("toRecord/"+i+"/0/"+(loading?0:(bit(bits,regs.N)|(bit(bits,regs.P)<<1)|(bit(bits,regs.T)<<2))),B(bits,1),1);
   if(s==="I")return n("finishRecord/"+i,1);return bad(s)
  }
  if(kind==="finishRecord")return type==="R"&&mark===1?go("unmark/"+i,loading?s:"R/"+bits+"/2",1):s==="E"||s==="_"?bad(s):n(state,1);
  if(kind==="unmark"){
   if(type==="D"&&mark===1)return go(state,D(bits,0),1);
   if(type==="R"||s==="E")return n(home(next),-1);
   return bad(s)
  }
  return bad(s)
 }
 // Enumerate complete reachable finite control on all finite tags. No
 // dependence on width, run count or numeric magnitudes.
 let states=["exec/0"],seen=new Set(states),rules=new Map();
 for(let j=0;j<states.length;j++)for(let s of symbols){let z=delta(states[j],s);ck(symbols.includes(z[1]),"symbol "+z);rules.set(states[j]+"|"+s,z);if(!["FAULT","DONE"].includes(z[0])&&!seen.has(z[0])){seen.add(z[0]);states.push(z[0])}}
 return {program,states,symbols,rules,tags,table,entry:"exec/0",raw,d}
}

function run(P,runs,offset,budget,width,cap=100000000){
 const ck=(b,m)=>{if(!b)throw Error(m)},bit=(x,i)=>Number(x>>BigInt(i)&1n),bound=1n<<BigInt(width),total=runs.reduce((a,[n])=>a+n,0n);
 ck(Number.isSafeInteger(width)&&width>=1&&total<bound&&offset>=0n&&offset<total&&budget>=0n&&budget<bound&&runs.every(([n,s])=>n>0n&&P.tags.includes(s)),"admitted ABI");
 let tape=["H",...Array.from({length:width},(_,i)=>"B/"+(bit(offset,i)|bit(budget,i)<<1)+"/0"),"I"];
 for(let [n,s] of runs)tape.push("R/"+P.tags.indexOf(s)+"/0",...Array.from({length:width},(_,i)=>"D/"+bit(n,i)+"/0"));
 tape.push("E");let h=0,q=P.entry,t=0;
 while(q!=="DONE"&&q!=="FAULT"&&t<cap){let z=P.rules.get(q+"|"+tape[h]);ck(z,"finite row");tape[h]=z[1];q=z[0];h+=z[2];t++;ck(h>=0&&h<tape.length,"frame")}
 ck(q==="DONE"&&h===0,"terminal "+q);
 let K=0n;for(let i=0;i<width;i++)K|=BigInt(Number(tape[i+1].split("/")[1])>>2&1)<<BigInt(i);
 let output=[],nonempty=0,p=width+2;
 const emit=(n,s)=>{if(!n)return;nonempty++;if(output.at(-1)?.[1]===s)output.at(-1)[0]+=n;else output.push([n,s])};
 for(let [len,s] of runs){ck(tape[p]==="R/"+P.tags.indexOf(s)+"/2","record done");let z=[0n,0n,0n];for(let i=0;i<width;i++){let [k,b,m]=tape[p+1+i].split("/");ck(k==="D"&&m==="0","record bits");for(let j=0;j<3;j++)z[j]|=BigInt(Number(b)>>j&1)<<BigInt(i)}ck(z.reduce((a,b)=>a+b,0n)===len,"length");emit(z[1],s);emit(z[2],P.table.get(s).w);emit(z[0],s);p+=width+1}
 const envelope=(runs.length+1)*((4*width+12)*tape.length+32*width+64);
 ck(t<=envelope,"source clock envelope");
 return {clock:K,runs:output,nonempty,steps:t,cells:tape.length,envelope}
}

function campaign(A,B){
 const eq=(a,b)=>JSON.stringify(a,(_,v)=>typeof v==="bigint"?String(v):v)===JSON.stringify(b,(_,v)=>typeof v==="bigint"?String(v):v),ck=(b,m)=>{if(!b)throw Error(m)};
 const Q=B.retirement(),alphabet=["_","G","e","Q/right","Q/inc"],rows=alphabet.map(s=>[s,...Q.delta("clear",s),false]),P=compile(rows,"clear",1),L=compile(alphabet.map(s=>[s,...Q.delta("home",s),false]),"home",-1);
 let seed=124369,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n},cases=0,steps=0,maxCells=0,wide=[];
 for(let d of [1,-1])for(let t=0;t<128;t++){
  let r=[];for(let j=0,n=1+rnd(8);j<n;j++){let s=alphabet[rnd(alphabet.length)],k=BigInt(1+rnd(8));if(r.at(-1)?.[1]===s)r.at(-1)[0]+=k;else r.push([k,s])}
  let total=r.reduce((a,[n])=>a+Number(n),0),h=rnd(total),lo=rnd(h+1),hi=h+rnd(total-h),cap=rnd(total+1),m=d===1?P:L,src=d===1?r:r.slice().reverse(),o=BigInt(d===1?h:total-1-h),b=BigInt(Math.min(cap,d===1?hi-h:h-lo)),W=1+Math.ceil(Math.log2(total+1));
  let z=run(m,src,o,b,W),U=A.owner(r,alphabet.map(s=>[s,...Q.delta(d===1?"clear":"home",s),false]),d===1?"clear":"home",d),c=U.issue(BigInt(h),BigInt(cap),BigInt(lo),BigInt(hi)),want=U.reopen(c,c.k);
  const literal=r.flatMap(([n,s])=>Array(Number(n)).fill(s));let at=h,k=0;while(k<cap&&at+d>=lo&&at+d<=hi){let [u,w,v]=Q.delta(d===1?"clear":"home",literal[at]);if(u!==(d===1?"clear":"home")||v!==d)break;literal[at]=w;at+=d;k++}const enc=[];for(let x of literal){if(enc.at(-1)?.[1]===x)enc.at(-1)[0]++;else enc.push([1n,x])}ck(z.clock===BigInt(k)&&eq(d===1?z.runs:z.runs.slice().reverse(),enc),"independent literal replay");
  ck(z.clock===c.k&&eq(d===1?z.runs:z.runs.slice().reverse(),want.runs)&&z.nonempty<=r.length+2,"segment differential");cases++;steps+=z.steps;maxCells=Math.max(maxCells,z.cells)
 }
 for(let bits of [32,64,128,256,1024]){
  let N=1n<<BigInt(bits),r=[[1n,"Q/inc"],[N,"G"],[N,"e"],[1n,"Q/right"]],z=run(P,r,1n,2n*N,bits+3,100000000);
  ck(z.clock===2n*N&&eq(z.runs,[[1n,"Q/inc"],[2n*N,"_"],[1n,"Q/right"]]),"wide");
  wide.push({bits,steps:z.steps,cells:z.cells,envelope:z.envelope,clockBits:z.clock.toString(2).length});steps+=z.steps
 }
 return {cases,steps,maxCells,wide,states:[P.states.length,L.states.length],alphabet:P.symbols.length,rules:[P.rules.size,L.rules.size]}
}
function runRaw(P,runs,h,lo,hi,cap,width,limit=100000000){
 const ck=(x,m)=>{if(!x)throw Error(m)},bit=(x,i)=>Number(x>>BigInt(i)&1n),bound=1n<<BigInt(width),total=runs.reduce((a,[n])=>a+n,0n);
 ck(P.raw&&width>=1&&total<bound&&0n<=lo&&lo<=h&&h<=hi&&hi<total&&cap>=0n&&cap<bound&&runs.every(([n,s])=>n>0n&&P.tags.includes(s)),"admitted original ABI");
 let tape=["H",...Array.from({length:width},(_,i)=>"B/"+(bit(h,i)|bit(cap,i)<<1|bit(lo,i)<<2|bit(hi,i)<<3|bit(total,i)<<4)+"/0"),"I"];
 for(let [n,s] of runs)tape.push("R/"+P.tags.indexOf(s)+"/0",...Array.from({length:width},(_,i)=>"D/"+bit(n,i)+"/0"));
 tape.push("E");let at=0,q=P.entry,t=0;
 while(q!=="DONE"&&q!=="FAULT"&&t<limit){let z=P.rules.get(q+"|"+tape[at]);ck(z,"row");tape[at]=z[1];q=z[0];at+=z[2];t++;ck(at>=0&&at<tape.length,"frame")}
 ck(q==="DONE"&&at===0,"terminal "+q);
 let k=0n,end=0n;for(let i=0;i<width;i++){let v=Number(tape[i+1].split("/")[1]);k|=BigInt(v>>2&1)<<BigInt(i);end|=BigInt(v>>6&1)<<BigInt(i)}
 const envelope=(runs.length+1)*((4*width+14)*tape.length+64*width+128);
 ck(t<=envelope,"raw source envelope");
 return {clock:k,head:end,tape,steps:t,envelope}
}
function rawCampaign(A,B){
 const eq=(a,b)=>JSON.stringify(a,(_,v)=>typeof v==="bigint"?String(v):v)===JSON.stringify(b,(_,v)=>typeof v==="bigint"?String(v):v),ck=(b,m)=>{if(!b)throw Error(m)},Q=B.retirement(),alphabet=["_","G","e","Q/right","Q/inc"],rows=d=>alphabet.map(s=>[s,...Q.delta(d===1?"clear":"home",s),false]);
 let cases=0,steps=0,seed=125369,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n},tables=[];
 for(let d of [1,-1]){let P=compile(rows(d),d===1?"clear":"home",d,true);tables.push({d,states:P.states.length,symbols:P.symbols.length,rows:P.rules.size});
  for(let j=0;j<200;j++){let r=[];for(let i=0,n=1+rnd(8);i<n;i++){let s=alphabet[rnd(alphabet.length)],k=BigInt(1+rnd(8));if(r.at(-1)?.[1]===s)r.at(-1)[0]+=k;else r.push([k,s])}let total=r.reduce((a,[n])=>a+Number(n),0),h=rnd(total),lo=rnd(h+1),hi=h+rnd(total-h),cap=rnd(total+1),w=1+Math.ceil(Math.log2(total+1)),z=runRaw(P,r,BigInt(h),BigInt(lo),BigInt(hi),BigInt(cap),w),U=A.owner(r,rows(d),d===1?"clear":"home",d),C=U.issue(BigInt(h),BigInt(cap),BigInt(lo),BigInt(hi)),want=U.reopen(C,C.k);
   let out=[],p=w+2;for(let [n,s] of r){let z1=[0n,0n,0n];for(let i=0;i<w;i++){let b=Number(z.tape[p+1+i].split("/")[1]);for(let x=0;x<3;x++)z1[x]|=BigInt(b>>x&1)<<BigInt(i)}for(let x of (d===1?[1,2,0]:[0,2,1]))if(z1[x]){let tag=x===2?P.table.get(s).w:s;if(out.at(-1)?.[1]===tag)out.at(-1)[0]+=z1[x];else out.push([z1[x],tag])}p+=w+1}
   ck(z.clock===C.k&&z.head===want.h&&eq(out,want.runs),"raw differential");cases++;steps+=z.steps
  }
 }return {cases,steps,tables}
}
module.exports={compile,run,campaign,runRaw,rawCampaign};
if(require.main===module)console.log(JSON.stringify(campaign(...["check_pnp_ranked_sweep_receipts_20261208.js","check_pnp_physical_archive_publish_bridge.js"].map(n=>require('./'+n))),null,2));
