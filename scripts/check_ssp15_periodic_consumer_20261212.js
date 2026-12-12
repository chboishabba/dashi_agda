// Fixed SSP15 numeric realization adapter to the original PNP §§84–85.
// Conway/Guy PRIMEGAME and FRACDASH physics1 R3 source fixtures.
// No new fraction interpreter, no signed-IR-to-group action inferred.
function campaign(K,A){
 const ck=(x,m)=>{if(!x)throw Error(m||"check")};
 const P15=[2,3,5,7,11,13,17,19,23,29,31,41,47,59,71];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const min=(a,b)=>a<b?a:b;
 const make=(rs)=>({rules:rs.map(([a,b])=>{
  function factor(n){let out=[];for(let i=0;i<15;i++)while(n%P15[i]===0){out.push(i);n/=P15[i]}ck(n===1,"outside SSP15");return out}
  ck(Number.isSafeInteger(a)&&Number.isSafeInteger(b)&&a>0&&b>0);
  const num=factor(a),den=factor(b);
  ck(new Set(num).size===num.length&&new Set(den).size===den.length&&den.every(i=>!num.includes(i)),"unit reduced fraction only");
  return {num,den};
 })});
 const seed=(n)=>{let s=[];for(let p of P15){let e=0n;while(n%BigInt(p)===0n){n/=BigInt(p);e++}s.push(K.encode(e))}ck(n===1n);return s};
 const literal=(s)=>s.reduce((a,w,i)=>a*BigInt(P15[i])**K.value(w),1n);
 // The original micro scanner establishes every observed ordinal. A repeated
 // selected ordinal is merely a proposal. §85 certifies all earlier guards.
 function observe(P,s,T,B,policy="eager"){
  let clock=0n,seen=new Map(),word=[],trace=[],halt=false,cycles=0,skipped=0n,checks=0,proposals=0;
  while(T===null||clock<T){
   const z=K.micro(P,s,B);B.pay("candidate");
   if(!z.state){halt=true;break}
   if(seen.has(z.rule)){
    const prior=seen.get(z.rule),w=word.slice(prior.last);B.pay("candidateWord",1+w.length);
    if(policy!=="eager"&&(!prior.word||!eq(prior.word,w))){
     // Require two matching observed recurrence words before acquiring the
     // costly exact envelope. This is a scheduling preference, not admission.
     B.pay("patternCompare",1+w.length+(prior.word?.length??0));
     seen.set(z.rule,{last:word.length,word:w});
     word.push(z.rule);B.pay("segment",1);trace.push({start:s,end:z.state,path:[z.rule],repeats:1n});s=z.state;clock++;continue;
    }
    proposals++;
    const E=A.envelope(P,s,w,B);
    let n=T===null?E.count:(T-clock)/BigInt(w.length);
    if(T!==null&&E.count!==null)n=min(n,E.count);
    if(n===null){let v=A.verifyCycle(P,s,w,null,B);ck(v.ok);checks+=v.checks;return {clock,state:s,trace,halt:false,infinite:true,cycles,skipped,checks,proposals}}
    if(n>0n&&n*BigInt(w.length)>1n){
     let v=A.verifyCycle(P,s,w,n,B);ck(v.ok);checks+=v.checks;
     const end=A.end(P,s,E,n,B),span=n*BigInt(w.length);
     B.pay("segment",1+w.length);trace.push({start:s,end,path:w,repeats:n});
     s=end;clock+=span;skipped+=span;cycles++;seen.clear();word=[];continue;
    }
    // Bound the next discovery window; no assertion that all programs cycle.
    seen.clear();word=[];
   }
   seen.set(z.rule,{last:word.length,word:null});word.push(z.rule);
   B.pay("segment",1);trace.push({start:s,end:z.state,path:[z.rule],repeats:1n});s=z.state;clock++;
  }
  return {clock,state:s,trace,halt,infinite:false,cycles,skipped,checks,proposals};
 }
 const G=[[17,91],[78,85],[19,51],[23,38],[29,33],[77,29],[95,23],[77,19],[1,17],[11,13],[13,11],[15,14],[15,2],[55,1]];
 const F=make(G),B=new K.Meter(200000000),r=observe(F,seed(2n),20000n,B);
 let x=2n,t=0,emit=[],literalB=new K.Meter(200000000),s=seed(x),points=0;
 for(const seg of r.trace){
  ck(eq(seg.start,s));
  for(let n=0n;n<seg.repeats;n++)for(const i of seg.path){
   const j=G.findIndex(([a,b])=>x%BigInt(b)===0n);ck(i===j,"literal ordinal");
   x=x/BigInt(G[j][1])*BigInt(G[j][0]);const e=K.micro(F,s,literalB);ck(e.rule===j&&literal(e.state)===x);s=e.state;t++;points++;
   if(x>2n&&(x&(x-1n))===0n)emit.push([t,x.toString(2).length-1]);
  }
  ck(eq(seg.end,s));
 }
 ck(t===20000&&eq(s,r.state)&&eq(emit,[[19,2],[69,3],[280,5],[707,7],[2363,11],[3876,13],[8068,17],[11319,19],[19201,23]]));
 const filteredB=new K.Meter(200000000),filtered=observe(F,seed(2n),20000n,filteredB,"confirmed");
 let fs=seed(2n),ft=0,fx=2n;
 for(const seg of filtered.trace){
  ck(eq(seg.start,fs));
  for(let n=0n;n<seg.repeats;n++)for(const i of seg.path){
   const j=G.findIndex(([a,b])=>fx%BigInt(b)===0n);ck(i===j,"filtered literal ordinal");
   fx=fx/BigInt(G[j][1])*BigInt(G[j][0]);const e=K.micro(F,fs,new K.Meter(100000));ck(e.rule===j&&literal(e.state)===fx);fs=e.state;ft++;
  }
  ck(eq(seg.end,fs));
 }
 ck(ft===20000&&eq(fs,r.state)&&eq(filtered.state,r.state));
 // Source-certified static support projection. Every omitted coordinate
 // is inert under ALL original rule guards and writes, not just the
 // observed cycle. Preserve it as a retained independent residual.
 function project(P,s,B){
  const support=new Set();
  for(const R of P.rules)for(const j of [...R.den,...R.num]){B.pay("supportDiscovery");support.add(j)}
  B.pay("supportIndex",s.length);const active=[...support].sort((a,b)=>a-b),slot=new Map(active.map((j,i)=>[j,i]));
  const rules=P.rules.map(R=>{B.pay("supportRemap",1+R.den.length+R.num.length);return {...R,den:R.den.map(j=>slot.get(j)),num:R.num.map(j=>slot.get(j))}});
  B.pay("supportCopy",s.length);const residual=s.slice();
  return {P:{...P,rules},s:active.map(j=>s[j]),active,reopen:(x,M)=>{M.pay("supportReopen",s.length+active.length);const t=residual.slice();active.forEach((j,i)=>t[j]=x[i]);return t}};
 }
 const PB=new K.Meter(200000000),proj=project(F,seed(2n),PB),pr=observe(proj.P,proj.s,20000n,PB);
 ck(eq(proj.reopen(pr.state,PB),r.state));
 const PL=new K.Meter(200000000),lp=project(F,seed(2n),PL);let ls=lp.s;
 for(let i=0;i<20000;i++){let e=K.micro(lp.P,ls,PL);ck(e.state);ls=e.state}
 ck(eq(lp.reopen(ls,PL),r.state));
 // Replay every original ordinal using the source table, preserving the
 // omitted 37-free SSP coordinates even when they have nonzero exponents.
 const extra=seed(2n);for(let j=0;j<15;j++)if(!proj.active.includes(j))extra[j]=K.encode(BigInt(j+1));
 const RB=new K.Meter(200000000),rp=project(F,extra,RB);let z=observe(rp.P,rp.s,20000n,RB),full=extra;
 let replay=0;for(const seg of z.trace){
  ck(eq(rp.reopen(seg.start,new K.Meter(1000)),full));
  for(let n=0n;n<seg.repeats;n++)for(const i of seg.path){
   const e=K.micro(F,full,new K.Meter(100000));ck(e.rule===i);full=e.state;replay++;
  }
  ck(eq(rp.reopen(seg.end,new K.Meter(1000)),full));
 }
 ck(replay===20000&&eq(rp.reopen(z.state,RB),full));
 // FRACDASH gold R3: 23 negative,17 zero,19 positive. No extrapolation
 // to R4, which explicitly uses 37 (outside SSP15) in that old realization.
 const Q=make([[17,23],[19,17]]),tag=observe(Q,seed(23n),null,new K.Meter(100000));
 ck(tag.halt&&tag.clock===2n&&literal(tag.state)===19n);
 let outside=false;try{make([[37,29]])}catch(e){outside=true}ck(outside);
 // Existing §84 compiler's countdown fits fifteen lanes with chosen atlas
 // index assignment. Same source rule table, not a new standalone compiler.
 let big=[];
 for(const bits of [16,64,256,1024]){
  const n=3n**BigInt(bits),m=new K.Meter(200000000),C=K.compileFractions([["d",0,0]],m);
  ck(C.size<=15);const y=K.seed(C,0,n,0n);while(y.length<15)y.push([]);
  const z=observe(C,y,null,m);
  ck(z.halt&&z.clock===2n*(n+1n)&&K.value(z.state[0])===0n&&z.trace.length<=5);
  const seg=z.trace.find(v=>v.repeats>1n);ck(seg);
  const E=A.envelope(C,seg.start,seg.path,m),mid=seg.repeats/2n;
  const a=A.at(C,seg.start,seg.path,E,mid,0,m);
  ck(K.value(a[0])===n-1n-mid);
  big.push({powerOfThree:bits,clock:z.clock.toString(),segments:z.trace.length,checks:z.checks,work:m.work});
 }
 // Existing §85 earlier-conjunction control: never trust a stale blocker.
 const m=new K.Meter(100000);
 const C={rules:[{den:[0,1,2],num:[4]},{den:[2],num:[0,3]},{den:[3],num:[1,2]}]};
 const u=Array.from({length:15},()=>[]);u[2]=[1];
 const E=A.envelope(C,u,[1,2],m);ck(E.count===1n&&A.verifyCycle(C,u,[1,2],1n,m).ok&&!A.verifyCycle(C,u,[1,2],2n,m).ok);
 return {status:"PASS",primegame:{points,emissions:emit,segments:r.trace.length,cycles:r.cycles,skipped:r.skipped.toString(),checks:r.checks,proposals:r.proposals,discoveryWork:B.work,literalWork:literalB.work,parts:B.parts,confirmed:{points:ft,segments:filtered.trace.length,cycles:filtered.cycles,skipped:filtered.skipped.toString(),checks:filtered.checks,proposals:filtered.proposals,work:filteredB.work,parts:filteredB.parts},projected:{active:proj.active.map(j=>P15[j]),segments:pr.trace.length,cycles:pr.cycles,skipped:pr.skipped.toString(),work:PB.work,literalWork:PL.work,passiveReplay:replay,passiveWork:RB.work}},signedR3:"23 -> 17 -> 19",outsideRefused:outside,big};
}
module.exports=campaign;
if(require.main===module){
 const K=require("./check_pnp_native_clock_fractran_20261201.js")();
 const A=require("./check_pnp_section85_periodic_clock_20261201.js")(K);
 console.log(JSON.stringify(campaign(K,A),null,2));
}
