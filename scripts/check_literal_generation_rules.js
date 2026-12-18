// Independent generated pair-table mirror of epoch transport and lookup; not C++/Agda acceptance.
function campaign(){
 const check=(v,m)=>{if(!v)throw Error(m)};
 // Independent rule-pair arithmetic mirror. Each row is a pair of
 // distinct controls; repeated drains use exact original pair count.
 function machine(){
  let fresh=0;const rows=[],index=[];
  const q=()=>fresh++;
  function rule(s,t,ds){check(s!==t,"control cancellation");const i=rows.length;rows.push({s,t,ds});(index[s]??=[]).push(i)}
  const d=(l,v)=>[l,BigInt(v)];
  function pair(s,t,a=[],b=[]){const m=q();rule(s,m,a);rule(m,t,b)}
  const W=0,D=1,C=2,N=3,R=4,O=5,H=6,P=7,A=8,L=9,J=10,B=11;
  function drain(s,l,take,dst=[]){const t=q();pair(s,s,[d(l,-take),...dst]);pair(s,t);return t}
  function move(s,x,y,take=1,give=1){return drain(s,x,take,[d(y,give)])}
  function scale(s,x,radix){return move(move(s,x,W,1,radix),W,x)}
  function pop(s,x,digit,radix){s=move(s,x,W,radix,1);s=move(s,x,digit);return move(s,W,x)}
  function copy(s,x,y){return move(drain(s,x,1,[d(W,1),d(y,1)]),W,x)}
  function equal(s,x,y,yes,no){s=copy(copy(s,x,L),y,J);const loop=q(),test=q(),dirty=q();pair(s,loop);pair(loop,loop,[d(L,-1),d(J,-1)]);pair(loop,test);pair(test,dirty,[d(L,-1)]);pair(test,dirty,[d(J,-1)]);pair(test,yes);pair(drain(drain(dirty,L,1),J,1),no)}
  const call=q(),callDone=q(),ret=q(),retDone=q(),lookup=q(),ok=q(),bad=q();
  {
   let s=scale(call,R,3);const loop=q(),digit=q(),end=q();pair(s,loop);
   pair(loop,digit,[d(C,-1)],[d(C,1)]);pair(loop,end);
   s=scale(pop(digit,C,D,2),R,3);const add=q();pair(s,add,[d(R,1)]);pair(move(add,D,R),loop);
   pair(copy(end,N,C),callDone,[d(N,1)]);
  }
  function decode(s,rank,acc,done){const loop=q(),one=q(),zero=q();pair(s,loop);const a=pop(loop,rank,D,3);pair(a,one,[d(D,-2)]);pair(a,zero,[d(D,-1)]);pair(a,done);pair(scale(one,acc,2),loop,[d(acc,1)]);pair(scale(zero,acc,2),loop)}
  decode(drain(ret,C,1),R,C,retDone);
  {
   const holderOK=q(),refuse=q(),search=q(),nonempty=q(),decoded=q(),found=q(),miss=q();
   equal(lookup,H,C,holderOK,refuse);pair(copy(holderOK,R,P),search);
   pair(search,nonempty,[d(P,-2)],[d(P,2)]);pair(search,refuse);
   decode(nonempty,P,A,decoded);equal(decoded,A,O,found,miss);
   pair(drain(miss,A,1),search,[d(B,1)]);
   pair(drain(drain(found,A,1),P,1),ok);
   pair(drain(drain(drain(refuse,P,1),A,1),B,1),bad);
  }
  let segments=0,maxClock=0n,jointPairs=0,jointSegments=0;
  function run(s,entry,exits,multi=true,receipt=false){let pc=entry,clock=0n,count=0;const a=s.slice(),trace=[];
   const fits=r=>r.ds.every(([l,v])=>v>=0n||a[l]>=-v);
   while(!exits.includes(pc)){
    check(++count<100000,"segment limit");const i=(index[pc]||[]).find(i=>fits(rows[i]));check(i!==undefined,"dead end");
    const x=rows[i],y=rows[i+1];check(y.s===x.t,"pair");let n=1n;
    if(y.t===pc&&!y.ds.length&&index[pc][0]===i){
      const consume=x.ds.filter(([,v])=>v<0n);check(consume.length>0,"drain");
      if(multi||consume.length===1)n=consume.map(([l,v])=>a[l]/(-v)).reduce((x,y)=>x<y?x:y);
      if(multi&&consume.length>1){jointPairs+=Number(n);jointSegments++}

    }
    if(receipt)trace.push({i,n});
    for(const [l,v] of x.ds)a[l]+=v*n;for(const [l,v] of y.ds)a[l]+=v*n;
    check(a.every(x=>x>=0n),"negative lane");pc=y.t;clock+=2n*n;
   }
   segments+=count;if(clock>maxClock)maxClock=clock;return {a,pc,clock,count,trace};
  }
  // Compare the same original word receipt against the literal next
  // instruction at arbitrary original clocks, not accelerated steps.
  function point(seed,entry,out,k){
   const a=seed.slice();let pc=entry;
   for(const {i,n} of out.trace){
    const x=rows[i],y=rows[i+1];check(x.s===pc,"receipt control");
    const pairs=k/2n<n?k/2n:n;
    for(const [l,v] of x.ds)a[l]+=pairs*v;
    for(const [l,v] of y.ds)a[l]+=pairs*v;
    pc=y.t;k-=2n*pairs;
    if(pairs<n){
     if(pairs===0n)pc=x.s;
     if(k===1n){for(const [l,v] of x.ds)a[l]+=v;pc=x.t;}
     return {a,pc}
    }
   }
   check(k===0n,"clock range");return {a,pc}
  }
  const same=(a,b)=>a.pc===b.pc&&a.a.every((x,i)=>x===b.a[i]);
  function compareLookup(a,owner,holder){
   const input=a.slice();input[O]=owner;input[H]=holder;
   const legacy=run(input,lookup,[ok,bad],false,true),fast=run(input,lookup,[ok,bad],true,true);
   check(same(legacy,fast)&&legacy.clock===fast.clock,"joint drain endpoint/clock");
   check(fast.count<=legacy.count,"joint drain count");
   for(const k of [0n,1n,fast.clock/2n,fast.clock-1n,fast.clock])
    check(same(point(input,lookup,legacy,k),point(input,lookup,fast,k)),"joint drain clock reopen");
   return {legacy:legacy.count,fast:fast.count,clock:fast.clock};
  }
  const seed=()=>{const a=Array(12).fill(0n);a[N]=a[R]=1n;return a};
  function search(a,owner,holder){const input=a.slice();input[O]=owner;input[H]=holder;const out=run(input,lookup,[ok,bad]);for(let i=0;i<input.length;i++)if(i!==B)check(out.a[i]===input[i],"lookup mutated non-depth lane");return out.pc===ok?out.a[B]:null}
  return {seed,compareLookup,call:a=>run(a,call,[callDone]).a,ret:a=>run(a,ret,[retDone]).a,search,check:(a,c,n,r)=>{check(a[C]===c&&a[N]===n&&a[R]===r,"epoch mismatch");for(const i of [W,D,O,H,P,A,L,J,B])check(a[i]===0n,"private lane")},stats:()=>({segments,jointPairs,jointSegments,maxClockBits:maxClock.toString(2).length})}
 }
 const m=machine();let transitions=0,queries=0,successes=0,refusals=0,maxRankBits=0;
 const rankOf=gs=>{let rank=1n;for(let g of gs){rank*=3n;while(g){rank=rank*3n+1n+g%2n;g/=2n}}return rank};
 for(let trial=0;trial<64;trial++){
  let a=m.seed(),current=0n,next=1n,stack=[];
  let rand=BigInt(trial+1);const random=()=>{rand=(rand*1664525n+1013904223n)%4294967296n;return Number(rand)};
  for(let step=0;step<72;step++){
   if(!stack.length||(stack.length<14&&random()%5<3)){
    stack.push(current);current=next++;a=m.call(a);
   }else{current=stack.pop();a=m.ret(a)}
   const rank=rankOf(stack);m.check(a,current,next,rank);maxRankBits=Math.max(maxRankBits,rank.toString(2).length);transitions++;
   const candidates=new Set([0n,current,next,next+1n,BigInt(random()%Number(next)),...stack.slice(-3)]);
   for(const owner of candidates)for(const holder of [current,current+1n]){
    const i=stack.lastIndexOf(owner),expect=holder===current&&i>=0?BigInt(stack.length-1-i):null;
    check(m.search(a,owner,holder)===expect,"owner lookup mismatch");queries++;if(expect!==null)successes++;else refusals++;
   }
  }
  while(stack.length){current=stack.pop();a=m.ret(a);m.check(a,current,next,rankOf(stack));transitions++}
 }
 let legacySegments=0,fastSegments=0,pairedClockChecks=0,receiptCases=0;
 // Separate manageable cross-checks. No literal expansion of the
 // enormous continuation ranks, only the old one-consume policy.
 let a=m.seed(),current=0n,next=1n,stack=[];
 for(let depth=0;depth<6;depth++){
  stack.push(current);current=next++;a=m.call(a);
  for(const owner of [0n,current,next,stack[stack.length-1]])for(const holder of [current,current+1n]){
   const out=m.compareLookup(a,owner,holder);
   legacySegments+=out.legacy;fastSegments+=out.fast;pairedClockChecks+=5;receiptCases++;
  }
 }
 return {transitions,queries,successes,refusals,maxRankBits,...m.stats(),receiptCases,pairedClockChecks,legacySegments,fastSegments};
}
console.log(JSON.stringify(campaign()));
