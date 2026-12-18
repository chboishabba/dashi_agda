// Independent generated-pair BigInt mirror; native C++ and Agda acceptance separate.
function campaign(){
  // Independent finite-pair mirror of appendAncestorEdit; no native or
  // source-language authority claim. Counters are exact BigInts.
  const check=(b,m)=>{if(!b)throw Error(m)};
  let comparisons=0,successes=0,refusals=0,segments=0,maxBits=0,maxClock=0n;
  const pow=(a,n)=>a**BigInt(n);
  function compile(B,S,extents,regs,memory,offset){
    const R=0,W=1,A=2,I=3,D=4,V=5,X=6;
    let fresh=0;const q=()=>fresh++,rules=[],index=[];
    function rule(s,t,ds){check(s!==t,"control cancellation");const i=rules.length;rules.push({s,t,ds});(index[s]??=[]).push(i)}
    const delta=(lane,amount)=>[lane,BigInt(amount)];
    function pair(s,t,d=[],e=[]){const m=q();rule(s,m,d);rule(m,t,e)}
    function drain(s,l,take,dst=[]){const t=q();pair(s,s,[delta(l,-take),...dst]);pair(s,t);return t}
    const move=(s,from,to,take=1,give=1)=>drain(s,from,take,[delta(to,give)]);
    function push(s,stack,digit,radix){s=move(s,stack,W,1,radix);s=move(s,W,stack);return move(s,digit,stack)}
    function pop(s,stack,digit,radix){s=move(s,stack,W,radix,1);s=move(s,stack,digit);return move(s,W,stack)}
    const sitePop=(s,stack)=>S===1?s:pop(s,stack,I,S);
    const sitePush=(s,stack)=>S===1?s:push(s,stack,I,S);
    function assign(s){s=drain(s,A,1);s=drain(s,V,1,[delta(W,1),delta(A,1)]);return move(s,W,V)}
    function dispatch(s,k,t){if(k)pair(s,t,[delta(I,-k)],[delta(I,k)]);else pair(s,t)}
    const entry=q(),good=q(),bad=q(),loop=q(),restoreGood=q(),restoreBad=q(),invalid=q();
    const badValue=q();pair(entry,badValue,[delta(V,-256)],[delta(V,256)]);pair(drain(badValue,D,1),bad);
    pair(entry,loop,[delta(X,1)]);
    const nonempty=q(),skip=q(),target=q();
    pair(loop,nonempty,[delta(R,-2)],[delta(R,2)]);pair(loop,restoreBad);
    pair(nonempty,skip,[delta(D,-1)]);pair(nonempty,target);
    for(const selected of [false,true]){
      const s=sitePop(selected?target:skip,R);
      pair(s,invalid,[delta(I,-extents.length)]);
      for(let k=extents.length-1;k>=0;--k){
        let a=q();dispatch(s,k,a);const n=extents[k];
        if(selected&&offset>=(memory?n:regs)){pair(sitePush(a,R),restoreBad);continue}
        for(let j=0;j<regs+n;++j){a=pop(a,R,A,B);if(selected&&j===(memory?regs+n-1-offset:regs-1-offset))a=assign(a);a=push(a,X,A,B)}
        pair(sitePush(a,X),selected?restoreGood:loop);
      }
    }
    for(const ok of [false,true]){
      const restore=ok?restoreGood:restoreBad,non=q(),empty=q();
      pair(restore,non,[delta(X,-2)],[delta(X,2)]);pair(restore,empty);
      const s=sitePop(non,X);pair(s,invalid,[delta(I,-extents.length)]);
      for(let k=extents.length-1;k>=0;--k){
        let a=q();dispatch(s,k,a);
        for(let j=0;j<regs+extents[k];++j){a=pop(a,X,A,B);a=push(a,R,A,B)}
        pair(sitePush(a,R),restore);
      }
      pair(drain(drain(empty,X,1),D,1),ok?good:bad);
    }
    function execute(rank,depth,value){
      const lanes=[rank,0n,0n,0n,BigInt(depth),BigInt(value),0n];let pc=entry,clock=0n,steps=0;
      const fits=r=>r.ds.every(([l,d])=>d>=0n||lanes[l]>=-d);
      while(pc!==good&&pc!==bad){
        check(++steps<100000&&pc!==invalid,"unexpected endpoint");
        const idx=(index[pc]||[]).find(i=>fits(rules[i]));check(idx!==undefined,"dead end");
        const r=rules[idx],s=rules[idx+1];check(s.s===r.t,"pair");
        // Only first-priority drain loops can be accelerated. Their
        // second arm has no delta and the first consumes one source lane.
        let repeats=1n;
        if(s.t===pc&&s.ds.length===0&&(index[pc]||[])[0]===idx){
          const consume=r.ds.filter(([,d])=>d<0n);check(consume.length===1,"drain shape");
          repeats=lanes[consume[0][0]]/(-consume[0][1]);check(repeats>0n,"positive repeat");
        }
        for(const [l,d] of r.ds)lanes[l]+=d*repeats;
        for(const [l,d] of s.ds)lanes[l]+=d*repeats;
        check(lanes.every(x=>x>=0n),"negative lane");pc=s.t;clock+=2n*repeats;
      }
      check(lanes.slice(1,5).every(x=>x===0n)&&lanes[6]===0n&&lanes[5]===BigInt(value),"private lanes");
      segments+=steps; if(clock>maxClock)maxClock=clock;
      return {ok:pc===good,rank:lanes[0]};
    }
    return execute;
  }
  for(const B of [256,729])for(const [S,extents] of [[1,[2]],[2,[0,2]],[3,[0,2]],[9,[0,1,3]]]){
    const regs=3,b=BigInt(B),s=BigInt(S);
    function pack(frames){let n=1n;for(const f of frames){for(const v of f.words)n=n*b+BigInt(v);n=n*s+BigInt(f.site)}return n}
    for(const memory of [false,true])for(let offset=0;offset<4;offset++){
      const run=compile(B,S,extents,regs,memory,offset);
      for(const count of [0,1,3,6])for(const mode of [0,1]){
        const frames=Array.from({length:count},(_,j)=>{const site=(j+mode)%extents.length;return {site,words:Array.from({length:regs+extents[site]},(_,k)=>(j*113+k*71+mode*17)%256)}});
        const rank=pack(frames);maxBits=Math.max(maxBits,rank.toString(2).length);
        for(const depth of [0,1,2,5,8])for(const value of [0,42,255,256]){
          const f=frames[count-1-depth],ok=!!f&&value<256&&offset<(memory?extents[f.site]:regs);
          const target=frames.map(x=>({site:x.site,words:x.words.slice()}));
          if(ok)target[count-1-depth].words[(memory?0:extents[f.site])+offset]=value;
          const actual=run(rank,depth,value);
          check(actual.ok===ok&&actual.rank===pack(target),"rank/endpoint mismatch");
          comparisons++;if(ok)successes++;else refusals++;
        }
      }
    }
  }
  return {comparisons,successes,refusals,segments,maxBits,maxClockBits:maxClock.toString(2).length};
}
console.log(JSON.stringify(campaign()));
