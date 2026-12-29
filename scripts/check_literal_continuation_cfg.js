// Independent BigInt referee for finite typed continuation rule generation.
// Not native C++ execution or kernel proof. Each row here has a staged
// positive rule and a lower-priority fallback; wide steps retain ordinals.
function check(){
 const need=(b,m)=>{if(!b)throw Error(m)};
 const eq=(a,b)=>a.pc===b.pc&&a.v.length===b.v.length&&a.v.every((v,i)=>v===b.v[i]);
 const rules=[],drains=[];let controls=14;
 const R=0,M=3,wrap=4,effect=5,temp=6,copy=7,phi=8,stack=10,work=11,arg=12,site=13;
 const fresh=()=>controls++;
 function pair(q,t,d=[],e=[]){const m=fresh();rules.push({q,t:m,d},{q:m,t,d:e})}
 function drain(q,l,take=1,products=[]){drains.push(rules.length);const n=fresh();pair(q,q,[[l,-take],...products]);pair(q,n);return n}
 const move=(q,l,t,take=1,give=1)=>drain(q,l,take,[[t,give]]);
 const clear=(q,l)=>drain(q,l);
 function copyAdd(q,l,t){q=drain(q,l,1,[[copy,1],[t,1]]);return move(q,copy,l)}
 function edge(q,t,ps=[]){for(let i=0;i<ps.length;i++)q=copyAdd(q,ps[i][1],phi+i);for(let i=0;i<ps.length;i++){q=clear(q,ps[i][0]);q=move(q,phi+i,ps[i][0])}pair(q,t)}
 function start(pc){let q=fresh();pair(pc,q);return q}
 // Original fixture CFG, same ordered copy/restore and wrap rules.
 {let q=start(2),yes=fresh(),no=fresh();pair(q,no,[[0,-1]],[[0,1]]);pair(q,yes);edge(yes,8);edge(no,3)}
 {let q=clear(start(3),1),n=fresh();pair(q,n,[[1,255]]);edge(n,4)}
 {let q=copyAdd(start(4),0,temp);q=copyAdd(q,1,temp);q=clear(q,wrap);let n=fresh();pair(q,n,[[temp,-256],[wrap,1]]);pair(q,n);q=clear(n,0);q=move(q,temp,0);edge(q,5)}
 {let q=clear(start(6),effect);q=copyAdd(q,2,effect);edge(q,7)}
 {let q=clear(start(8),0),n=fresh();pair(q,n,[[0,42]]);edge(n,9)}
 edge(start(10),2);edge(start(11),1,[[1,2],[2,1]]);
 edge(start(12),2);edge(start(13),6);
 // Shared return network exactly as literal_continuation_cfg.hpp.
 const scale=(q,radix)=>move(move(q,stack,work,1,radix),work,stack);
 const push=(q,l,radix)=>move(scale(q,radix),l,stack);
 const pop=(q,l,radix)=>move(move(move(q,stack,work,radix),stack,l),work,stack);
 let restore=fresh(),dispatch=pop(restore,site,3);
 for(let j=3;j-->0;)dispatch=pop(dispatch,j,729);
 const invalid=fresh();pair(dispatch,invalid,[[site,-2]]);
 for(let k=2;k-->0;){let q=fresh();pair(dispatch,q,k?[[site,-k]]:[]);q=clear(q,2);q=move(q,arg,2);pair(q,k?13:11)}
 for(const [pc,k] of [[0,0],[5,1]]){let q=start(pc);q=drain(q,0,1,[[work,1],[arg,1]]);q=move(q,work,0);for(let j=0;j<3;j++)q=push(q,j,729);q=scale(q,3);let n=fresh();pair(q,n,k?[[stack,k]]:[]);q=move(n,arg,0);pair(q,k?12:10)}
 const traps=new Map();
 for(const [pc,reg] of [[7,2],[9,0]]){let q=fresh(),t=fresh();traps.set(t,pc);pair(pc,q,[[stack,-3]],[[stack,3]]);pair(pc,t);q=move(q,reg,arg);for(let j=0;j<3;j++)q=clear(q,j);pair(q,restore)}
 {let t=fresh();traps.set(t,1);pair(1,t,[[stack,-3]],[[stack,3]])}
 const index=Array.from({length:controls},()=>[]);rules.forEach((r,i)=>index[r.q].push(i));
 // The source model independently checks the same generated-block
 // structural conditions, including the global ordinal fibre.
 const incoming=Array(controls).fill(0);for(const r of rules)incoming[r.t]++;
 let pairChecks=0,drainChecks=0;
 for(let i=0;i<rules.length;i+=2){
  const a=rules[i],b=rules[i+1];need(a.t===b.q&&incoming[a.t]===1&&index[a.t].length===1&&index[a.t][0]===i+1,"private generated stage");pairChecks++;
 }
 for(const i of drains){
  const [a,b,c,d]=rules.slice(i,i+4);
  need(b.q===a.t&&b.t===a.q&&c.q===a.q&&d.q===c.t&&d.t!==a.q&&b.d.length+c.d.length+d.d.length===0,"drain controls");
  need(index[a.q].length===2&&index[a.q][0]===i&&index[a.q][1]===i+2,"drain priority");
  need(a.d.length>=1&&a.d.length<=3&&a.d[0][1]<0&&a.d.slice(1).every(x=>x[1]>0)&&new Set(a.d.map(x=>x[0])).size===a.d.length,"drain lanes");drainChecks++;
 }
 function apply(i,s){const r=rules[i];if(r.q!==s.pc)return null;let v=s.v.slice();for(const [l,d] of r.d){v[l]+=BigInt(d);if(v[l]<0n)return null}return {pc:r.t,v}}
 function scan(s,full=false){for(const i of full?rules.keys():index[s.pc]){const x=apply(i,s);if(x)return [i,x]}return [rules.length,null]}
 function shape(s,i){const a=rules[i],b=rules[i+1];return a&&b&&a.q===s.pc&&a.q!==a.t&&b.q===a.t&&b.t===a.q&&b.d.length===0&&index[a.q][0]===i&&index[b.q].length===1&&a.d.filter(x=>x[1]<0).length===1&&new Set(a.d.map(x=>x[0])).size===a.d.length}
 function shift(s,i,n){const v=s.v.slice();for(const [l,d] of rules[i].d){v[l]+=BigInt(d)*n;need(v[l]>=0n,"blocked translate")}return {pc:s.pc,v}}
 function exactPair(s,i){const [j,x]=scan(s,true);need(j===i&&x,"first priority");const [k,y]=scan(x,true);need(k===i+1&&y,"second priority");return y}
 function certify(s,i,n){need(n>0n,"positive count");const first=exactPair(s,i);if(n===1n)return first;need(shape(s,i),"cycle");const end=shift(s,i,n);need(eq(exactPair(shift(s,i,n-1n),i),end),"endpoint");return end}
 function macro(s,budget){let x=s,path=[],clock=0n;let [i,y]=scan(x);if(!y){need(s.pc===1,"halt");return {x,path,clock,halt:true}}
  do{let n=1n;if(shape(x,i)){let [l,d]=rules[i].d.find(x=>x[1]<0);n=x.v[l]/BigInt(-d);need(n>0n,"count")}
   if(clock+2n*n>budget)return null;
   path.push({s:x,i,n});x=certify(x,i,n);clock+=2n*n;
   if(x.pc<10||traps.has(x.pc))break;
   [i,y]=scan(x);need(y,"internal dead end");
  }while(true);return {x,path,clock,halt:false}
 }
 function point(m,k){need(k>=0n&&k<=m.clock,"point");for(const {s,i,n} of m.path){if(k<=2n*n){if(n===1n){if(k===0n)return s;if(k===1n)return apply(i,s);return exactPair(s,i)}
     let x=shift(s,i,k/2n);return k%2n?apply(i,x):x}k-=2n*n}return m.x}
 function decoded(s){let n=s.v[stack],fs=[];while(n>1n){const k=Number(n%3n);n/=3n;need(k<2,"site");let regs=[];for(let j=0;j<3;j++){let x=Number(n%729n);n/=729n;need(x<=255,"word");regs.unshift(x)}fs.unshift({k,regs})}need(n===1n,"sentinel");return fs}
 function reference(t){const {pc}=t;let regs=t.regs.slice(),frames=t.frames.slice(),effects=t.effects.slice(),wraps=t.wraps.slice(),q=pc,halt=false;
  switch(pc){
   case 0:case 5:frames.push({k:pc===0?0:1,regs:regs.slice()});regs=[regs[0],0,0];q=2;break;
   case 1:need(frames.length===0,"reference stack");halt=true;break;
   case 2:q=regs[0]===0?8:3;break;
   case 3:regs[1]=255;q=4;break;
   case 4:{let n=regs[0]+regs[1];regs[0]=n%256;wraps.push(n>=256);q=5;break}
   case 6:effects.push(regs[2]);q=7;break;
   case 8:regs[0]=42;q=9;break;
   case 7:case 9:{const result=regs[pc===7?2:0],f=frames.pop();regs=f.regs.slice();regs[2]=result;q=f.k?6:1;if(!f.k)[regs[1],regs[2]]=[regs[2],regs[1]];break}
  }return {pc:q,regs,frames,effects,wraps,halt}
 }
 let macros=0,calls=0,returns=0,segments=0,points=0,refused=0,wide=0,total=0n,max=0n;
 for(const depth of [0,1,3,8,16,32,64]){
  let t={pc:0,regs:[depth,17,9],frames:[],effects:[],wraps:[],halt:false};
  let s={pc:0,v:Array(14).fill(0n)};t.regs.forEach((v,i)=>s.v[i]=BigInt(v));s.v[M]=91n;s.v[stack]=1n;
  let effects=[],wraps=[];
  while(!t.halt){
   const m=macro(s,1n<<4096n);need(m,"macro budget");const next=reference(t);
   need(m.x.pc===next.pc&&m.halt===next.halt,"control");
   need(m.x.v.slice(R,R+3).every((v,i)=>v===BigInt(next.regs[i])),"registers");
   need(m.x.v[M]===91n&&JSON.stringify(decoded(m.x))===JSON.stringify(next.frames),"memory/frame");
   need(m.x.v.slice(temp).every((v,i)=>i===stack-temp||v===0n),"scratch");
   if(t.pc===4)wraps.push(m.x.v[wrap]!==0n);if(t.pc===6)effects.push(Number(m.x.v[effect]));
   need(JSON.stringify(wraps)===JSON.stringify(next.wraps)&&JSON.stringify(effects)===JSON.stringify(next.effects),"effects");
   if(m.clock){need(!macro(s,m.clock-1n),"budget refusal");refused++;need(eq(point(m,0n),s)&&eq(point(m,m.clock),m.x),"boundary points");points+=2;
    const k=m.clock/2n,a=point(m,k),b=point(m,k+1n);need(eq(scan(a,true)[1],b),"adjacent original step");points++}
   if(t.pc===0||t.pc===5)calls++;if(t.pc===7||t.pc===9)returns++;
   if(m.clock>2n**64n-1n)wide++;if(m.clock>max)max=m.clock;total+=m.clock;macros++;segments+=m.path.length;
   t=next;s=m.x;
  }
  need(t.regs[1]===42&&t.regs[2]===17&&t.effects.length===depth&&s.v[stack]===1n,"terminal");
 }
 // Distinct fault controls: ret underflow, halt nonempty. Both keep valuations.
 let faults=0;for(const [pc,n] of [[7,1n],[1,3n]]){let s={pc,v:Array(14).fill(0n)};s.v[0]=7n;s.v[stack]=n;const m=macro(s,100n);need(traps.get(m.x.pc)===pc&&m.x.v.every((v,i)=>v===s.v[i]),"atomic trap");faults++}
 return {seeds:7,rules:rules.length,controls,lanes:14,pairChecks,drainChecks,macros,calls,returns,segments,points,refused,wide,faults,maxClockBits:max.toString(2).length,totalClockBits:total.toString(2).length,scope:"independent BigInt rule-table referee; not exact C++ compiler output or literal integer execution"};
}
// Separate finite direct-scan oracle for arbitrary positive consumption
// and two distinct produced lanes, plus both radix policies.
function checkDrain(){
 const need=(b,m)=>{if(!b)throw Error(m)};
 function step(s,a,b,c){
  const [p,x,y,z]=s;
  if(p===0&&x>=a)return [0,[1,x-a,y+b,z+c]];
  if(p===1)return [1,[0,x,y,z]];
  if(p===0)return [2,[2,x,y,z]];
  if(p===2)return [3,[3,x,y,z]];
  return null;
 }
 let cases=0,prefixes=0,radixCases=0;
 for(let a=1;a<=8;a++)for(let b=0;b<5;b++)for(let c=0;c<4;c++)for(let x=0;x<40;x++)for(let y=0;y<2;y++)for(let z=0;z<2;z++){
  const n=Math.floor(x/a),r=x%a;let s=[0,x,y,z];
  for(let j=0;j<n;j++){
   need(s[0]===0&&s[1]===x-j*a&&s[2]===y+j*b&&s[3]===z+j*c,"even prefix");
   let [i,t]=step(s,a,b,c);need(i===0&&t[0]===1&&t[1]===x-(j+1)*a&&t[2]===y+(j+1)*b&&t[3]===z+(j+1)*c,"odd prefix");
   [i,s]=step(t,a,b,c);need(i===1,"return ordinal");prefixes+=2;
  }
  let [i,t]=step(s,a,b,c);need(i===2,"fallback ordinal");
  [i,s]=step(t,a,b,c);need(i===3&&s[0]===3&&s[1]===r&&s[2]===y+n*b&&s[3]===z+n*c&&!step(s,a,b,c),"maximal drain");cases++;prefixes+=2;
 }
 // Arbitrary-size arithmetic stage checks; do not expand huge clocks.
 for(const base of [1n,2n,3n,256n,729n])for(const seed of [1n,7n,(1n<<128n)+29n,(1n<<2048n)+19n])for(const digit of [0n,base-1n]){
  const rank=seed*base+digit,quot=rank/base,rem=rank%base;
  need(quot===seed&&rem===digit,"radix inverse");
  const pushClock=(2n*seed+2n)+(2n*seed*base+2n)+(2n*digit+2n);
  const popClock=(2n*quot+2n)+(2n*rem+2n)+(2n*quot+2n);
  need(pushClock===2n*(seed+seed*base+digit)+6n&&popClock===2n*(2n*quot+rem)+6n,"radix stage clocks");radixCases++;
 }
 return {cases,prefixes,radixCases,scope:"independent rule model and exact BigInt stage arithmetic"};
}
// Independent composed rule model: actual ordered guard convention,
// separated lane roles, simultaneous phi, site-dependent frame extent,
// and monotonically issued activation identities. Not C++ extraction.
function checkComposition(){
 const need=(b,m)=>{if(!b)throw Error(m)};
 const same=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
 let indexed=0,checked=0,phi=0,frames=0,epochs=0,refusals=0,integerEvents=0;
 function table(arms){
  const rows=[],ordinals=[];let fresh=2+arms.length;
  for(let i=0;i<arms.length;i++){
   const [k,restore]=arms[i],mid=fresh++,target=2+i;
   ordinals.push(rows.length);
   rows.push({q:0,t:mid,d:k?[[0,-k]]:[]},{q:mid,t:target,d:k&&restore?[[0,k]]:[]});
   // The actual indexed emitter interleaves selected action bodies.
   const stage=fresh++;rows.push({q:target,t:stage,d:[]},{q:stage,t:1,d:[]});
  }
  return {rows,ordinals,controls:fresh};
 }
 function apply(r,s){
  if(r.q!==s.pc)return null;
  const v=s.v.slice();for(const [i,d] of r.d){v[i]+=d;if(v[i]<0)return null}
  return {pc:r.t,v};
 }
 function scan(rows,s,indices=rows.keys()){
  for(const i of indices){const t=apply(rows[i],s);if(t)return [i,t]}
  return [rows.length,null];
 }
 for(let extent=0;extent<=256;extent++){
  const arms=[];
  if(extent<256)arms.push([extent,true]); // zero-extent unconditional fault
  for(let i=extent;i-->0;)arms.push([i,true]);
  const {rows,ordinals}=table(arms);
  for(let x=0;x<256;x++){
   const initial={pc:0,v:[x,17,91]},[ord,mid]=scan(rows,initial);
   const [idx,sparse]=scan(rows,initial,ordinals);
   const arm=ordinals.indexOf(ord),want=x>=extent?0:(extent<256?1:0)+extent-1-x;
   need(ord===idx&&same(mid.v,sparse.v)&&arm===want,"ambient indexed guard");
   const [back,end]=scan(rows,mid);
   need(back===ord+1&&end.pc===2+want&&same(end.v,initial.v),"restored index");
   indexed++;
  }
 }
 // Checked sum tests the private sum lane before the destination write.
 const {rows,ordinals}=table([[256,false],[0,false]]);
 for(let a=0;a<256;a++)for(let b=0;b<256;b++){
  const n=a+b,old=[n,a,b,77,91],initial={pc:0,v:old};
  const [ord,mid]=scan(rows,initial),[back,end]=scan(rows,mid);
  need(back===ord+1&&ord===ordinals[n>=256?0:1],"checked addition ordinal");
  need(same(end.v.slice(1),old.slice(1)),"guard touched public lanes");
  const out=n>=256?77:end.v[0];
  need(out===(a+b>255?77:a+b),"atomic checked output");checked++;
 }
 // Full snapshots matter when destinations overlap other sources.
 const vals=[0,1,255],orders=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
 for(const a of vals)for(const b of vals)for(const c of vals)
 for(const order of orders)for(let x=0;x<3;x++)for(let y=0;y<3;y++)for(let z=0;z<3;z++){
  const old=[a,b,c],src=[x,y,z],scratch=src.map(i=>old[i]),actual=old.slice(),reference=old.slice();
  order.forEach((dst,i)=>{actual[dst]=scratch[i];scratch[i]=0;reference[dst]=old[src[i]]});
  need(same(actual,reference)&&scratch.every(v=>v===0),"phi capture/install");phi++;
 }
 // Native packed frame order: owned prefix, registers, then site.
 // Decode site first; its original descriptor selects the frame width.
 for(const base of [256n,729n])for(const widths of [[0],[0,2],[2,0,3]]){
  const sites=BigInt(widths.length);
  let rank=1n,history=[];
  for(let i=0;i<64;i++){
   const site=i%widths.length,owned=Array.from({length:widths[site]},(_,j)=>(i*19+j*71)%256),regs=[i,255-i,i%3];
   const before=rank;for(const d of [...owned,...regs])rank=rank*base+BigInt(d);
   rank=rank*sites+BigInt(site);history.push({site,owned,regs,before});
  }
  while(history.length){
   const f=history.pop(),site=Number(rank%sites);rank/=sites;
   const words=[];for(let i=0;i<3+widths[site];i++){words.unshift(Number(rank%base));rank/=base}
   need(site===f.site&&rank===f.before&&same(words,[...f.owned,...f.regs]),"mixed frame rank");frames++;
  }
  need(rank===1n,"sentinel");
 }
 // Same source/epoch boundary; sibling generations never recycle.
 let current=0,next=1,suspended=[],retired=new Set();
 const invariant=()=>current>=0&&next>current&&suspended.every((g,i)=>g>=0&&g<current&&(!i||suspended[i-1]<g));
 for(let i=0;i<128;i++){
  suspended.push(current);current=next++;need(invariant(),"issued epoch");
  suspended.push(current);current=next++;need(invariant(),"nested epoch");
  retired.add(current);current=suspended.pop();need(invariant(),"returned epoch");
  retired.add(current);current=suspended.pop();need(invariant(),"root epoch");
  need(!suspended.some(g=>retired.has(g))&&!retired.has(current),"stale live identity");epochs+=4;
 }
 // An actual permission key binds address, holder and owner; identity
 // alone must never authorize a write. Model only, not source admission.
 const live=[{g:0,words:[9,10]},{g:7,words:[11,12]}],key={owner:7,holder:8,offset:1};
 function write(k,current,must,conflict,value){
  const i=live.findIndex(f=>f.g===k.owner);
  if(k.holder!==current||!must||conflict||i<0||k.offset>=live[i].words.length)return null;
  const copy=live.map(f=>({g:f.g,words:f.words.slice()}));copy[i].words[k.offset]=value;return copy;
 }
 need(write(key,8,true,false,42)[1].words[1]===42&&live[1].words[1]===12,"authorized located model");
 for(const r of [write(key,9,true,false,42),write(key,8,false,false,42),write(key,8,true,true,42),write({...key,owner:6},8,true,false,42),write({...key,offset:2},8,true,false,42)]){need(r===null,"permission refusal");refusals++}
 // Literal integer division against the same small ambient rule table.
 // All control primes are distinct from the lane prime.
 const small=table([[2,true],[1,true],[0,true]]),primes=[];
 for(let i=2;primes.length<small.controls+1;i++)if(primes.every(p=>i%p!==0))primes.push(i);
 const encode=s=>BigInt(primes[s.pc])*BigInt(primes[small.controls])**BigInt(s.v[0]);
 const fractions=small.rows.map(r=>{let a=BigInt(primes[r.t]),b=BigInt(primes[r.q]);for(const [,d] of r.d){const v=BigInt(primes[small.controls])**BigInt(Math.abs(d));if(d<0)b*=v;else a*=v}return [a,b]});
 for(let q=0;q<small.controls;q++)for(let x=0;x<5;x++){
  const s={pc:q,v:[x]},[i,t]=scan(small.rows,s),n=encode(s);
  const j=fractions.findIndex(([a,b])=>(n*a)%b===0n);
  need(j===(t?i:-1),"literal ordinal");
  if(t){const [a,b]=fractions[j];need(n*a/b===encode(t),"literal endpoint")}integerEvents++;
 }
 return {indexed,checked,phi,frames,epochs,refusals,integerEvents,scope:"independent composed model; no native or kernel qualification"};
}
function checkFirstBoundaryStages(){
 const need=(b,m)=>{if(!b)throw Error(m)};
 const same=(a,b)=>a.length===b.length&&a.every((v,i)=>v===b[i]);
 let checked=0,overflow=0,frames=0,transitions=0,refused=0;
 function builder(lanes){
  let next=2;const rules=[];
  const fresh=()=>next++;
  const pair=(q,t,d=[],e=[])=>{const mid=fresh();rules.push({q,t:mid,d},{q:mid,t,d:e});};
  const drain=(q,src,take=1,gains=[])=>{const t=fresh();pair(q,q,[[src,-take],...gains]);pair(q,t);return t;};
  const move=(q,src,dst,take=1,give=1)=>drain(q,src,take,[[dst,give]]);
  const copy=(q,src,dst,work)=>move(drain(q,src,1,[[work,1],[dst,1]]),work,src);
  const guard=(q,t,lane,k,restore=false)=>pair(q,t,k?[[lane,-k]]:[],k&&restore?[[lane,k]]:[]);
  function scan(s){
   for(let i=0;i<rules.length;i++){const r=rules[i];if(r.q!==s.pc)continue;
    const v=s.v.slice();let ok=true;
    for(const [l,d] of r.d){v[l]+=d;if(v[l]<0){ok=false;break;}}
    if(ok)return [i,{pc:r.t,v}];
   }return null;
  }
  function run(pc,v,ends,cap=100000){
   let s={pc,v:v.slice()},ord=[];
   while(ord.length<cap){const ev=scan(s);need(ev,"internal dead end");ord.push(ev[0]);s=ev[1];
    if(ends.includes(s.pc))return {s,ord};
   }return null;
  }
  return {fresh,pair,drain,move,copy,guard,run,rules,scan,lanes};
 }
 // Exactly the inspected checkedAdd + skeleton jump + parallel-phi
 // shape; symbolic lane numbers differ, not rule ordering or clock.
 for(const dst of [0,1,2])for(const a of [0,1,127,255])for(const b of [0,1,128,255]){
  const g=builder(7),arg=3,work=4,phi0=5,phi1=6,trap=g.fresh(),success=g.fresh();
  let q=g.fresh();g.pair(0,q);q=g.copy(q,0,arg,work);q=g.copy(q,1,arg,work);
  const bad=g.fresh(),ok=g.fresh();g.guard(q,bad,arg,256);g.guard(q,ok,arg,0);
  g.pair(g.drain(bad,arg),trap);g.pair(g.move(g.drain(ok,dst),arg,dst),success);
  q=g.fresh();g.pair(success,q);q=g.copy(q,1,phi0,work);q=g.copy(q,0,phi1,work);
  q=g.move(g.drain(q,0),phi0,0);q=g.move(g.drain(q,1),phi1,1);g.pair(q,1);
  const original=[a,b,17,0,0,0,0],n=a+b,post=original.slice();
  let want,clock;
  if(n>=256){want=original;clock=6*n-496;overflow++;}
  else {post[dst]=n;clock=6*n+2*original[dst]+8*(post[0]+post[1])+38;
   [post[0],post[1]]=[post[1],post[0]];want=post;}
  const out=g.run(0,original,[1,trap]);
  need(out&&out.s.pc===(n>=256?trap:1)&&same(out.s.v,want),"checked source/atomic/phi");
  need(out.ord.length===clock,"checked literal clock "+JSON.stringify({a,b,dst,got:out.ord.length,clock}));
  need(!g.run(0,original,[1,trap],clock-1),"early boundary");
  transitions+=clock;checked++;refused++;
 }
 // Actual three-drain rank push and pop, plus two distinct outer
 // admission/exit pairs. Digit is moved out on push and restored on pop.
 for(const base of [2,3,256,729])for(const seed of [1,3])for(const digit of [0,1]){
  const g=builder(3),stack=0,work=1,d=2;let q=g.fresh();g.pair(0,q);
  q=g.move(q,stack,work,1,base);q=g.move(q,work,stack);q=g.move(q,d,stack);
  const packed=g.fresh();g.pair(q,packed);
  q=g.move(packed,stack,work,base,1);q=g.move(q,stack,d);q=g.move(q,work,stack);g.pair(q,1);
  const initial=[seed,0,digit],pushClock=2*(seed+seed*base+digit)+10;
  const popClock=2*(2*seed+digit)+8;
  const push=g.run(0,initial,[packed,1]);
  need(push&&push.s.pc===packed&&same(push.s.v,[seed*base+digit,0,0])&&push.ord.length===pushClock,"push boundary/clock");
  const pop=g.run(packed,push.s.v,[1]);
  need(pop&&same(pop.s.v,initial)&&pop.ord.length===popClock,"pop boundary/clock");
  need(!g.run(0,initial,[packed,1],pushClock-1)&&!g.run(packed,push.s.v,[1],popClock-1),"rank first boundary");
  transitions+=pushClock+popClock;frames++;refused+=2;
 }
 return {checked,overflow,frames,transitions,refused,scope:"independent inspected emitted-stage model, not compiled C++ or Agda"};
}
function checkAmbientWiring(){
 const need=(b,m)=>{if(!b)throw Error(m)},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 let drainCases=0,guardCases=0,events=0,refusals=0,frameQueries=0;
 function scan(rows,s,ids=rows.map((_,i)=>i)){
  for(const i of ids){const row=rows[i];if(row.q!==s.q)continue;const v=s.v.slice();
   let ok=true;for(const [l,d] of row.d){if(d<0&&v[l]<-d){ok=false;break;}v[l]+=d}
   if(ok)return [i,{q:row.t,v}];
  }return null;
 }
 const fibre=(rows,q)=>rows.flatMap((r,i)=>r.q===q?[i]:[]);
 const row=(q,t,d=[])=>({q,t,d});
 for(const [src,a,b] of [[0,3,5],[5,0,2],[2,4,1]])for(const k of [1,2,5])for(const g of [0,1,3])for(const h of [0,2]){
  // Irrelevant rules before and after a concrete drain, followed by an
  // actual rule at the done port. The local done port is NOT a halt.
  const rows=[row(0,1),row(1,2),row(2,3),row(3,4),
   row(10,11,[[src,-k],...(g?[[a,g]]:[]),...(h?[[b,h]]:[])]),
   row(11,10),row(10,12),row(12,13),row(13,14),row(14,15)];
  const ids=[4,5,6,7],contract=[[10,[4,6]],[11,[5]],[12,[7]]];
  const admitted=rs=>contract.every(([q,f])=>eq(fibre(rs,q),f))&&ids.every(i=>eq(rs[i],rows[i]));
  need(admitted(rows),"original drain fibre");
  for(const x of [0,1,2,5,11,17])for(const y of [0,3]){
   const v=[9,8,7,6,5,4];v[src]=x;v[a]=y;v[b]=4;const initial=v.slice();
   let s={q:10,v},os=[];
   while(s.q!==13){
    const e=scan(rows,s),l=scan(rows,s,ids);
    need(e&&eq(e,l),"ambient mapped event");os.push(e[0]);s=e[1];events++;
   }
   const n=Math.floor(x/k),expect=initial.slice();expect[src]=x%k;expect[a]+=n*g;expect[b]+=n*h;
   need(eq(s.v,expect)&&eq(os,[...Array.from({length:n},()=>[4,5]).flat(),6,7]),"maximal embedded drain");
   need(scan(rows,s)[0]===8&&!scan(rows,s,ids),"done is a stage");
   for(let i=0;i<6;i++)if(![src,a,b].includes(i)){need(s.v[i]===initial[i],"unrelated lane");frameQueries++}
   drainCases++;
  }
  const extra=rows.concat(row(10,99));need(!admitted(extra),"foreign competitor");refusals++;
  const changed=rows.map((r,i)=>i===4?row(10,11,[[src,-k],[a,g+1]]):r);
  need(!admitted(changed),"wrong lane effect");refusals++;
 }
 for(const lane of [0,2,5])for(const upper of [0,1,3,7]){
  const rows=[row(0,1),row(1,2)],arms=[],ports=[];
  for(let k=upper;k>=0;k--){
   const i=rows.length,mid=20+3*k,target=21+3*k,body=22+3*k;
   arms.push(i);ports.push([k,i,mid,target]);
   rows.push(row(10,mid,k?[[lane,-k]]:[]),row(mid,target,k?[[lane,k]]:[]),row(target,body),row(body,99));
  }
  need(eq(fibre(rows,10),arms),"guard exact fibre");
  for(let x=0;x<=upper+2;x++){
   const v=[7,6,5,4,3,2];v[lane]=x;const s={q:10,v},p=ports.find(p=>p[0]<=x);
   const first=scan(rows,s),local=scan(rows,s,arms);
   need(eq(first,local)&&first[0]===p[1]&&first[1].q===p[2],"guard original ordinal");
   const second=scan(rows,first[1]);need(second[0]===p[1]+1&&second[1].q===p[3]&&eq(second[1].v,v),"guard restores all");
   events+=2;guardCases++;
  }
  const bad=rows.concat(row(10,98));need(!eq(fibre(bad,10),arms),"hidden guard arm");refusals++;
 }
 return {drainCases,guardCases,events,refusals,frameQueries,scope:"independent sparse ordered-table model, not native C++ or kernel"};
}
function checkNumericGraphFixture(){
 const need=(b,m)=>{if(!b)throw Error(m)},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const row=(q,t,c=[],p=[])=>({q,t,c,p});
 // Independently construct the exact existing one-add graph layout.
 const rows=[];let controls=6;
 function pair(q,t,c=[],p=[]){let mid=controls++;rows.push(row(q,mid,c,p),row(mid,t))}
 function drain(q,l,p){pair(q,q,[[l,1]],p);pair(q,q+1)}
 drain(0,0,[[6,1],[2,1]]);drain(1,6,[[0,1]]);drain(2,1,[[6,1],[2,1]]);drain(3,6,[[1,1]]);pair(4,5,[[2,256]],[[5,1]]);pair(4,5);
 const fixture=[row(0,6,[[0,1]],[[6,1],[2,1]]),row(6,0),row(0,7),row(7,1),
  row(1,8,[[6,1]],[[0,1]]),row(8,1),row(1,9),row(9,2),
  row(2,10,[[1,1]],[[6,1],[2,1]]),row(10,2),row(2,11),row(11,3),
  row(3,12,[[6,1]],[[1,1]]),row(12,3),row(3,13),row(13,4),
  row(4,14,[[2,256]],[[5,1]]),row(14,5),row(4,15),row(15,5)];
 need(eq(rows,fixture),"source inspected layout");
 const fibre=q=>rows.flatMap((r,i)=>r.q===q?[i]:[]);
 const apply=(r,s)=>{if(r.q!==s.q)return null;let v=s.v.slice();for(const [l,k] of r.c){if(v[l]<k)return null;v[l]-=k}for(const [l,k] of r.p)v[l]+=k;return {q:r.t,v}};
 const scan=(s,ids=rows.map((_,i)=>i))=>{for(const i of ids){const t=apply(rows[i],s);if(t)return [i,t]}return null};
 let stageCases=0,wholeCases=0,events=0,guardCases=0,identityCases=0;
 for(let x=0;x<32;x++)for(let y=0;y<4;y++){
  let s={q:1,v:[y,7,9,2,3,0,x]},orig=s.v.slice(),word=[];
  need(eq(fibre(1),[4,6])&&eq(fibre(8),[5])&&eq(fibre(9),[7]),"exact fibres");
  while(s.q!==2){let e=scan(s);need(eq(e,scan(s,[4,5,6,7])),"ordinal splice");word.push(e[0]);s=e[1];events++}
  orig[0]+=x;orig[6]=0;need(eq(s.v,orig)&&word.length===2*x+2&&scan(s),"actual restore stage");
  stageCases++;
 }
 for(const x of [0,1,7,127,248,249,255])for(const y of [0,1,7,128,255]){
  let s={q:0,v:[x,y,0,0,0,0,0]},word=[];
  while(s.q!==5){const e=scan(s);need(e&&eq(e,scan(s,fibre(s.q))),"full/indexed");word.push(e[0]);s=e[1];events++;need(word.length<10000,"bounded graph")}
  need(eq(s.v,[x,y,(x+y)%256,0,0,Number(x+y>=256),0]),"whole add source state");
  need(word.length===4*(x+y)+10&&word.at(-2)===(x+y>=256?16:18)&&!scan(s),"whole graph clock and guard");
  wholeCases++;guardCases++;
 }
 // Cross-pollination from PNP interval lifetimes: same physical slot
 // after retirement is not a proof of same original coordinate.
 for(let first=0;first<8;first++)for(let second=first+1;second<9;second++){
  const old={slot:0,owner:first,epoch:first},next={slot:0,owner:second,epoch:second};
  const matches=(key,live)=>key.slot===live.slot&&key.owner===live.owner&&key.epoch===live.epoch;
  need(matches(old,old)&&matches(next,next)&&!matches(old,next),"stale slot identity");identityCases++;
 }
 return {stageCases,wholeCases,guardCases,events,identityCases,scope:"source-inspected numeric graph fixture; not compiled C++ or kernel"};
}
function checkGraphCompletion(){
 const need=(b,m)=>{if(!b)throw Error(m)};
 const rows=[];let next=6;
 const pair=(q,t,c=[],p=[])=>{let i=next++;rows.push({q,t:i,c,p},{q:i,t,c:[],p:[]})};
 const drain=(q,l,p)=>{pair(q,q,[[l,1]],p);pair(q,q+1)};
 drain(0,0,[[6,1],[2,1]]);drain(1,6,[[0,1]]);drain(2,1,[[6,1],[2,1]]);drain(3,6,[[1,1]]);pair(4,5,[[2,256]],[[5,1]]);pair(4,5);
 const fibres=Array.from({length:16},(_,q)=>rows.flatMap((r,i)=>r.q===q?[i]:[]));
 const scan=(s,ids)=>{for(const i of ids){const r=rows[i];if(r.q!==s.q)continue;let v=s.v.slice();if(r.c.some(([l,k])=>v[l]<k))continue;for(const [l,k] of r.c)v[l]-=k;for(const [l,k] of r.p)v[l]+=k;return {i,s:{q:r.t,v}}}return null};
 let cases=0,events=0,revisitedAdmission=0,high=0,low=0,refusals=0;
 for(const a of [0,1,2,7,127,128,248,249,254,255])for(const b of [0,1,2,7,127,128,248,249,254,255])for(const [p,q] of [[0,0],[17,91]]){
  let s={q:0,v:[a,b,0,p,q,0,0]},word=[];
  const expected=[];for(const [i,n] of [[0,a],[4,a],[8,b],[12,b]]){for(let j=0;j<n;j++)expected.push(i,i+1);expected.push(i+2,i+3)}
  expected.push(...(a+b>=256?[16,17]:[18,19]));
  while(s.q!==5){
   const e=scan(s,fibres[s.q]);need(e&&e.i===expected[word.length],"original word");
   word.push(e.i);s=e.s;events++;
   if(s.q===0){revisitedAdmission++;need(s.v[6]>0,"not a completed source event")}
   if(word.length<expected.length)need(s.q!==5,"early completion");
  }
  need(word.length===expected.length&&word.length===4*(a+b)+10,"exact clock");
  need(s.v.every((v,i)=>v===[a,b,(a+b)%256,p,q,Number(a+b>=256),0][i]),"full source state");
  need(!scan(s,fibres[s.q]),"terminal");refusals++;cases++;if(a+b>=256)high++;else low++;
 }
 return {cases,events,revisitedAdmission,high,low,refusals,scope:"independent numeric graph model, not kernel/native"};
}
function checkIndexedSourceMacro(){
 const need=(b,m)=>{if(!b)throw Error(m)},same=(a,b)=>a.length===b.length&&a.every((v,i)=>v===b[i]);
 let cases=0,events=0,success=0,fault=0,alias=0,short=0,guardRestore=0;
 for(const extent of [0,1,2,4,256])for(const op of ["load","store"])for(const variant of [0,1]){
  // Original lanes: two registers, extent memory words, private work.
  // Load variant 1 aliases dst and index. Store variant 1 aliases
  // value and index. The restored index precedes either action.
  const lanes=2+extent+1,work=lanes-1,index=1,dst=variant?1:0,value=variant?1:0;
  const rows=[],fibres=new Map();let next=2;
  const fresh=()=>next++;
  function add(q,t,d=[]){const i=rows.length;rows.push({q,t,d});if(!fibres.has(q))fibres.set(q,[]);fibres.get(q).push(i)}
  function pair(q,t,d=[],e=[]){const mid=fresh();add(q,mid,d);add(mid,t,e);return mid}
  function drain(q,src,out=[]){const t=fresh();pair(q,q,[[src,-1],...out]);pair(q,t);return t}
  function copy(q,src,dest){q=drain(q,src,[[work,1],[dest,1]]);return drain(q,work,[[src,1]])}
  const dispatch=fresh(),trap=fresh(),aux=fresh();pair(0,dispatch);
  const arms=[];
  function guard(k,target,restore){const i=rows.length;const mid=pair(dispatch,target,k?[[index,-k]]:[],k&&restore?[[index,k]]:[]);arms.push({k,i,mid,target})}
  if(extent<256)guard(extent,trap,true);
  for(let k=extent;k-->0;){const action=fresh();guard(k,action,true);
   const src=op==="load"?2+k:value,dest=op==="load"?dst:2+k;
   pair(copy(drain(action,dest),src,dest),aux);
  }
  const entry=fresh();pair(aux,entry);pair(entry,1);
  const ids=[...new Set([0,1,Math.max(0,extent-1),Math.min(255,extent),255])];
  function scan(s,full=false){const ords=full?rows.keys():(fibres.get(s.q)||[]);
   for(const i of ords){const r=rows[i];if(r.q!==s.q)continue;const v=s.v.slice();let ok=true;
    for(const [l,d] of r.d){v[l]+=d;if(v[l]<0){ok=false;break;}}if(ok)return {i,s:{q:r.t,v}};
   }return null}
  for(const ix of ids){
   const v=Array(lanes).fill(0);v[0]=9;v[index]=ix;for(let j=0;j<extent;j++)v[2+j]=(j*19+23)%256;
   const initial=v.slice(),arm=arms.find(a=>a.k<=ix);need(arm,"complete guard");
   let s={q:0,v},clock=0,first=null;
   while(s.q!==1&&s.q!==trap){
    const e=scan(s);need(e,"no dead end");
    // Independently compare full original scan at control selection and
    // at the restoration stage, not just selected endpoint.
    if(s.q===dispatch||s.q===arm.mid){const f=scan(s,true);need(f&&f.i===e.i&&same(f.s.v,e.s.v),"global guard scan")}
    if(s.q===dispatch){need(e.i===arm.i,"original guard ordinal");first=e.i}
    if(s.q===arm.mid){need(e.i===first+1&&same(e.s.v,initial),"restored public index");guardRestore++}
    s=e.s;clock++;need(clock<10000,"finite macro");
   }
   const expected=initial.slice();let want;
   if(ix>=extent){want=4;fault++;need(s.q===trap,"fault boundary")}
   else {const src=op==="load"?2+ix:value,dest=op==="load"?dst:2+ix;
    want=2*initial[dest]+4*initial[src]+16;
    expected[dest]=initial[src];success++;if(variant)alias++;need(s.q===1,"source boundary")}
   need(clock===want&&same(s.v,expected),"indexed whole source clock/state");
   // Strict prefix is not a completed source event.
   let t={q:0,v:initial};for(let j=0;j<clock-1;j++)t=scan(t).s;
   need(t.q!==1&&t.q!==trap,"short-budget refusal");short++;events+=clock;cases++;
  }
 }
 return {cases,events,success,fault,alias,short,guardRestore,scope:"independent inspected wide indexed emitter stage shape, not native or Agda"};
}
function checkWideOwnedEpochStages(){
 const need=(x,m)=>{if(!x)throw Error(m)},eq=(a,b)=>a.pc===b.pc&&a.v.every((x,i)=>x===b.v[i]);
 let histories=0,macros=0,calls=0,returns=0,segments=0,sampled=0,direct=0,short=0,identityRefusals=0,logical=0n,largest=0n;
 for(const [B,C] of [[256n,2n],[729n,3n]]){
  // Source: two nested local calls of distinct extent, shared suffix
  // store, inner and outer return, zero-clock halt. One register.
  // Symbolic control renumbering relative to C++ skeleton allocator.
  const stack=9,work=10,arg=11,site=12,cur=13,nextGen=14,rank=15,digit=16,copyScratch=7;
  const rows=[],fibres=[];let ctrl=10;const fresh=()=>ctrl++;
  function add(q,t,d=[]){const i=rows.length;rows.push({q,t,d});(fibres[q]??=[]).push(i)}
  function pair(q,t,d=[],e=[]){let m=fresh();add(q,m,d);add(m,t,e)}
  function drain(q,l,take=1n,products=[]){let t=fresh();pair(q,q,[[l,-take],...products]);pair(q,t);return t}
  const move=(q,l,t,k=1n,g=1n)=>drain(q,l,k,[[t,g]]);
  const scale=(q,l,b)=>move(move(q,l,work,1n,b),work,l);
  const push=(q,l,b)=>move(scale(q,stack,b),l,stack);
  const pop=(q,l,d,b)=>move(move(move(q,l,work,b),l,d),work,l);
  const copy=(q,l,d,w=work)=>move(drain(q,l,1n,[[w,1n],[d,1n]]),w,l);
  const guard=(q,t,l,k,restore=false)=>pair(q,t,k?[[l,-k]]:[],k&&restore?[[l,k]]:[]);
  function pushEpoch(q){
   q=scale(q,rank,3n);let loop=fresh(),bit=fresh(),end=fresh();pair(q,loop);guard(loop,bit,cur,1n,true);guard(loop,end,cur,0n);
   bit=pop(bit,cur,digit,2n);bit=scale(bit,rank,3n);let a=fresh();pair(bit,a,[[rank,1n]]);pair(move(a,digit,rank),loop);
   end=copy(end,nextGen,cur);let done=fresh();pair(end,done,[[nextGen,1n]]);return done;
  }
  function popEpoch(q){
   q=drain(q,cur);let loop=fresh(),done=fresh(),one=fresh(),zero=fresh();pair(q,loop);
   let a=pop(loop,rank,digit,3n);guard(a,one,digit,2n);guard(a,zero,digit,1n);guard(a,done,digit,0n);
   pair(scale(one,cur,2n),loop,[[cur,1n]]);pair(scale(zero,cur,2n),loop);return done;
  }
  // Ordinary skeleton store and entry/resume jumps.
  let q=fresh();pair(2,q);q=drain(q,3);q=copy(q,0,3,copyScratch);pair(q,3);
  for(const [a,b] of [[6,1],[7,5],[8,2],[9,4]]){q=fresh();pair(a,q);pair(q,b)}
  const sharedStart=rows.length,restore=fresh();let dispatch=pop(restore,stack,site,C);dispatch=pop(dispatch,stack,0,B);
  const invalid=fresh();guard(dispatch,invalid,site,2n);
  for(const k of [1,0]){
   q=fresh();guard(dispatch,q,site,BigInt(k));
   for(let j=k+1;j>0;j--){q=drain(q,j);q=pop(q,stack,j,B)}
   q=drain(q,0);q=move(q,arg,0);pair(q,k?9:7);
  }
  const sharedEnd=rows.length,siteDescriptors=[],returnDescriptors=[];
  for(const k of [0,1]){
   const start=rows.length;q=fresh();pair(k,q);q=copy(q,0,arg);q=pushEpoch(q);
   for(let j=1;j<=k+1;j++)q=push(q,j,B);
   q=push(q,0,B);q=scale(q,stack,C);const z=fresh();pair(q,z,k?[[stack,BigInt(k)]]:[]);
   q=move(z,arg,0);pair(q,k?8:6);siteDescriptors.push({pc:k,arg:0,dst:0,owned:k+1,entry:k?8:6,resume:k?9:7,range:[start,rows.length]});
  }
  const traps=new Set();
  for(const p of [3,4]){
   const start=rows.length;q=fresh();const trap=fresh();traps.add(trap);guard(p,q,stack,3n,true);guard(p,trap,stack,0n);
   q=move(q,0,arg);q=popEpoch(q);q=drain(q,0);pair(q,restore);returnDescriptors.push({pc:p,arg:0,trap,range:[start,rows.length]});
  }
  const haltStart=rows.length,trap=fresh();traps.add(trap);guard(5,trap,stack,3n,true);
  const meta={stack,work,arg,site,cur,nextGen,rank,digit,B:Number(B),C:Number(C),regs:1,memBase:1,epochs:true,shared:[sharedStart,sharedEnd],restore,dispatch,sites:siteDescriptors,returns:returnDescriptors,halts:[{pc:5,trap,range:[haltStart,rows.length]}]};
  verifyContinuationRegions(rows,meta);
  for(const wrong of [{...meta,sites:siteDescriptors.map((s,i)=>i?{...s,owned:s.owned-1}:s)},{...meta,sites:siteDescriptors.map((s,i)=>i?{...s,resume:siteDescriptors[0].resume}:s)}]){
   let refused=false;try{verifyContinuationRegions(rows,wrong)}catch(e){refused=true}need(refused,"nested descriptor mutation");identityRefusals++;
  }
  function apply(i,s){const r=rows[i];if(r.q!==s.pc)return null;const v=s.v.slice();for(const [l,d] of r.d){v[l]+=d;if(v[l]<0n)return null}return {pc:r.t,v}}
  function scan(s,full=false){for(const i of full?rows.keys():(fibres[s.pc]??[])){const t=apply(i,s);if(t)return [i,t]}return null}
  function fire(s,i){const a=scan(s,true);need(a&&a[0]===i,"first original ordinal");const b=scan(a[1],true);need(b&&b[0]===i+1,"second original ordinal");sampled+=2;return b[1]}
  function shift(s,i,n){const v=s.v.slice();for(const [l,d] of rows[i].d){v[l]+=d*n;need(v[l]>=0n,"negative");}return {pc:s.pc,v}}
  function macro(s,budget,record=true){
   let t=s,clock=0n;const start=scan(t);if(!start){need(t.pc===5,"unexpected halt");return {t,clock,halt:true}}
   let count=0;
   do{
    const e=scan(t);need(e,"dead end");const i=e[0],a=rows[i],b=rows[i+1],neg=a.d.filter(x=>x[1]<0n);
    let n=1n;
    if(b.t===a.q&&b.q===a.t&&b.d.length===0&&neg.length===1&&fibres[a.q][0]===i&&fibres[a.t].length===1&&new Set(a.d.map(x=>x[0])).size===a.d.length){
     n=t.v[neg[0][0]]/(-neg[0][1]);need(n>0n,"positive repetition");
    }
    if(clock+2n*n>budget)return null;
    if(n===1n)t=fire(t,i);
    else{
     const endpoint=shift(t,i,n);
     for(const j of new Set([0n,n/2n,n-1n]))need(eq(fire(shift(t,i,j),i),shift(t,i,j+1n)),"sampled original pair");
     if(n<=32n){let s=t;for(let j=0n;j<n;j++){s=fire(s,i);if(record)direct+=2;}need(eq(s,endpoint),"expanded bounded segment")}
     t=endpoint;
    }
    clock+=2n*n;if(record)segments++;need(++count<10000,"stage cap");
   }while(t.pc>=6&&!traps.has(t.pc));
   return {t,clock,halt:false}
  }
  // Independent source representation: explicit saved prefix, register,
  // original site and caller generation. No decode from emitted rank.
  const frameRank=frames=>frames.reduce((r,f)=>{for(const v of f.mem)r=r*B+v;return (r*B+f.reg)*C+BigInt(f.site)},1n);
  const epochRank=frames=>frames.reduce((r,f)=>{r*=3n;for(let g=f.g;g;g/=2n)r=r*3n+g%2n+1n;return r},1n);
  for(const reg of [0n,1n,7n,255n]){
   let s={pc:0,v:Array(17).fill(0n)};s.v[0]=reg;s.v[1]=11n;s.v[2]=23n;s.v[3]=91n;s.v[stack]=1n;s.v[nextGen]=1n;s.v[rank]=1n;
   let t={pc:0,reg,mem:[11n,23n,91n],frames:[],g:0n,n:1n,halt:false};
   while(!t.halt){
    const m=macro(s,1n<<4096n);need(m,"macro");const p=t.pc;
    const oracle=continuationClockModel(t,B,C);if(oracle!==null)need(m.clock===oracle,"independent nested continuation clock");
    if(p===0||p===1){t.frames.push({site:p,mem:t.mem.slice(0,p+1),reg:t.reg,g:t.g});for(let j=0;j<=p;j++)t.mem[j]=0n;t.g=t.n++;t.pc=p+1;calls++;}
    else if(p===2){t.mem[2]=t.reg;t.pc=3;}
    else if(p===3||p===4){const f=t.frames.pop();for(let j=0;j<f.mem.length;j++)t.mem[j]=f.mem[j];t.g=f.g;t.pc=f.site?4:5;returns++;}
    else if(p===5)t.halt=true;
    const v=m.t.v;
    need(m.t.pc===t.pc&&m.halt===t.halt&&v[0]===t.reg&&t.mem.every((x,i)=>v[i+1]===x),"full public source");
    need(v[stack]===frameRank(t.frames)&&v[rank]===epochRank(t.frames)&&v[cur]===t.g&&v[nextGen]===t.n,"site/rank/epoch source");
    need(v.every((x,i)=>i<4||[stack,cur,nextGen,rank].includes(i)||x===0n),"complete scratch and public logs");
    if(t.frames.length){const fs=t.frames.map(f=>({...f}));fs[fs.length-1].site=1-fs[fs.length-1].site;need(frameRank(fs)!==v[stack],"site substitution");identityRefusals++}
    if(m.clock){need(!macro(s,m.clock-1n,false),"short budget");short++}
    else need(eq(s,m.t),"zero halt");
    logical+=m.clock;if(m.clock>largest)largest=m.clock;s=m.t;macros++;
   }
   need(t.mem[0]===11n&&t.mem[1]===23n&&t.mem[2]===reg&&t.g===0n&&t.n===3n&&s.v[stack]===1n&&s.v[rank]===1n,"owned/shared/retirement");
   histories++;
  }
 }
 return {histories,macros,calls,returns,segments,sampled,direct,short,identityRefusals,logical:logical.toString(),largest:largest.toString(),scope:"independent inspected emitter stage model; logical clock includes compressed repetitions, sampled counts include budget reruns; not native or kernel"};
}
function wideAliasedFixture(){
 const rows=[],stages={};let ctr=3;
 const fresh=()=>ctr++;
 const pair=(q,t,d=[],e=[])=>{const mid=fresh(),i=rows.length;rows.push({q,t:mid,d},{q:mid,t,d:e});return {q,t,mid,i}};
 const drain=(name,q,l,k=1,ps=[])=>{const t=fresh(),i=rows.length;pair(q,q,[[l,-k],...ps]);pair(q,t);if(name)stages[name]={q,t,i,l,ps};return t};
 const move=(name,q,l,d,k=1,g=1)=>drain(name,q,l,k,[[d,g]]);
 // C::compile([halt, halt, jump 1],1,0)
 let q=fresh();const sk1=pair(2,q),sk2=pair(q,1);
 // wide builder shared return body even with no sites
 const restore=fresh();q=move(null,restore,6,7,256);q=move(null,q,6,0);q=move(null,q,7,6);
 const invalid=fresh();pair(q,invalid);
 // checkedAdd(0,0,0) then halt
 q=fresh();const entry=pair(0,q);
 q=drain("capture1",q,0,1,[[7,1],[8,1]]);q=move("restore1",q,7,0);
 q=drain("capture2",q,0,1,[[7,1],[8,1]]);q=move("restore2",q,7,0);
 const bad=fresh(),ok=fresh(),trap=fresh(),dispatch=q;
 const hi=pair(q,bad,[[8,-256]]),lo=pair(q,ok);
 q=drain("badClear",bad,8);const fail=pair(q,trap);
 q=drain("okClear",ok,0);q=move("install",q,8,0);const success=pair(q,2);
 const haltTrap=fresh();pair(1,haltTrap,[[6,-3]],[[6,3]]);
 return {rows,stages,sk1,sk2,entry,hi,lo,fail,success,trap,dispatch,haltTrap,controls:ctr};
}
function checkWideAliasedExact(){
 const f=wideAliasedFixture(),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),need=(x,m)=>{if(!x)throw Error(m)};
 const scan=(s)=>{for(let i=0;i<f.rows.length;i++){const r=f.rows[i];if(r.q!==s.q)continue;let v=s.v.slice();if(r.d.some(([l,d])=>d<0&&v[l]<-d))continue;for(const [l,d] of r.d)v[l]+=d;return [i,{q:r.t,v}]}return null};
 let cases=0,events=0,halts=0,overflow=0,refusals=0;
 for(let n=0;n<256;n++)for(const [wrap,effect] of [[0,0],[1,255]]){
  let s={q:0,v:[n,wrap,effect,0,0,0,1,0,0,0]},word=[];
  const high=n+n>=256,expect=[high?n:n+n,wrap,effect,0,0,0,1,0,0,0];
  const D=(i,k)=>[...Array.from({length:k},()=>[i,i+1]).flat(),i+2,i+3];
  const pre=[f.entry.i,f.entry.i+1,...D(f.stages.capture1.i,n),...D(f.stages.restore1.i,n),...D(f.stages.capture2.i,n),...D(f.stages.restore2.i,n)];
  const tail=high?[f.hi.i,f.hi.i+1,...D(f.stages.badClear.i,2*n-256),f.fail.i,f.fail.i+1]:
   [f.lo.i,f.lo.i+1,...D(f.stages.okClear.i,n),...D(f.stages.install.i,2*n),f.success.i,f.success.i+1,f.sk1.i,f.sk1.i+1,f.sk2.i,f.sk2.i+1];
  const expected=pre.concat(tail);
  while(s.q!==1&&s.q!==f.trap){const e=scan(s);need(e&&e[0]===expected[word.length],"original ordinal");word.push(e[0]);s=e[1];events++;need(word.length<=expected.length,"bounded");if(word.length<expected.length)need(s.q!==1&&s.q!==f.trap,"early boundary")}
  need(eq(word,expected)&&eq(s.v,expect),"whole literal state");
  need(word.length===(high?12*n-496:14*n+22),"clock "+n+" got "+word.length);
  need(!scan(s),"terminal no rule");if(high)overflow++;else halts++;refusals++;cases++;
 }
 return {cases,events,halts,overflow,refusals,rows:f.rows.length,controls:f.controls,scope:"exact source-inspected restricted numeric emitter layout; not extracted C++ or Agda"};
}
function checkGenerationCanonical(){
 const need=(x,m)=>{if(!x)throw Error(m)};
 const inc=bits=>{if(bits.length===1)return [0,1];if(bits[0]===0)return [1,...bits.slice(1)];return [0,...inc(bits.slice(1))]};
 const value=bits=>bits.reduceRight((x,b)=>2n*x+BigInt(b),0n);
 let positive=[1],cases=0,pushDigits=0,popDigits=0,delimiters=0,large=0;
 const check=(g,bits,rank)=>{
  need(value(bits)===g&&(g===0n?bits.length===0:bits.at(-1)===1),"canonical representation");
  let r=3n*rank,k=g;
  for(const b of bits){need(k>0n&&k%2n===BigInt(b),"binary low-bit");k/=2n;r=3n*r+BigInt(b+1);pushDigits++}
  need(k===0n,"push exit");
  let a=0n;
  for(let j=bits.length;j-->0;){const t=r%3n;r/=3n;need(t===BigInt(bits[j]+1),"nonzero trit");a=2n*a+t-1n;popDigits++}
  need(r%3n===0n&&r/3n===rank&&a===g,"delimiter and rank inverse");delimiters++;cases++;
 };
 for(let n=0;n<=4096;n++){const bits=n===0?[]:positive;for(const rank of [1n,7n,(1n<<128n)+17n])check(BigInt(n),bits,rank);if(n>0)positive=inc(positive)}
 for(const g of [(1n<<64n)-1n,1n<<64n,(1n<<256n)+17n,(1n<<2048n)-1n]){const bits=g.toString(2).split("").reverse().map(Number);check(g,bits,(1n<<256n)+1n);large++}
 return {cases,pushDigits,popDigits,delimiters,large,scope:"independent canonical normalization and radix arithmetic, not ambient native execution or kernel"};
}
function generationEmitterFixture(){
 const rows=[],drains={},pairs={};let controls=5;
 const fresh=()=>controls++;
 const pair=(q,t,d=[],e=[],name)=>{const mid=fresh(),i=rows.length;rows.push({q,t:mid,d},{q:mid,t,d:e});if(name)pairs[name]={q,t,mid,i,d,e};return t};
 const drain=(q,l,k=1,ps=[],name)=>{const t=fresh(),i=rows.length;pair(q,q,[[l,-k],...ps]);pair(q,t);if(name)drains[name]={q,t,i,l,k,ps};return t};
 const move=(q,l,t,k=1,g=1,name)=>drain(q,l,k,[[t,g]],name);
 const scale=(q,l,b,name)=>move(move(q,l,7,1,b,name?name+"Out":undefined),7,l,1,1,name?name+"Back":undefined);
 const pop=(q,l,d,b,name)=>move(move(move(q,l,7,b,1,name?name+"Quot":undefined),l,d,1,1,name?name+"Rem":undefined),7,l,1,1,name?name+"Back":undefined);
 const copy=(q,l,d)=>move(drain(q,l,1,[[7,1],[d,1]]),7,l);
 const guard=(q,t,l,k,restore=false,name)=>pair(q,t,k?[[l,-k]]:[],k&&restore?[[l,k]]:[],name);
 for(const [s,t] of [[3,2],[4,1]]){const q=fresh();pair(s,q);pair(q,t)}
 const restore=fresh();let q=pop(restore,6,0,256);
 const invalid=fresh();guard(q,invalid,9,1);const action=fresh();guard(q,action,9,0);
 q=drain(action,0);q=move(q,8,0);pair(q,4);
 q=fresh();pair(0,q);q=copy(q,0,8);
 const pushStart=q;q=scale(q,12,3,"pushDelimiter");let pushLoop=fresh(),pushBit=fresh(),pushEnd=fresh();pair(q,pushLoop,[],[],"pushEnter");
 guard(pushLoop,pushBit,10,1,true,"pushGuard");guard(pushLoop,pushEnd,10,0,false,"pushZero");
 pushBit=pop(pushBit,10,13,2,"pushDigit");pushBit=scale(pushBit,12,3,"pushScale");
 const add=fresh();pair(pushBit,add,[[12,1]],[],"pushAdd");pair(move(add,13,12,1,1,"pushMove"),pushLoop,[],[],"pushReturn");
 pushEnd=copy(pushEnd,11,10);const pushDone=fresh();pair(pushEnd,pushDone,[[11,1]]);
 q=scale(pushDone,6,256);q=move(q,0,6);const afterSite=fresh();pair(q,afterSite);q=move(afterSite,8,0);pair(q,3);
 const haltTrap=fresh();guard(1,haltTrap,6,3,true);
 q=fresh();const retTrap=fresh();guard(2,q,6,3,true);guard(2,retTrap,6,0);
 q=move(q,0,8);
 const popStart=q;q=drain(q,10,1,[],"clearCurrent");
 const loop=fresh(),done=fresh(),one=fresh(),zero=fresh();pair(q,loop,[],[],"popEnter");
 const dispatch=pop(loop,12,13,3,"pop");
 guard(dispatch,one,13,2,false,"oneGuard");guard(dispatch,zero,13,1,false,"zeroGuard");guard(dispatch,done,13,0,false,"delimiter");
 q=scale(one,10,2,"oneScale");pair(q,loop,[[10,1]],[],"oneReturn");
 q=scale(zero,10,2,"zeroScale");pair(q,loop,[],[],"zeroReturn");
 q=drain(done,0);pair(q,restore);
 return {rows,drains,pairs,controls,loop,done,dispatch,popStart,haltTrap,retTrap,pushStart,pushLoop,pushDone};
}
function checkGenerationEmitter(){
 const f=generationEmitterFixture(),need=(x,m)=>{if(!x)throw Error(m)},fibres=[];
 f.rows.forEach((r,i)=>(fibres[r.q]??=[]).push(i));
 function apply(s,i){const r=f.rows[i];if(r.q!==s.q)return null;const v=s.v.slice();for(const [l,d] of r.d){v[l]+=BigInt(d);if(v[l]<0n)return null}return {q:r.t,v}}
 function scan(s,full=false){for(const i of full?f.rows.keys():(fibres[s.q]??[])){const t=apply(s,i);if(t)return [i,t]}return null}
 const eq=(a,b)=>a.q===b.q&&a.v.every((x,i)=>x===b.v[i]);
 let cases=0,segments=0,samples=0,expanded=0,logical=0n,delimiters=0,revisits=0,pushes=0,pops=0;
 function run(initial,entry,exit,loop,headPairs,expectedHeads){
  let s={q:entry,v:initial.slice()},clock=0n,heads=0;
  const shift=(s,i,n)=>{const v=s.v.slice();for(const [l,d] of f.rows[i].d)v[l]+=BigInt(d)*n;return {q:s.q,v}};
  const fire=(s,i)=>{const a=scan(s,true);need(a&&a[0]===i,"first ordinal");const b=scan(a[1],true);need(b&&b[0]===i+1,"private return ordinal");samples+=2;return b[1]};
  let count=0;
  while(s.q!==exit){
   const e=scan(s);need(e,"no internal dead end");const i=e[0],a=f.rows[i],b=f.rows[i+1];let n=1n;
   if(b.q===a.t&&b.t===a.q&&b.d.length===0&&a.d.filter(x=>x[1]<0).length===1&&fibres[a.q][0]===i&&fibres[a.t].length===1){
    const [l,d]=a.d.find(x=>x[1]<0);n=s.v[l]/BigInt(-d);need(n>0n,"positive drain");
   }
   if(n===1n){s=fire(s,i);expanded+=2}
   else{const t=shift(s,i,n);for(const j of new Set([0n,n/2n,n-1n]))need(eq(fire(shift(s,i,j),i),shift(s,i,j+1n)),"affine original step");if(n<=16n){let x=s;for(let j=0n;j<n;j++)x=fire(x,i);need(eq(x,t),"expanded segment");expanded+=Number(2n*n)}s=t}
   if(s.q===loop){
    if(headPairs.includes(i)){need(s.v[7]===0n&&s.v[13]===0n,"semantic loop head scratch");heads++;}
    else{need(i===f.drains.popQuot.i&&s.v[7]>0n,"internal quotient revisit");revisits++;}
   }
   if(i===f.pairs.delimiter.i)delimiters++;clock+=2n*n;segments++;need(++count<10000,"bounded");
  }
  need(heads===expectedHeads,"digit iteration count");logical+=clock;return s;
 }
 for(const g of [0n,1n,2n,3n,7n,13n,31n,255n,256n,1024n,(1n<<64n)+13n])for(const prefix of [1n,17n,(1n<<80n)+7n]){
  let packed=prefix*3n;for(let k=g;k;k/=2n)packed=packed*3n+k%2n+1n;
  const len=g===0n?0:g.toString(2).length;
  const initial=[19n,1n,23n,0n,0n,0n,99n,0n,7n,0n,g,g+9n,prefix,0n];
  const p=run(initial,f.pushStart,f.pushDone,f.pushLoop,[f.pairs.pushEnter.i,f.pairs.pushReturn.i],len+1);
  const expectPush=initial.slice();expectPush[10]=g+9n;expectPush[11]=g+10n;expectPush[12]=packed;
  need(eq(p,{q:f.pushDone,v:expectPush}),"push and fresh issuance");pushes++;
  const out=run(p.v,f.popStart,f.done,f.loop,[f.pairs.popEnter.i,f.pairs.oneReturn.i,f.pairs.zeroReturn.i],len+1);
  const expected=p.v.slice();expected[10]=g;expected[12]=prefix;
  need(eq(out,{q:f.done,v:expected}),"full pop source/identity");pops++;cases++;
 }
 return {cases,pushes,pops,rows:f.rows.length,controls:f.controls,segments,samples,expanded,delimiters,revisits,logical:logical.toString(),scope:"full source-inspected numeric table; compressed original-pair checks, not C++ extraction/kernel"};
}
function checkWidePhiClock(){
 const need=(x,m)=>{if(!x)throw Error(m)},eq=(a,b)=>a.every((v,i)=>v===b[i]);
 let cases=0,events=0,faults=0,aliases=0,phiWrites=0;
 // All distinct destination subsets, all RHS choices, including cycles
 // and self-copies. Three registers and two memory cells.
 function choices(i=0,ps=[]){
  if(i===3)return [ps];
  return choices(i+1,ps).concat(...[0,1,2].map(s=>choices(i+1,ps.concat([[i,s]]))));
 }
 for(const op of ["checked","load","store"])for(const seed of [[0,1,2,3,4],[127,128,255,5,6],[2,0,9,7,8]])for(const dst of [0,1,2])for(const ps of choices()){
  let rows=[],fresh=10;const pair=(q,t,d=[],e=[])=>{let m=fresh++;rows.push({q,t:m,d},{q:m,t,d:e})};
  const drain=(q,l,ps=[])=>{let t=fresh++;pair(q,q,[[l,-1],...ps]);pair(q,t);return t};
  const move=(q,l,t)=>drain(q,l,[[t,1]]);
  const copy=(q,l,t)=>move(drain(q,l,[[5,1],[t,1]]),5,l);
  const guard=(q,t,l,k,restore)=>pair(q,t,k?[[l,-k]]:[],k&&restore?[[l,k]]:[]);
  let q=fresh++;pair(0,q);const trap=fresh++,aux=fresh++;
  const snapshot=seed.slice();let expected,base;
  if(op==="checked"){
   q=copy(q,0,6);q=copy(q,1,6);const bad=fresh++,ok=fresh++;guard(q,bad,6,256,false);guard(q,ok,6,0,false);
   pair(drain(bad,6),trap);pair(move(drain(ok,dst),6,dst),aux);
   const n=seed[0]+seed[1];
   if(n>=256){expected=seed.slice();base=6*n-496;}
   else{snapshot[dst]=n;base=6*n+2*seed[dst]+22;}
  }else{
   guard(q,trap,1,2,true);
   for(let k=2;k-->0;){const action=fresh++;guard(q,action,1,k,true);
    const from=op==="load"?3+k:dst,to=op==="load"?dst:3+k;pair(copy(drain(action,to),from,to),aux);
   }
   const ix=seed[1];
   if(ix>=2){expected=seed.slice();base=4;}
   else{const from=op==="load"?3+ix:dst,to=op==="load"?dst:3+ix;base=2*seed[to]+4*seed[from]+16;snapshot[to]=seed[from];}
  }
  q=fresh++;pair(aux,q);
  ps.forEach(([d,s],i)=>{q=copy(q,s,7+i)});
  ps.forEach(([d,s],i)=>{q=move(drain(q,d),7+i,d)});
  pair(q,1);
  if(expected)faults++;
  else{expected=snapshot.slice();for(const [d,s] of ps){base+=6*snapshot[s]+2*snapshot[d]+8;expected[d]=snapshot[s];phiWrites++;if(d===s)aliases++;}}
  const fibres=[];rows.forEach((r,i)=>(fibres[r.q]??=[]).push(i));
  let s={q:0,v:seed.concat([0,0,0,0,0])},clock=0;
  while(s.q!==1&&s.q!==trap){let selected=false;for(const i of fibres[s.q]??[]){const r=rows[i];const v=s.v.slice();if(r.d.some(([l,d])=>d<0&&v[l]<-d))continue;for(const [l,d] of r.d)v[l]+=d;s={q:r.t,v};selected=true;break}need(selected,"dead end");need(++clock<10000,"bound")}
  need(clock===base&&eq(s.v,expected.concat([0,0,0,0,0])),"arithmetic + arbitrary phi clock/state");events+=clock;cases++;
 }
 return {cases,events,faults,aliases,phiWrites,scope:"independent inspected stage shape, not actual C++ or kernel"};
}
function continuationClockModel(t,B,C,epoch=true){
 // Independent source-derived clock, no use of emitted rows.
 const frameRank=t.frames.reduce((r,f)=>{for(const x of f.mem)r=r*B+x;return (r*B+f.reg)*C+BigInt(f.site)},1n);
 const epochRank=t.frames.reduce((r,f)=>{r*=3n;for(let g=f.g;g;g/=2n)r=r*3n+g%2n+1n;return r},1n);
 let cost=2n,rank=frameRank,grank=epochRank;
 const scale=(x,b)=>{cost+=2n*(x+x*b)+4n;return x*b};
 const push=(x,b,d)=>{x=scale(x,b);cost+=2n*d+2n;return x+d};
 const pop=(x,b)=>{const q=x/b,d=x%b;cost+=2n*(2n*q+d)+6n;return [q,d]};
 if(t.pc===5)return t.frames.length?2n:0n;
 if(t.pc===0||t.pc===1){
  cost+=4n*t.reg+4n;
  if(epoch){grank=scale(grank,3n);cost+=2n;for(let g=t.g;g;){let d;cost+=2n;[g,d]=pop(g,2n);grank=scale(grank,3n);cost+=2n;grank++;cost+=2n*d+2n;grank+=d;cost+=2n}cost+=2n+4n*t.n+4n+2n}
  for(const x of t.mem.slice(0,t.pc+1))rank=push(rank,B,x);
  rank=push(rank,B,t.reg);if(C>1n)rank=scale(rank,C);
  return cost+2n+2n*t.reg+2n+2n+4n;
 }
 if(t.pc===3||t.pc===4){
  if(!t.frames.length)return 2n;
  cost+=2n*t.reg+2n;
  if(epoch){cost+=2n*t.g+4n;let a=0n;for(;;){let d;[grank,d]=pop(grank,3n);cost+=2n;if(!d)break;a=scale(a,2n);cost+=2n;a+=d-1n}if(a!==t.frames.at(-1).g)throw Error("generation oracle")}
  cost+=4n;
  if(C>1n)[rank]=pop(rank,C);
  const f=t.frames.at(-1);[rank]=pop(rank,B);cost+=2n;
  for(let j=f.mem.length;j-->0;){cost+=2n*t.mem[j]+2n;[rank]=pop(rank,B)}
  return cost+2n*f.reg+2n+2n*t.reg+2n+2n+4n;
 }
 return null;
}
function checkWholeRootedContinuation(){
 const f=generationEmitterFixture(),need=(b,m)=>{if(!b)throw Error(m)},fibres=[];
 f.rows.forEach((r,i)=>(fibres[r.q]??=[]).push(i));
 const eq=(a,b)=>a.q===b.q&&a.v.every((x,i)=>x===b.v[i]);
 function scan(s,full=false){for(const i of full?f.rows.keys():(fibres[s.q]??[])){const r=f.rows[i];if(r.q!==s.q)continue;const v=s.v.slice();if(r.d.some(([l,d])=>v[l]+d<0))continue;for(const [l,d] of r.d)v[l]+=d;return [i,{q:r.t,v}]}return null}
 let histories=0,macros=0,events=0,fullScans=0,short=0,zero=0,traps=0;
 function run(s,end,clock){
  for(let k=0;k<clock;k++){
   const e=scan(s);need(e,"dead end");
   if(k===0||k===clock-1||k%31===0){const a=scan(s,true);need(a&&a[0]===e[0]&&eq(a[1],e[1]),"full original scan");fullScans++}
   s=e[1];events++;
   if(k+1<clock)need(s.q>=3&&s.q!==f.haltTrap&&s.q!==f.retTrap,"premature source boundary");
  }
  need(s.q===end,"exact source clock");short++;macros++;return s;
 }
 for(let x=0;x<256;x++)for(const [wrap,effect] of [[0,0],[1,255]]){
  const seed=[x,wrap,effect,0,0,0,1,0,0,0,0,1,1,0];
  const start={q:0,v:seed};
  let s=run(start,2,562+8*x);
  const callee=[x,wrap,effect,0,0,0,256+x,0,0,0,1,2,3,0];
  need(eq(s,{q:2,v:callee}),"whole call state");
  s=run(s,1,48+8*x);
  const finish=seed.slice();finish[11]=2;
  need(eq(s,{q:1,v:finish})&&!scan(s,true),"whole return and zero halt");
  zero++;macros++;histories++;
 }
 for(const [pc,stack,trap] of [[2,1,f.retTrap],[1,256,f.haltTrap]]){
  const s={q:pc,v:[7,1,19,0,0,0,stack,0,0,0,0,1,1,0]};
  const end=run(s,trap,2);need(eq(end,{q:trap,v:s.v}),"stack trap atomic");traps++;
 }
 return {histories,macros,events,fullScans,short,zero,traps,scope:"full inspected original numeric table; all byte values, indexed scans with full scan sampling; not native/kernel"};
}
function checkUniformNumericDrain(){
 const need=(x,m)=>{if(!x)throw Error(m)},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 let cases=0,events=0,refusals=0,coordinates=0,certificates=0;
 for(const n of [1,2,3,5])for(let src=0;src<n;src++)for(const k of [1,2,5]){
  const others=Array.from({length:n},(_,i)=>i).filter(i=>i!==src);
  const gainSets=[[],...others.map(i=>[[i,2]])];
  for(let i=0;i<others.length;i++)for(let j=i+1;j<others.length;j++)gainSets.push([[others[i],1],[others[j],3]]);
  for(const gains of gainSets){
   const rows=[{q:80,t:81,d:[]},{q:81,t:82,d:[]},{q:10,t:11,d:[[src,-k],...gains]},{q:11,t:10,d:[]},{q:10,t:12,d:[]},{q:12,t:13,d:[]},{q:13,t:14,d:[]}];
   const fibre=(rs,q)=>rs.flatMap((r,i)=>r.q===q?[[i,r]]:[]);
   const certificate=[[10,[2,4]],[11,[3]],[12,[5]]];
   const valid=(rs,boundary)=>certificate.every(([q,ids])=>!boundary.includes(q)&&eq(fibre(rs,q),ids.map(i=>[i,rows[i]])));
   need(valid(rows,[13]),"uniform anchor certificate");certificates++;
   for(const q of [10,11,12]){need(!valid(rows.concat({q,t:99,d:[]}),[13]),"competing fibre");refusals++;need(!valid(rows,[q,13]),"private port");refusals++}
   const changed=rows.map((r,i)=>i===2?{...r,d:[[src,-k-1],...gains]}:r);
   need(!valid(changed,[13]),"wrong effect");refusals++;
   for(const m of [0,1,3,8])for(let rem=0;rem<k;rem++)for(const background of [Array(n).fill(0),Array.from({length:n},(_,i)=>11+7*i)]){
    let v=background.slice();v[src]=m*k+rem;let q=10;let os=[];
    const expect=background.slice();expect[src]=rem;for(const [l,d] of gains)expect[l]+=m*d;
    while(q!==13){let found=false;for(let i=0;i<rows.length;i++){const r=rows[i];if(r.q!==q||r.d.some(([l,d])=>v[l]+d<0))continue;for(const [l,d] of r.d)v[l]+=d;q=r.t;os.push(i);events++;found=true;break}need(found&&os.length<=2*m+2,"drain termination")}
    need(eq(v,expect)&&eq(os,[...Array.from({length:m},()=>[2,3]).flat(),4,5]),"exact vector and original word");
    coordinates+=n;cases++;
   }
  }
 }
 return {certificates,cases,events,refusals,coordinates,scope:"independent arbitrary-lane full fibre/vector model"};
}
function checkVariableWidthStack(){
 const need=(x,m)=>{if(!x)throw Error(m)};
 let histories=0,frames=0,words=0,siteRefusals=0;
 for(const [B,C] of [[256n,4n],[729n,9n],[256n,1n]]){
  const widths=C===1n?[3]:[1,2,4,7];const pack=(stack)=>{let r=1n;for(const f of stack){for(const d of f.words)r=r*B+d;r=r*C+BigInt(f.site)}return r};
  for(let depth=0;depth<=24;depth++)for(let seed=0;seed<24;seed++){
   const s=Array.from({length:depth},(_,i)=>{const site=(seed+3*i)%widths.length;return {site,words:Array.from({length:widths[site]},(_,j)=>BigInt((seed*13+i*17+j*31)%256))}});
   let rank=pack(s);const original=rank;
   for(let i=s.length;i-->0;){const f=s[i],site=Number(rank%C);rank/=C;need(site===f.site,"original site");frames++;
    for(let j=widths[site];j-->0;){need(rank%B===f.words[j],"original word");rank/=B;words++}
   }
   need(rank===1n,"root sentinel");histories++;
   if(s.length&&C>1n){const t=s.map(f=>({...f}));const last=t.at(-1);last.site=(last.site+1)%widths.length;need(pack(t)!==original,"site substitution");siteRefusals++}
  }
 }
 return {histories,frames,words,siteRefusals,scope:"independent mixed-radix stack model"};
}
function checkOrdinarySourceClock(){
 const need=(b,m)=>{if(!b)throw Error(m)},eq=(a,b)=>a.length===b.length&&a.every((v,i)=>v===b[i]);
 let cases=0,events=0,wraps=0,zeroBranches=0,positiveBranches=0,phiWrites=0,fullScans=0;
 const byOp={};
 for(const op of ["constant","add","load","store","jump","branchZero","emit"])
 for(const seed of [[0,1,7,11,23,0,0],[127,129,255,5,6,1,211],[255,255,0,8,9,0,255],[0,0,255,1,0,1,7]])
 for(const dst of [0,1,2])for(const ps of [[],[[0,1]],[[0,1],[1,0]],[[0,0],[1,2],[2,1]]]){
  let rows=[],fresh=3;
  const pair=(q,t,d=[],e=[])=>{let m=fresh++;rows.push({q,t:m,d},{q:m,t,d:e})};
  const drain=(q,l,products=[])=>{let t=fresh++;pair(q,q,[[l,-1],...products]);pair(q,t);return t};
  const move=(q,l,t)=>drain(q,l,[[t,1]]);
  const copy=(q,l,t)=>move(drain(q,l,[[8,1],[t,1]]),8,l);
  const assign=(q,l,t)=>copy(drain(q,t),l,t);
  const guard=(q,t,l,k,restore=false,extra=[])=>pair(q,t,[...(k?[[l,-k]]:[]),...extra],k&&restore?[[l,k]]:[]);
  const edge=(q,ps,t)=>{ps.forEach(([d,s],i)=>{q=copy(q,s,9+i)});ps.forEach(([d,s],i)=>{q=move(drain(q,d),9+i,d)});pair(q,t)};
  let q=fresh++;pair(0,q);
  let snap=seed.slice(),clock=0,selected=ps,target=1;
  switch(op){
   case "constant":q=drain(q,dst);{const t=fresh++;pair(q,t,[[dst,37]]);q=t}snap[dst]=37;clock=2*seed[dst]+8;break;
   case "add":{q=copy(q,0,7);q=copy(q,1,7);q=drain(q,5);const t=fresh++;guard(q,t,7,256,false,[[5,1]]);guard(q,t,7,0);q=move(drain(t,dst),7,dst);
    const sum=seed[0]+seed[1],res=sum%256;snap[dst]=res;snap[5]=Number(sum>=256);wraps+=snap[5];clock=4*sum+2*seed[5]+2*seed[dst]+2*res+20;break;}
   case "load":q=assign(q,3,dst);snap[dst]=seed[3];clock=2*seed[dst]+4*seed[3]+10;break;
   case "store":q=assign(q,dst,4);snap[4]=seed[dst];clock=2*seed[4]+4*seed[dst]+10;break;
   case "jump":clock=4;break;
   case "branchZero":{const yes=fresh++,no=fresh++;guard(q,no,dst,1,true);guard(q,yes,dst,0);edge(yes,ps,1);const alt=[[0,2],[2,0]];edge(no,alt,2);clock=6;q=-1;
    if(seed[dst]===0)zeroBranches++;else{positiveBranches++;selected=alt;target=2}break;}
   case "emit":q=assign(q,dst,6);snap[6]=seed[dst];clock=2*seed[6]+4*seed[dst]+10;break;
  }
  if(q!==-1)edge(q,ps,1);
  const expected=snap.slice();for(const [d,s] of selected){clock+=6*snap[s]+2*snap[d]+8;expected[d]=snap[s];phiWrites++}
  const fibres=[];rows.forEach((r,i)=>(fibres[r.q]??=[]).push(i));
  const scan=(s,full=false)=>{for(const i of full?rows.keys():(fibres[s.q]??[])){const r=rows[i];if(r.q!==s.q||r.d.some(([l,d])=>s.v[l]+d<0))continue;const v=s.v.slice();for(const [l,d] of r.d)v[l]+=d;return [i,{q:r.t,v}]}return null};
  let s={q:0,v:seed.concat([0,0,0,0,0])},actual=0;
  while(s.q!==1&&s.q!==2){const e=scan(s);need(e,"ordinary dead end");if(actual%97===0){const a=scan(s,true);need(a&&a[0]===e[0]&&eq(a[1].v,e[1].v),"original priority");fullScans++}s=e[1];need(++actual<=clock,"ordinary clock excess")}
  need(actual===clock&&s.q===target&&eq(s.v,expected.concat([0,0,0,0,0])),"ordinary "+op+" clock/full state");
  cases++;events+=actual;byOp[op]=(byOp[op]??0)+1;
 }
 return {cases,events,wraps,zeroBranches,positiveBranches,phiWrites,fullScans,byOp,scope:"independent ordinary emitter stage model; no native or kernel execution"};
}
function checkExtractedCertificates(){
 const need=(x,m)=>{if(!x)throw Error(m)},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const copy=x=>JSON.parse(JSON.stringify(x));
 const fibre=(rows,q)=>rows.flatMap((r,i)=>r.q===q?[[i,r]]:[]);
 function inventory(rows,reserved){
  need(rows.length%2===0,"pair extent");
  const incoming=new Map();
  for(const r of rows)incoming.set(r.t,(incoming.get(r.t)??0)+1);
  const out=[];
  for(let i=0;i<rows.length;i+=2){
   const a=rows[i],b=rows[i+1];
   need(a.q!==a.t&&b.q!==b.t&&a.t===b.q&&a.t>=reserved&&incoming.get(a.t)===1&&eq(fibre(rows,a.t).map(e=>e[0]),[i+1]),"private pair");
   if(b.t!==a.q||!a.d.length||a.d[0][1]>=0)continue;
   need(i+3<rows.length,"drain extent");const c=rows[i+2],d=rows[i+3];
   need(a.q>=reserved&&c.t>=reserved&&!b.d.length&&!c.d.length&&!d.d.length&&c.q===a.q&&d.q===c.t&&d.t!==a.q,"drain structure");
   need(a.d.slice(1).every(x=>x[1]>0)&&new Set(a.d.map(x=>x[0])).size===a.d.length,"drain effects");
   need(eq(fibre(rows,a.q).map(e=>e[0]),[i,i+2])&&eq(fibre(rows,b.q).map(e=>e[0]),[i+1])&&eq(fibre(rows,d.q).map(e=>e[0]),[i+3]),"complete fibres");
   out.push({i,q:a.q,t:d.t,d:a.d});
  }
  return out;
 }
 let drains=0,mutations=0,shapeRejects=0,inventoryRejects=0,guardCases=0,guardScans=0,refused=0;
 for(const [f,reserved] of [[wideAliasedFixture(),3],[generationEmitterFixture(),5]]){
  const expected=inventory(f.rows,reserved);drains+=expected.length;
  const reject=rows=>{mutations++;try{const got=inventory(rows,reserved);need(!eq(got,expected),"mutation undetected");inventoryRejects++}catch(e){if(e.message==="mutation undetected")throw e;shapeRejects++}};
  for(const d of expected){
   let x=copy(f.rows);x[d.i].d[0][1]--;reject(x);
   x=copy(f.rows);x[d.i+2].q=x[d.i+2].q+10000;reject(x);
   x=copy(f.rows);x[d.i+3].d.push([0,1]);reject(x);
   x=copy(f.rows);x[d.i+1].t=x[d.i+3].t;reject(x);
   x=copy(f.rows);x.push({q:d.q,t:10000,d:[]},{q:10000,t:10001,d:[]});reject(x);
  }
 }
 // Nonconsecutive guard ordinals, real selected arm effects and
 // private restoration. All possible byte inputs across boundaries.
 for(const upper of [0,1,2,4,16,255,256])for(const restore of [false,true]){
  const rows=[],arms=[];let fresh=10;
  const pair=(q,t,d=[],e=[])=>{const m=fresh++;rows.push({q,t:m,d},{q:m,t,d:e})};
  for(let k=upper;k>=0;k--){
   const i=rows.length,t=fresh++,mid=fresh;
   const extra=k===upper?[[1,3]]:[];
   pair(0,t,[...(k?[[0,-k]]:[]),...extra],restore&&k?[[0,k]]:[]);
   arms.push({i,k,mid,t,extra});pair(t,fresh++); // separates original ordinals
  }
  function scan(s){for(let i=0;i<rows.length;i++){const r=rows[i];if(r.q!==s.q||r.d.some(([l,d])=>s.v[l]+d<0))continue;const v=s.v.slice();for(const [l,d] of r.d)v[l]+=d;guardScans++;return [i,{q:r.t,v}]}return null}
  const certificate=(rs,a)=>eq(fibre(rs,0),arms.map(b=>[b.i,rows[b.i]]))&&eq(fibre(rs,a.mid),[[a.i+1,rows[a.i+1]]]);
  for(let x=0;x<=255;x++){
   const a=arms.find(a=>a.k<=x);need(a&&a.k===Math.min(upper,x)&&certificate(rows,a),"guard selection certificate");
   need(arms.slice(0,arms.indexOf(a)).every(b=>b.k>x),"earlier thresholds");
   const first=scan({q:0,v:[x,7,31]});need(first&&first[0]===a.i,"first original ordinal");
   const second=scan(first[1]);need(second&&second[0]===a.i+1&&second[1].q===a.t&&eq(second[1].v,[restore?x:x-a.k,7+(a.k===upper?3:0),31]),"complete guarded pair");
   guardCases++;
  }
  for(const a of arms){const x=copy(rows);x[a.i+1].d.push([2,1]);need(!certificate(x,a),"wrong restoring effect");refused++}
 }
 return {drains,mutations,shapeRejects,inventoryRejects,guardCases,guardScans,guardCertificateRefusals:refused,scope:"independent original numeric table and structural extraction model; not C++/kernel"};
}
function checkInstructionPathWeld(){
 const need=(x,m)=>{if(!x)throw Error(m)},same=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
 let cases=0,events=0,scans=0,overflow=0,indexFaults=0,phiWrites=0,frameCases=0,frameSegments=0,frameScans=0,frameClock=0n;
 const W=6,S=7,P=8,R=11,C=12,N=13;
 const layouts=Array.from({length:6},(_,j)=>Array.from({length:N},(_,i)=>(i*([1,2,3,5,7,11][j])+j)%N));
 function builder(layout){
  const rows=[];let fresh=3;
  const pair=(q,t,d=[],e=[])=>{const m=fresh++;rows.push({q,t:m,d:d.map(([l,k])=>[layout[l],BigInt(k)])},{q:m,t,d:e.map(([l,k])=>[layout[l],BigInt(k)])})};
  const drain=(q,l,k=1,g=[])=>{const t=fresh++;pair(q,q,[[l,-k],...g]);pair(q,t);return t};
  const move=(q,l,t,k=1,g=1)=>drain(q,l,k,[[t,g]]);
  const copy=(q,l,t)=>move(drain(q,l,1,[[W,1],[t,1]]),W,l);
  const assign=(q,l,t)=>copy(drain(q,t),l,t);
  const scale=(q,l,b)=>move(move(q,l,W,1,b),W,l);
  const push=(q,l,b)=>move(scale(q,R,b),l,R);
  const pop=(q,l,b)=>move(move(move(q,R,W,b),R,l),W,R);
  const guard=(q,t,l,k,restore)=>pair(q,t,k?[[l,-k]]:[],k&&restore?[[l,k]]:[]);
  const edge=(q,ps,t)=>{ps.forEach(([d,s],i)=>q=copy(q,s,P+i));ps.forEach(([d,s],i)=>q=move(drain(q,d),P+i,d));pair(q,t)};
  const port=()=>fresh++;
  return {rows,pair,drain,move,copy,assign,push,pop,guard,edge,port};
 }
 function run(b,layout,seed,target,expected,clock,compress=false){
  const rows=b.rows,fibres=[];rows.forEach((r,i)=>(fibres[r.q]??=[]).push(i));
  const phys=xs=>{const v=Array(N).fill(0n);xs.forEach((x,i)=>v[layout[i]]=BigInt(x));return v};
  const equalState=(x,y)=>x.q===y.q&&same(x.v,y.v);
  const apply=(s,i)=>{const r=rows[i];if(r.q!==s.q||r.d.some(([l,d])=>s.v[l]+d<0n))return null;const v=s.v.slice();for(const [l,d] of r.d)v[l]+=d;return {q:r.t,v}};
  const scan=(s,full)=>{for(const i of full?rows.keys():(fibres[s.q]??[])){const t=apply(s,i);if(t)return [i,t]}return null};
  let s={q:0,v:phys(seed)},elapsed=0n,segments=0;
  while(s.q!==target){
   need(s.q!==1&&s.q!==2,"premature source or trap boundary");
   const ev=scan(s,false);need(ev,"internal dead end");const i=ev[0],a=rows[i],c=rows[i+1];
   if(!compress){
    if(elapsed%127n===0n){const x=scan(s,true);need(x&&x[0]===i&&equalState(x[1],ev[1]),"full ordered selection");scans++}
    s=ev[1];elapsed++;events++;
   }else{
    need(i%2===0&&c.q===a.t,"pair shape");
    let n=1n;const consume=a.d.filter(x=>x[1]<0n);
    if(c.t===a.q&&!c.d.length&&consume.length===1&&fibres[a.q][0]===i&&fibres[c.q].length===1){
     const [l,k]=consume[0];n=s.v[l]/(-k);need(n>0n,"positive drain");
    }
    const shift=(x,j)=>{const v=x.v.slice();for(const [l,d] of a.d)v[l]+=d*j;return {q:x.q,v}};
    const pairScan=x=>{const first=scan(x,true);need(first&&first[0]===i,"compressed first original");const second=scan(first[1],true);need(second&&second[0]===i+1,"compressed second original");frameScans+=2;return second[1]};
    if(n===1n)s=pairScan(s);
    else{
     for(const j of new Set([0n,n/2n,n-1n]))need(equalState(pairScan(shift(s,j)),shift(s,j+1n)),"affine segment");
     s=shift(s,n);
    }
    elapsed+=2n*n;segments++;need(segments<1000,"compressed stage bound");
   }
   need(elapsed<=clock,"original clock upper bound");
  }
  need(elapsed===clock&&same(s.v,phys(expected)),"whole vector and independent exact clock");
  if(compress){frameSegments+=segments;frameClock+=elapsed}
 }
 const seeds=[[0,1,7,11,23,91],[127,129,255,5,6,93],[255,255,0,8,9,95],[2,0,9,7,8,97]];
 const phiSets=[[],[[0,0]],[[0,1],[1,0]],[[0,1],[1,2],[2,0]]];
 for(const layout of layouts)for(const op of ["checked","load","store"])for(const publicSeed of seeds)
 for(let dst=0;dst<3;dst++)for(const ps of phiSets){
  const seed=publicSeed.concat(Array(N-publicSeed.length).fill(0));seed[C]=123;
  const b=builder(layout),q=b.port(),aux=b.port();b.pair(0,q);let expected=seed.slice(),snap=seed.slice(),clock=0,trap=false;
  if(op==="checked"){
   // Alias choices vary with destination and seed, including a=b=dst.
   const a=dst,breg=publicSeed[0]%2?dst:(dst+1)%3;
   let d=b.copy(b.copy(q,a,S),breg,S);const hi=b.port(),lo=b.port();b.guard(d,hi,S,256,false);b.guard(d,lo,S,0,false);
   b.pair(b.drain(hi,S),2);b.pair(b.move(b.drain(lo,dst),S,dst),aux);
   const sum=seed[a]+seed[breg];trap=sum>=256;
   if(trap){clock=6*sum-496;overflow++}else{clock=6*sum+2*seed[dst]+22;snap[dst]=sum}
  }else{
   const index=dst,extent=2;const value=(dst+1)%3;b.guard(q,2,index,extent,true);
   for(let k=extent;k-->0;){const act=b.port();b.guard(q,act,index,k,true);const from=op==="load"?3+k:value,to=op==="load"?dst:3+k;b.pair(b.assign(act,from,to),aux)}
   const ix=seed[index];trap=ix>=extent;
   if(trap){clock=4;indexFaults++}else{const from=op==="load"?3+ix:value,to=op==="load"?dst:3+ix;clock=4*seed[from]+2*seed[to]+16;snap[to]=seed[from]}
  }
  const entry=b.port();b.pair(aux,entry);b.edge(entry,ps,1);
  if(!trap){expected=snap.slice();for(const [d,s] of ps){clock+=6*snap[s]+2*snap[d]+8;expected[d]=snap[s];phiWrites++}}
  run(b,layout,seed,trap?2:1,expected,BigInt(clock));cases++;
 }
 // Compose arbitrary-length push and reverse restore for both actual
 // word radices; memory is dirty on return, registers already cleared.
 for(const layout of layouts)for(const radix of [256,729])for(const digits of [[],[3],[3,0],[3,0,1],[4,3,0,1]])for(const sample of [0,1,7]){
  const seed=Array(N).fill(0);seed[R]=1;seed[C]=123;seed[5]=91;
  for(let j=0;j<digits.length;j++)seed[digits[j]]=sample+j;
  const b=builder(layout);let q=b.port();b.pair(0,q);let rank=1n,clock=2n;
  for(const l of digits){q=b.push(q,l,radix);const d=BigInt(seed[l]);clock+=2n*(rank+rank*BigInt(radix)+d)+6n;rank=rank*BigInt(radix)+d}
  // Dirty each owned word (logical memory lanes 3 and 4). Source
  // register lanes remain zero on return, as actual Builder requires.
  for(const l of digits.filter(l=>l>=3)){const next=b.port();b.pair(q,next,[[l,5]]);q=next;clock+=2n}
  for(const l of digits.slice().reverse()){
   if(l>=3){q=b.drain(q,l);clock+=12n}
   q=b.pop(q,l,radix);const quotient=rank/BigInt(radix),rem=rank%BigInt(radix);
   clock+=2n*(2n*quotient+rem)+6n;rank=quotient;
  }
  b.pair(q,1);clock+=2n;need(rank===1n,"rank root");run(b,layout,seed,1,seed,clock,true);frameCases++;
 }
 return {cases,events,scans,overflow,indexFaults,phiWrites,frameCases,frameSegments,frameScans,frameClock:frameClock.toString(),layouts:layouts.length,scope:"independent composed original-rule stage model with lane permutations; compressed frame clock, no native/kernel"};
}
function checkWholeIndexedExtents(){
 const need=(x,m)=>{if(!x)throw Error(m)},eq=(a,b)=>a.length===b.length&&a.every((v,i)=>v===b[i]);
 let cases=0,successes=0,faults=0,events=0,orderedComparisons=0,fullByte=0,zeroExtent=0,phiWrites=0;
 // Fixed source register 0 is also the tested index; load overwrites it.
 // Store reads it as its value. Memory occupies 3..258.
 for(const extent of [0,1,2,7,16,127,255,256])for(const load of [false,true]){
  const base=3,W=259,P=260,C=262,N=263;
  let fresh=3,rows=[];
  const port=()=>fresh++;
  const pair=(q,t,d=[],e=[])=>{const m=port();rows.push({q,t:m,d},{q:m,t,d:e})};
  const drain=(q,l,g=[])=>{const t=port();pair(q,q,[[l,-1],...g]);pair(q,t);return t};
  const move=(q,l,t)=>drain(q,l,[[t,1]]);
  const copy=(q,l,t)=>move(drain(q,l,[[W,1],[t,1]]),W,l);
  const guard=(q,t,k)=>pair(q,t,k?[[0,-k]]:[],k?[[0,k]]:[]);
  const q=port(),aux=port(),entry=port();pair(0,q);
  if(extent<256)guard(q,2,extent);
  const routes=[];
  for(let k=extent;k-->0;){
   const t=port(),ordinal=rows.length;guard(q,t,k);routes.push({k,ordinal});
   const src=load?base+k:0,dst=load?0:base+k;
   pair(copy(drain(t,dst),src,dst),aux);
  }
  pair(aux,entry);
  // Actual 2-cycle phi uses the AFTER-op snapshot.
  let end=copy(copy(entry,1,P),0,P+1);
  end=move(drain(end,0),P,0);end=move(drain(end,1),P+1,1);pair(end,1);
  const fibres=[];rows.forEach((r,i)=>(fibres[r.q]??=[]).push(i));
  const apply=(s,i)=>{const r=rows[i];if(r.q!==s.q||r.d.some(([l,d])=>s.v[l]+d<0))return null;const v=s.v.slice();for(const [l,d] of r.d)v[l]+=d;return {q:r.t,v}};
  const scan=(s,full=false)=>{for(const i of full?rows.keys():(fibres[s.q]??[])){const t=apply(s,i);if(t)return [i,t]}return null};
  for(let x=0;x<256;x++){
   const seed=Array(N).fill(0);seed[0]=x;seed[1]=7;seed[2]=13;seed[C]=99;for(let k=0;k<256;k++)seed[base+k]=(k*17+3)%256;
   const expected=seed.slice(),good=x<extent;
   let clock=4;
   if(good){
    const src=load?base+x:0,dst=load?0:base+x;clock=4*seed[src]+2*seed[dst]+16;expected[dst]=seed[src];
    clock+=8*(expected[0]+expected[1])+16;[expected[0],expected[1]]=[expected[1],expected[0]];successes++;phiWrites+=2;
   }else faults++;
   const start={q:0,v:seed};let s=start,ticks=0;
   while(s.q!==1&&s.q!==2){
    const next=scan(s);need(next,"dead end");
    if(s.q===q){
     const global=scan(s,true);
     need(global&&global[0]===next[0]&&eq(global[1].v,next[1].v),"original dispatch");
     if(good)need(next[0]===routes[extent-1-x].ordinal,"exact original address ordinal");
     else need(next[0]===2,"fault guard ordinal");
     orderedComparisons++;
    }
    s=next[1];need(++ticks<=clock,"clock upper bound");
   }
   need(s.q===(good?1:2)&&ticks===clock&&eq(s.v,expected),"full source endpoint/clock");
   cases++;events+=ticks;if(extent===256)fullByte++;if(extent===0)zeroExtent++;
  }
 }
 return {cases,successes,faults,events,orderedComparisons,fullByte,zeroExtent,phiWrites,scope:"independent actual-shape indexed emitter, every byte at eight extents, not C++/kernel"};
}
function verifyContinuationRegions(rows,m){
 const need=(ok,msg)=>{if(!ok)throw Error(msg)},same=(a,b)=>JSON.stringify(a,(_,v)=>typeof v==="bigint"?Number(v):v)===JSON.stringify(b,(_,v)=>typeof v==="bigint"?Number(v):v);
 const fibres=new Map();rows.forEach((r,i)=>{if(!fibres.has(r.q))fibres.set(r.q,[]);fibres.get(r.q).push(i)});
 const {stack,work,arg,site,cur,nextGen,rank,digit,B,C,regs,memBase,epochs}=m;
 let pairs=0,drains=0,guards=0,regions=0;
 function reader([first,last]){
  let i=first;need(first<=last&&last<=rows.length,"range");
  const pair=(q,d=[],e=[])=>{need(i+2<=last,"pair range");const a=rows[i],b=rows[i+1];need(a.q===q&&a.t===b.q&&same(a.d,d)&&same(b.d,e)&&same(fibres.get(a.t),[i+1]),"pair correspondence");i+=2;pairs++;return b.t};
  const to=(q,t,d=[])=>need(pair(q,d)===t,"target");
  const guard=(q,l,k,restore=false)=>{guards++;return pair(q,k?[[l,-k]]:[],k&&restore?[[l,k]]:[])};
  const drain=(q,l,k=1,g=[])=>{need(i+4<=last&&same(fibres.get(q),[i,i+2]),"drain fibre");to(q,q,[[l,-k],...g]);drains++;return pair(q)};
  const move=(q,l,t,k=1,g=1)=>drain(q,l,k,[[t,g]]);
  const copy=(q,l,t)=>move(drain(q,l,1,[[work,1],[t,1]]),work,l);
  const scale=(q,l,b)=>move(move(q,l,work,1,b),work,l);
  const push=(q,l,b)=>move(scale(q,stack,b),l,stack);
  const pop=(q,l,d,b)=>move(move(move(q,l,work,b),l,d),work,l);
  const generationPush=q=>{const loop=pair(scale(q,rank,3));let bit=guard(loop,cur,1,true),done=guard(loop,cur,0);need(fibres.get(loop).length===2,"push dispatch");bit=pop(bit,cur,digit,2);bit=scale(bit,rank,3);bit=pair(bit,[[rank,1]]);to(move(bit,digit,rank),loop);return pair(copy(done,nextGen,cur),[[nextGen,1]])};
  const generationPop=q=>{const loop=pair(drain(q,cur)),dispatch=pop(loop,rank,digit,3),one=guard(dispatch,digit,2),zero=guard(dispatch,digit,1),done=guard(dispatch,digit,0);need(fibres.get(dispatch).length===3,"pop dispatch");to(scale(one,cur,2),loop,[[cur,1]]);to(scale(zero,cur,2),loop);return done};
  return {pair,to,guard,drain,move,copy,scale,push,pop,generationPush,generationPop,finish:()=>{need(i===last,"region end");regions++}};
 }
 let z=reader(m.shared),q=m.restore;
 if(C>1)q=z.pop(q,stack,site,C);
 for(let j=regs;j-->0;)q=z.pop(q,stack,j,B);
 need(q===m.dispatch&&fibres.get(q).length===m.sites.length+1,"site dispatch");
 const invalid=z.guard(q,site,m.sites.length);need(!fibres.has(invalid),"invalid site terminal");
 for(let k=m.sites.length;k-->0;){const s=m.sites[k];let b=z.guard(q,site,k);for(let j=s.owned;j-->0;){b=z.drain(b,memBase+j);b=z.pop(b,stack,memBase+j,B)}b=z.drain(b,s.dst);z.to(z.move(b,arg,s.dst),s.resume)}
 z.finish();
 for(let k=0;k<m.sites.length;k++){const s=m.sites[k];z=reader(s.range);q=z.copy(z.pair(s.pc),s.arg,arg);if(epochs)q=z.generationPush(q);for(let j=0;j<s.owned;j++)q=z.push(q,memBase+j,B);for(let j=0;j<regs;j++)q=z.push(q,j,B);if(C>1)q=z.scale(q,stack,C);q=z.pair(q,k?[[stack,k]]:[]);z.to(z.move(q,arg,0),s.entry);z.finish()}
 for(const s of m.returns){z=reader(s.range);q=z.guard(s.pc,stack,3,true);need(z.guard(s.pc,stack,0)===s.trap,"return trap");q=z.move(q,s.arg,arg);if(epochs)q=z.generationPop(q);for(let j=0;j<regs;j++)q=z.drain(q,j);z.to(q,m.restore);z.finish()}
 for(const s of m.halts){z=reader(s.range);need(z.guard(s.pc,stack,3,true)===s.trap,"halt trap");z.finish()}
 return {pairs,drains,guards,regions};
}
function checkContinuationRegionMutations(){
 const f=generationEmitterFixture(),rows=f.rows;
 const m={stack:6,work:7,arg:8,site:9,cur:10,nextGen:11,rank:12,digit:13,B:256,C:1,regs:1,memBase:1,epochs:true,shared:[8,34],restore:rows[8].q,dispatch:rows[20].q,sites:[{pc:0,arg:0,dst:0,owned:0,entry:3,resume:4,range:[34,116]}],returns:[{pc:2,arg:0,trap:f.retTrap,range:[118,176]}],halts:[{pc:1,trap:f.haltTrap,range:[116,118]}]};
 const accepted=verifyContinuationRegions(rows,m);
 let rejected=0;
 // Each original row in every continuation region is checked, not
 // merely the rows exercised by one generation or one site.
 for(let i=8;i<rows.length;i++){
  const mutated=rows.map((r,j)=>j===i?{...r,d:[...r.d,[2,1]]}:r);
  try{verifyContinuationRegions(mutated,m)}catch(e){rejected++;continue}
  throw Error("undetected original row effect "+i);
 }
 for(const wrong of [{...m,sites:[{...m.sites[0],owned:1}]},{...m,sites:[{...m.sites[0],resume:3}]},{...m,epochs:false},{...m,dispatch:m.restore}]){
  try{verifyContinuationRegions(rows,wrong)}catch(e){rejected++;continue}throw Error("undetected descriptor");
 }
 return {...accepted,rejected,scope:"rooted source-inspected table and complete region mutations; independent JS, not native"};
}
if(typeof module!=="undefined")module.exports={check,checkDrain,checkComposition,checkFirstBoundaryStages,checkAmbientWiring,checkNumericGraphFixture,checkGraphCompletion,checkIndexedSourceMacro,checkWideOwnedEpochStages,checkWideAliasedExact,checkGenerationCanonical,checkGenerationEmitter,checkWidePhiClock,checkWholeRootedContinuation,checkUniformNumericDrain,checkVariableWidthStack,checkOrdinarySourceClock,checkExtractedCertificates,checkInstructionPathWeld,checkWholeIndexedExtents,checkContinuationRegionMutations};
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify({...check(),generatedDrain:checkDrain(),composition:checkComposition(),firstBoundary:checkFirstBoundaryStages(),ambientWiring:checkAmbientWiring(),numericGraph:checkNumericGraphFixture(),graphCompletion:checkGraphCompletion(),indexedSource:checkIndexedSourceMacro(),ownedEpoch:checkWideOwnedEpochStages(),wideAliased:checkWideAliasedExact(),generationCanonical:checkGenerationCanonical(),generationEmitter:checkGenerationEmitter(),widePhiClock:checkWidePhiClock(),wholeRooted:checkWholeRootedContinuation(),uniformDrain:checkUniformNumericDrain(),variableStack:checkVariableWidthStack(),ordinaryClock:checkOrdinarySourceClock(),extractedCertificates:checkExtractedCertificates(),instructionPathWeld:checkInstructionPathWeld(),wholeIndexedExtents:checkWholeIndexedExtents(),continuationRegions:checkContinuationRegionMutations()}));
