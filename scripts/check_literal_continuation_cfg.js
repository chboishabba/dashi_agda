// Independent BigInt referee for finite typed continuation rule generation.
// Not native C++ execution or kernel proof. Each row here has a staged
// positive rule and a lower-priority fallback; wide steps retain ordinals.
function check(){
 const need=(b,m)=>{if(!b)throw Error(m)};
 const eq=(a,b)=>a.pc===b.pc&&a.v.length===b.v.length&&a.v.every((v,i)=>v===b.v[i]);
 const rules=[];let controls=14;
 const R=0,M=3,wrap=4,effect=5,temp=6,copy=7,phi=8,stack=10,work=11,arg=12,site=13;
 const fresh=()=>controls++;
 function pair(q,t,d=[],e=[]){const m=fresh();rules.push({q,t:m,d},{q:m,t,d:e})}
 function drain(q,l,take=1,products=[]){const n=fresh();pair(q,q,[[l,-take],...products]);pair(q,n);return n}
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
 return {seeds:7,rules:rules.length,controls,lanes:14,macros,calls,returns,segments,points,refused,wide,faults,maxClockBits:max.toString(2).length,totalClockBits:total.toString(2).length,scope:"independent BigInt rule-table referee; not exact C++ compiler output or literal integer execution"};
}
if(typeof module!=="undefined")module.exports={check};
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(check()));
