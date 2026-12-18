// Literal finite-state patch for the SearchCode output convention.
// JS reference of CodedFiniteStandardTM/standardNext, not kernel transport.
const ck=(v,m)=>{if(!v)throw Error(m||'finite patch')};
const seq=n=>Array.from({length:n},(_,i)=>i);
function check(P){
 ck(Number.isSafeInteger(P.stateCount)&&P.stateCount>0&&Number.isSafeInteger(P.symbolCount)&&P.symbolCount>=3);
 ck([P.blank,P.zeroBit,P.oneBit].every(a=>Number.isInteger(a)&&a>=0&&a<P.symbolCount)&&new Set([P.blank,P.zeroBit,P.oneBit]).size===3);
 ck([P.initialState,P.acceptingState].every(q=>Number.isInteger(q)&&q>=0&&q<P.stateCount));
 let D=new Map();
 for(let r of P.rules){
  ck(r.length===5&&r.every(Number.isInteger));let [q,a,z,b,d]=r;
  ck(q>=0&&q<P.stateCount&&z>=0&&z<P.stateCount&&a>=0&&a<P.symbolCount&&b>=0&&b<P.symbolCount&&[-1,0,1].includes(d));
  const k=q+','+a;ck(!D.has(k),'dispatch not unique');D.set(k,[z,b,d]);
 }
 return D
}
function patch(P,L,entries){
 const resident=check(P);ck(Number.isSafeInteger(L)&&L>=0);
 const table=new Map();
 for(let [w,v] of entries){ck(typeof w==='string'&&typeof v==='string'&&/^[01]*$/.test(w)&&/^[01]*$/.test(v)&&w.length<L&&!table.has(w));table.set(w,v)}
 let stateCount=P.stateCount,rules=P.rules.map(r=>[...r]);const fresh=()=>stateCount++;
 const accept=fresh(),prefix=new Map([['',fresh()]]),rewinds=new Map(),writers=new Map();
 for(let w of table.keys())for(let i=1;i<=w.length;i++){let u=w.slice(0,i);if(!prefix.has(u))prefix.set(u,fresh())}
 function add(q,a,z,b,d){rules.push([q,a,z,b,d])}
 function all(q,fn){for(let a of seq(P.symbolCount)){let [z,b,d]=fn(a);add(q,a,z,b,d)}}
 // Only quiescent old accepting keys get an identity link.
 for(let a of seq(P.symbolCount))if(!resident.has(P.acceptingState+','+a))add(P.acceptingState,a,accept,a,0);
 function rewind(d,target){
  const key=d+','+target;if(rewinds.has(key))return rewinds.get(key);
  let q=fresh();rewinds.set(key,q);if(d===0)all(q,a=>[target,a,0]);
  else {let z=rewind(d-1,target);all(q,a=>[z,a,-1])}
  return q
 }
 function writer(v){
  if(writers.has(v))return writers.get(v);
  const qs=seq(v.length+1).map(fresh);writers.set(v,qs[0]);
  for(let i=0;i<v.length;i++)all(qs[i],a=>[qs[i+1],v[i]==='1'?P.oneBit:P.zeroBit,1]);
  const back=rewind(v.length,accept);all(qs[v.length],a=>[back,P.blank,0]);
  return qs[0]
 }
 for(let [u,q] of prefix){
  const fallback=rewind(u.length,P.initialState);
  for(let a of seq(P.symbolCount)){
   if(a===P.blank&&table.has(u)){add(q,a,rewind(u.length,writer(table.get(u))),a,0);continue}
   const b=a===P.zeroBit?'0':a===P.oneBit?'1':null;
   if(b!==null&&prefix.has(u+b)){add(q,a,prefix.get(u+b),a,1);continue}
   add(q,a,fallback,a,0)
  }
 }
 const result={...P,stateCount,initialState:prefix.get(''),acceptingState:accept,rules};
 check(result);
 const W=Math.max(0,...[...table.values()].map(v=>v.length));
 return {code:result,overhead:2*L+2*W+8}
}
function run(P,w,T){
 const D=check(P),tape=new Map([...w].map((b,i)=>[i,b==='1'?P.oneBit:P.zeroBit]));
 let q=P.initialState,h=0,t=0,read=i=>tape.get(i)??P.blank;
 while(true){
  const z=D.get(q+','+read(h));
  if(!z){let out=null;if(q===P.acceptingState){out='';for(let i=h;;i++){let a=read(i);if(a===P.blank)break;if(a!==P.zeroBit&&a!==P.oneBit){out=null;break}out+=a===P.oneBit?'1':'0'}}return {t,out,halt:true}}
  if(t===T)return {t,out:null,halt:false};
  const [r,b,d]=z;tape.set(h,b);q=r;h+=d;t++;
 }
}
function campaign(){
 let seed=3411,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 const words=n=>seq(1<<n).map(x=>n?x.toString(2).padStart(n,'0'):'');
 let checks=0,overwrites=0,preserved=0,timeouts=0,maxStates=0;
 for(let j=0;j<120;j++){
  const P={stateCount:4,symbolCount:4,blank:2,zeroBit:0,oneBit:1,initialState:0,acceptingState:1,rules:[]};
  for(let q of seq(4))for(let a of seq(4))if(rnd(4)!==0)P.rules.push([q,a,rnd(4),rnd(4),rnd(3)-1]);
  const L=1+rnd(5),E=[];
  for(let n=0;n<L;n++)for(let w of words(n))if(rnd(3)===0){const v=words(rnd(7));E.push([w,v[rnd(v.length)]])}
  const Q=patch(P,L,E),D=new Map(E);maxStates=Math.max(maxStates,Q.code.stateCount);
  for(let n=0;n<=6;n++)for(let w of words(n)){
   const x=run(P,w,40),y=run(Q.code,w,40+Q.overhead);
   if(D.has(w)){ck(y.halt&&y.out===D.get(w)&&y.t<=Q.overhead,'patched ABI');overwrites++}
   else if(x.halt){ck(y.halt&&y.out===x.out&&y.t<=x.t+Q.overhead,'fallback ABI');preserved++}
   else timeouts++;
   checks++
  }
 }
 const P={stateCount:2,symbolCount:3,blank:2,zeroBit:0,oneBit:1,initialState:0,acceptingState:1,rules:[[0,0,1,0,0],[1,0,1,1,0]]};
 const Q=patch(P,2,[['0','101'],['','']]);ck(run(Q.code,'0',100).out==='101'&&run(Q.code,'',100).out==='');
 ck(Q.code.rules.some(r=>r.join(',')==='1,0,1,1,0'),'resident accepting key overwritten');
 ck(run(Q.code,'00',100).out===run(P,'00',100).out,'quiescent original link');
 return {checks,overwrites,preserved,timeouts,maxStates,explicitFreshLink:true}
}

 // Section44 native patchOneMachine's numeric phase layout. Compile
 // every finite key; no host callback remains in the returned code.
function patchOne(P,w,v){
 let D=check(P);ck(/^[01]*$/.test(w)&&/^[01]*$/.test(v));
 let L=w.length,W=v.length,old=P.stateCount,C=1,F=C+L+1,H=F+L+1,U=H+L+1,B=U+W+1,E=B+W+1;
 let accept=old,stateCount=old+E;
 const enc=b=>b==='1'?P.oneBit:P.zeroBit;
 function rule(q,a){
  if(q<old){let r=D.get(q+','+a);return r??(q===P.acceptingState?[accept,a,0]:null)}
  let j=q-old;
  const jump=(k,b,d)=>{ck(k>=0&&k<E,'static native jump');return [old+k,b,d]};
  if(j===0)return null;
  if(j<F){let i=j-C;return i===L?jump((a===P.blank?H:F)+i,a,0):a===enc(w[i])?jump(C+i+1,a,1):jump(F+i,a,0)}
  if(j<H){let i=j-F;return i?jump(F+i-1,a,-1):[P.initialState,a,0]}
  if(j<U){let i=j-H;return i?jump(H+i-1,a,-1):jump(U,a,0)}
  if(j<B){let i=j-U;return i===W?jump(B+W,P.blank,0):jump(U+i+1,enc(v[i]),1)}
  let i=j-B;return i?jump(B+i-1,a,-1):[accept,a,0]
 }
 let rules=[];for(let q of seq(stateCount))for(let a of seq(P.symbolCount)){let r=rule(q,a);if(r)rules.push([q,a,...r])}
 let code={...P,stateCount,initialState:old+C,acceptingState:accept,rules};check(code);
 return {code,overhead:2*L+2*W+5}
}
function patchFinite(P,E){
 let code=P,overhead=0;for(let i=E.length-1;i>=0;i--){let q=patchOne(code,...E[i]);code=q.code;overhead+=q.overhead}
 return {code,overhead}
}
function nativeLayoutCampaign(){
 let seed=4401,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/2**32*n)},checks=0,hits=0,fallbacks=0,timeouts=0,late=0,peak=0,maxExtra=0;
 const words=n=>seq(1<<n).map(i=>n?i.toString(2).padStart(n,'0'):'');
 for(let j=0;j<90;j++){
  const P={stateCount:4,symbolCount:4,blank:2,zeroBit:0,oneBit:1,initialState:0,acceptingState:1,rules:[]};
  for(let q of seq(4))for(let a of seq(4))if(rnd(4)!==0)P.rules.push([q,a,rnd(4),rnd(4),rnd(3)-1]);
  let E=[];for(let n=0;n<4;n++)for(let w of words(n))if(rnd(4)===0){let v=words(rnd(7));E.push([w,v[rnd(v.length)]])}
  let Q=patchFinite(P,E),D=new Map(E);peak=Math.max(peak,Q.code.stateCount);
  for(let n=0;n<=6;n++)for(let w of words(n)){
   let x=run(P,w,40),y=run(Q.code,w,40+Q.overhead);
   if(D.has(w)){ck(y.halt&&y.out===D.get(w)&&y.t<=Q.overhead,'native exception');hits++}
   else if(x.halt){ck(y.halt&&y.out===x.out&&y.t>=x.t&&y.t<=x.t+Q.overhead,'native resident');fallbacks++;maxExtra=Math.max(maxExtra,y.t-x.t)}
   else {timeouts++;if(y.halt){let z=run(P,w,40+Q.overhead);ck(z.halt&&z.out===y.out&&y.t>=z.t&&y.t<=z.t+Q.overhead,'later actual halt');late++}}
   checks++
  }
 }
 return {checks,hits,fallbacks,timeouts,late,peak,maxExtra}
}


 // §48 independent phase receipt over the literal numeric patchOne.
 // Stop at the actual resident initial control on mismatch, rather
 // than merely checking equality of final outcomes.
 function phaseReceipt(P,w,v,input){
  let Q=patchOne(P,w,v).code,D=check(Q),tape=new Map([...input].map((b,i)=>[i,b==='1'?P.oneBit:P.zeroBit])),initial=new Map(tape),h=0,q=Q.initialState,t=0,L=w.length,W=v.length,old=P.stateCount;
  const C=old+1,F=C+L+1,H=F+L+1,U=H+L+1,B=U+W+1,read=i=>tape.get(i)??P.blank;
  function step(){let z=D.get(q+','+read(h));ck(z,'live patch phase');let [r,b,d]=z;tape.set(h,b);q=r;h+=d;t++}
  function same(){let keys=new Set([...tape.keys(),...initial.keys()]);return [...keys].every(i=>read(i)===(initial.get(i)??P.blank))}
  let i=0;while(i<L&&i<input.length&&w[i]===input[i]){ck(q===C+i&&h===i&&same(),'exact scan prefix');step();i++}
  ck(q===C+i&&h===i&&t===i&&same(),'exact compare endpoint');step();
  let hit=w===input;ck(q===(hit?H:F)+i&&h===i&&same(),'actual scan branch');
  for(let j=i;j>0;j--){ck(q===(hit?H:F)+j&&h===j&&same(),'rewind phase');step()}
  ck(h===0&&same(),'restored physical input');step();
  if(!hit){ck(q===P.initialState&&h===0&&same()&&t===2*i+2,'actual fallback reset receipt');return {hit,steps:t,compared:i}}
  ck(q===U&&h===0&&t===2*L+2,'writer entry');
  for(let j=0;j<W;j++){ck(q===U+j&&h===j,'writer phase');for(let k=0;k<j;k++)ck(read(k)===(v[k]==='1'?P.oneBit:P.zeroBit),'written prefix');step()}
  ck(q===U+W&&h===W);step();ck(q===B+W&&read(W)===P.blank,'literal delimiter');
  for(let j=W;j>0;j--){ck(q===B+j&&h===j);step()}step();
  ck(h===0&&q===Q.acceptingState&&!D.has(q+','+read(h))&&t===2*L+2*W+4,'actual hit count and quiescence');
  for(let k=0;k<W;k++)ck(read(k)===(v[k]==='1'?P.oneBit:P.zeroBit),'final output');
  ck(read(W)===P.blank);for(let k=W+1;k<input.length;k++)ck(read(k)===initial.get(k),'stale suffix untouched');
  return {hit,steps:t,compared:i}
 }
 function phaseCampaign(){
  let P={stateCount:3,symbolCount:5,blank:3,zeroBit:2,oneBit:4,initialState:1,acceptingState:2,rules:[[1,2,2,4,0],[1,4,2,2,0]]};
  let words=n=>seq(1<<n).map(x=>n?x.toString(2).padStart(n,'0'):''),A=seq(6).flatMap(words),B=seq(4).flatMap(words),hits=0,misses=0,steps=0;
  for(let w of A)for(let v of B)for(let input of A){let q=phaseReceipt(P,w,v,input);hits+=Number(q.hit);misses+=Number(!q.hit);steps+=q.steps}
  return {hits,misses,steps}
 }

module.exports={phaseReceipt,phaseCampaign,patch,run,campaign,patchOne,patchFinite,nativeLayoutCampaign};
if(require.main===module)console.log(JSON.stringify(process.argv[2]==='--phases'?phaseCampaign():process.argv[2]==='--native-layout'?nativeLayoutCampaign():campaign()));
