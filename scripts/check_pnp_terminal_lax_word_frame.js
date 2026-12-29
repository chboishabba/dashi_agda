'use strict';
// Section 63: exact Lax CNF word -> existing DASHI ordered source frame.
// Donor: Edouard Bonnet, cook-levin 905f2da2698d5b38002676f74632aa716e731389,
// concepts/Lax429075/Encoding.lean (unary zero-based indices, sign last).
// Recipient: check_pnp_terminal_archive_compiler.js, cookCNFLocal,
// originalCookFoldBits, canonicalStandardCall. No host parsing in the local machine.
const {originalCookFoldBits,canonicalStandardCall}=require('./check_pnp_terminal_archive_compiler.js');
function ck(x,m){if(!x)throw Error(m)}
function laxFrameLocal(){
 const data=['_','B','E','0','1','Z','C','+','-','u','v','mB','m0','m1','L'];
 const entry='setup';
 function rule(q,s){
  const go=(q,w=s,d=0)=>[q,w,d],bad=()=>go('reject');
  const emit=(v,n)=>go('out:'+v+':'+n,'m'+s,1);
  if(q.startsWith('out:')){
   const [,v,n]=q.split(':');
   return s==='Z'?go('new:'+n,v,1):s==='_'?bad():go(q,s,1);
  }
  if(q.startsWith('new:'))return s==='_'?go('back:'+q.slice(4),'Z',-1):bad();
  if(q.startsWith('back:'))return ['mB','m0','m1'].includes(s)?go(q.slice(5),s.slice(1)):s==='_'?bad():go(q,s,-1);
  switch(q){
   case 'setup':return s==='E'?go('initZ',s,1):['B','0','1'].includes(s)?go(q,s,1):bad();
   case 'initZ':return s==='_'?go('home','Z',-1):bad();
   case 'home':return s==='B'?emit('B','nextOuter'):s==='_'?bad():go(q,s,-1);
   case 'nextOuter':return go('outer',s,1);
   case 'outer':return s==='1'?emit('C','nextClause'):s==='0'?emit('E','checkEnd'):bad();
   case 'nextClause':return go('clause',s,1);
   case 'clause':return s==='0'?go('outer',s,1):s==='1'?go('lookUnary','L',1):bad();
   case 'lookUnary':return s==='1'?go(q,s,1):s==='0'?go('lookSign',s,1):bad();
   case 'lookSign':return s==='0'||s==='1'?go('returnSign:'+s,s,-1):bad();
   case 'returnSign:0':case 'returnSign:1':
    return s==='L'?go(q.endsWith('1')?'emitPlus':'emitMinus','1'):s==='_'?bad():go(q,s,-1);
   case 'emitPlus':return emit('+','nextUnary');
   case 'emitMinus':return emit('-','nextUnary');
   case 'nextUnary':return go('unary',s,1);
   case 'unary':return s==='1'?emit('u','nextUnary'):s==='0'?emit('v','skipSign'):bad();
   case 'skipSign':return go('sign',s,1);
   case 'sign':return s==='0'||s==='1'?go('clause',s,1):bad();
   case 'checkEnd':return go('end',s,1);
   case 'end':return s==='E'?go('outputHome',s,1):bad();
   case 'outputHome':return s==='B'?go('clearCursor',s,1):bad();
   case 'clearCursor':return s==='Z'?go('returnOutput','_',-1):s==='_'?bad():go(q,s,1);
   case 'returnOutput':return s==='B'?go('done'):s==='_'?bad():go(q,s,-1);
   default:return bad();
  }
 }
 const states=[entry],seen=new Set(states),rules=new Map();
 for(let i=0;i<states.length;i++)for(const s of data){
  const z=rule(states[i],s);
  if(!['done','reject'].includes(z[0])&&!seen.has(z[0])){seen.add(z[0]);states.push(z[0])}
  rules.set(states[i]+'|'+s,z);
 }
 return {entry,states,data,delta:(q,s)=>rules.get(q+'|'+s)};
}
// Independent donor encoder, signed nonzero host integers stand for
// zero-based natural index abs(l)-1. No sorting or deduplication.
function donorWord(F){
 const w=[];for(const C of F){w.push(1);for(const l of C){w.push(1);
  for(let i=1;i<Math.abs(l);i++)w.push(1);w.push(0,l>0?1:0);
 }w.push(0)}w.push(0);return w;
}
function decodeReference(w){
 let i=0;const read=()=>{if(i>=w.length)throw Error('short');return w[i++]};
 try{const F=[];while(read()){const C=[];while(read()){
  let n=0;while(read())n++;C.push((read()?1:-1)*(n+1));
 }F.push(C)}return i===w.length?F:null}catch{return null}
}
function frameReference(F){const s=['B'];for(const C of F){s.push('C');for(const l of C){
 s.push(l>0?'+':'-');for(let j=1;j<Math.abs(l);j++)s.push('u');s.push('v');
 }}s.push('E');return s}
function runFrame(P,w){
 const t=new Map(['B',...w.map(String),'E'].map((s,i)=>[i,s]));
 let h=0,q=P.entry,steps=0,extent=0;
 const cap=40*(w.length+4)**2;
 while(q!=='done'&&q!=='reject'){
  ck(h>=0&&steps<cap,'local frame bound');
  const z=P.delta(q,t.get(h)??'_');ck(z,'transition');q=z[0];t.set(h,z[1]);h+=z[2];steps++;extent=Math.max(extent,h);
 }
 if(q==='reject')return {q,steps};
 const home=w.length+2;ck(h===home,'output head');
 ck(t.get(0)==='B'&&t.get(w.length+1)==='E'&&w.every((v,i)=>t.get(i+1)===String(v)),'donor retained');
 const frame=[];for(let i=home;(t.get(i)??'_')!=='_';i++){ck(i<=extent,'output delimiter');frame.push(t.get(i))}
 ck(frame.at(-1)==='E'&&t.get(home+frame.length)==='_','local cursor cleared');
 return {q,steps,extent,home,frame,t};
}
function campaign(){
 const P=laxFrameLocal();let valid=0,invalid=0,comparedBits=0,maxSteps=0,composed=0;
 const rows=[];
 function check(w){
  const F=decodeReference(w),r=runFrame(P,w);maxSteps=Math.max(maxSteps,r.steps);
  ck((F!==null)===(r.q==='done'),'accept exact grammar');
  if(F===null){invalid++;return}
  valid++;ck(JSON.stringify(r.frame)===JSON.stringify(frameReference(F)),'exact ordered frame');
  const bits=originalCookFoldBits(F),neg=F.flat().filter(l=>l<0).length;
  ck(bits.length===3*(w.length+neg)&&bits.length<=4*w.length,'exact length');
  comparedBits+=bits.length;return r;
 }
 for(let n=0;n<=12;n++)for(let j=0;j<2**n;j++)check(Array.from({length:n},(_,i)=>(j>>i)&1));
 let seed=63197;const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n;
 for(let j=0;j<256;j++){const F=Array.from({length:rnd(7)},()=>Array.from({length:rnd(5)},()=> (rnd(2)?1:-1)*(1+rnd(9))));check(donorWord(F))}
 for(let n of [8,16,32,64]){const w=donorWord(Array.from({length:n},(_,i)=>[i+1,-(i+1),1]));const r=check(w);rows.push({n,donorBits:w.length,frameCells:r.frame.length,steps:r.steps})}
 // Execute existing physical pipeline directly at translated frame's
 // output head. Fixed test machines are controls, not SAT deciders.
 for(let j=0;j<24;j++){
  const F=Array.from({length:rnd(4)},()=>Array.from({length:rnd(3)},()=> (rnd(2)?1:-1)*(1+rnd(4))));
  const w=donorWord(F),r=runFrame(P,w),bits=originalCookFoldBits(F);
  const table=Array.from({length:3},()=>Array.from({length:3},()=>rnd(5)?[rnd(3),rnd(3),rnd(3)-1]:null));
  const M={states:3,alphabet:3,zero:0,one:1,blank:2,initial:rnd(3),accept:rnd(3),step:(q,s)=>table[q][s]};
  const c=1,d=j%2,Q=canonicalStandardCall(M,c,d),T=c*(bits.length+1)**d;
  let h=r.home,q=Q.entry,t=0;
  while(!q.startsWith('done')){ck(h>=r.home&&t++<10000000,'composed local call');const z=Q.delta(q,r.t.get(h)??'_');ck(z,'pipeline transition');q=z[0];r.t.set(h,z[1]);h+=z[2]}
  let st=M.initial,pos=0,complete=true;const tape=new Map(bits.map((v,i)=>[i,v]));
  for(let k=0;k<T;k++){const z=table[st][tape.get(pos)??2];if(!z){complete=false;break}st=z[0];tape.set(pos,z[1]);pos+=z[2]}
  ck(q===(!complete?'doneI':st===M.accept?'doneA':'doneN'),'literal clock outcome');
  ck(w.every((v,i)=>r.t.get(i+1)===String(v)),'donor retained through actual call');
  const start=r.home+r.frame.length-1;ck(bits.every((v,i)=>r.t.get(start+1+i)==='I'+v),'actual canonical bits');
  composed++;
 }
 return {valid,invalid,comparedBits,composed,states:P.states.length,alphabet:P.data.length,maxSteps,rows};
}
module.exports={laxFrameLocal,runFrame,donorWord,campaign};
if(require.main===module)console.log(JSON.stringify(campaign()));
