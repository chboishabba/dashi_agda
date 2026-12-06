'use strict';
// Section 65: literal fixed finite transition table, original PEqualNP bitword -> original B C +/- u* v E frame.
// Reuses Section 64 first-occurrence compact numbering and Section 62 physical canonical Cook encoder.
// Original source bits are recoverable from the annotated input; prepared input boundaries are explicit.
// No SAT oracle, no host dictionary in the physical execution, no general verifier compiler claim.
function sparseFrameMachine(){
 const ck=(x,m)=>{if(!x)throw Error(m)};
 const bits=[0,1],tags=['B','E','_','0','1','t0','t1','v','C0','C1','Z','oB','oC','o+','o-','ou','ov','oE'];
 for(const b of bits){for(let flags=0;flags<16;flags++)tags.push('S'+b+':'+flags);for(let m=0;m<2;m++)tags.push('D'+b+':'+m)}
 const alphabet=new Set(tags);
 const sign=s=>/^S[01]:/.test(s),digit=s=>/^D[01]:/.test(s);
 const flags=s=>Number(s.split(':')[1]),sf=(s,f)=>s.split(':')[0]+':'+f;
 const R=1,P=2,A=4,C=8;
 const go=(q,s,d=0)=>[q,s,d],bad=s=>go('reject',s);
 function local(q,s){
  const [op,...p]=q.split('/');
  const next=(u,d=0)=>go(u,s,d);
  const home=u=>next('home/'+u,-1);
  const emit=(v,u)=>next('append/'+v+'/'+u,1);
  const has=f=>sign(s)&&(flags(s)&f)!==0;
  switch(op){
   case 'start':return s==='B'?next('parse/0/0',1):bad(s);
   case 'parse':{
    const [a,o]=p.map(Number);
    if(s==='E')return a===0&&o===0?next('outInit',1):bad(s);
    return s==='0'||s==='1'?next('second/'+a+'/'+o+'/'+s,1):bad(s)
   }
   case 'second':{
    const [a,o,b]=p.map(Number);if(s!=='0'&&s!=='1')return bad(s);
    const v=Number(s);let t,aa,oo;
    if(b===1){t=(a===0?'S':'D')+v+':0';aa=a===0?1:v===0?2:3;oo=1}
    else if(v===1){if(a!==1&&a!==3)return bad(s);t='v';aa=0;oo=1}
    else {if(a!==0)return bad(s);t='C0';aa=0;oo=0}
    return go('annotate/'+t+'/'+aa+'/'+oo,'t'+v,-1)
   }
   case 'annotate':return go('skip/'+p[1]+'/'+p[2],p[0],1);
   case 'skip':return next('parse/'+p.join('/'),1);
   case 'outInit':return s==='_'?go('append/B/mainNew','Z',0):bad(s);
   case 'home':return s==='B'?next(p[0],1):next(q,-1);
   case 'append':return s==='Z'?go('putZ/'+p[1],'o'+p[0],1):next(q,1);
   case 'putZ':return s==='_'?go('home/'+p[0],'Z',-1):bad(s);
   case 'mainNew':case 'mainOld':
    if(s==='E')return emit('E','halt');
    if(sign(s)&&!has(P))return go(op==='mainNew'?'append/C/current':'home/current',sf(s,flags(s)|A),op==='mainNew'?1:-1);
    if(s==='C0')return go(op==='mainNew'?'append/C/afterClause':'home/mainNew','C1',op==='mainNew'?1:-1);
    return next(q,1);
   case 'afterClause':return s==='E'?emit('E','halt'):next('mainNew');
   case 'halt':return next('done');
   case 'current':
    if(has(A))return emit(s[1]==='1'?'+':'-','findRep');
    return next(q,1);
   case 'findRep':
    if(has(A))return go('home/finishNew',s,-1);
    if(has(R))return go('home/candidate',sf(s,flags(s)|C),-1);
    return next(q,1);
   case 'candidate':return has(C)?next('candDigit',1):next(q,1);
   case 'candDigit':
    if(s==='v')return home('currentDigitE');
    if(digit(s)&&flags(s)===0)return go('home/currentDigit'+s[1],sf(s,1),-1);
    return next(q,1);
   case 'currentDigit0':case 'currentDigit1':case 'currentDigitE':
    return has(A)?next('cmp'+op.at(-1),1):next(q,1);
   case 'cmp0':case 'cmp1':case 'cmpE':
    if(s==='v')return home(op==='cmpE'?'clearMatch':'clearMiss');
    if(digit(s)&&flags(s)===0)return go(op.at(-1)===s[1]?'home/candidate':'home/clearMiss',sf(s,1),-1);
    return next(q,1);
   case 'clearMatch':case 'clearMiss':
    if(s==='E')return op==='clearMatch'?home('finishOld'):emit('u','advance');
    if(digit(s))return go(q,sf(s,0),1);
    if(op==='clearMatch'&&has(C))return go(q,sf(s,flags(s)&~C),1);
    return next(q,1);
   case 'advance':
    if(has(C))return go('findRep',sf(s,flags(s)&~C),1);
    return next(q,1);
   case 'finishNew':case 'finishOld':
    if(has(A))return go('append/v/mainOld',sf(s,P|(op==='finishNew'?R:0)),1);
    return next(q,1);
   default:return bad(s);
  }
 }
 // Actual finite transition table, compiled once without knowing any input.
 const states=['start'],ids=new Set(states),rules=new Map();
 for(let i=0;i<states.length;i++)for(const s of tags){
  const z=local(states[i],s);
  ck(alphabet.has(z[1])&&[-1,0,1].includes(z[2]),'finite rule');
  if(z[0]!=='done'&&z[0]!=='reject'&&!ids.has(z[0])){ids.add(z[0]);states.push(z[0])}
  rules.set(states[i]+'|'+s,z);
 }
 return {states,tags,rules};
}

function runSparse(P,w,cap=100000000){
 const tape=new Map([[0,'B'],...w.map((b,i)=>[i+1,String(b)]),[w.length+1,'E']]);
 let q='start',h=0,steps=0,extent=0;
 while(q!=='done'&&q!=='reject'&&steps<cap){
  if(h<0)throw Error('left frame escape '+q);
  const z=P.rules.get(q+'|'+(tape.get(h)??'_'));if(!z)throw Error('missing transition');
  tape.set(h,z[1]);q=z[0];h+=z[2];steps++;extent=Math.max(extent,h)
 }
 const frame=[],original=[];
 if(q==='done'){
  for(let i=1;i<=w.length;i++){
   const s=tape.get(i);
   original.push(s.startsWith('t')?Number(s[1]):s.startsWith('S')||s.startsWith('D')?1:0)
  }
  for(let i=w.length+2;i<=extent;i++){
   const s=tape.get(i);if(s==='Z')break;if(!s?.startsWith('o'))throw Error('output gap');frame.push(s.slice(1))
  }
 }
 return {q,steps,extent,frame,original}
}

function sparseCampaign(compact,encode){
 const P=sparseFrameMachine();let valid=0,invalid=0,maxSteps=0,maxExtent=0,sourceBits=0,outputCells=0;
 const ck=(x,m)=>{if(!x)throw Error(m)};
 function check(w){
  const ref=compact(w),r=runSparse(P,w);
  if(!ref){ck(r.q==='reject','invalid '+w.join('')+' '+r.q);invalid++;return}
  ck(r.q==='done','valid '+w.join('')+' '+r.q);
  const frame=['B'];for(const c of ref.out){frame.push('C');for(const l of c)frame.push(l>0?'+':'-',...Array(Math.abs(l)-1).fill('u'),'v')}frame.push('E');
  ck(JSON.stringify(frame)===JSON.stringify(r.frame),'frame '+JSON.stringify({w,frame,actual:r.frame}));
  ck(JSON.stringify(w)===JSON.stringify(r.original),'source bits retained');
  ck(r.extent<=w.length+frame.length+2,'physical extent');
  ck(r.steps<=100*(w.length+1)**5,'conservative work envelope control');
  valid++;sourceBits+=w.length;outputCells+=frame.length;maxSteps=Math.max(maxSteps,r.steps);maxExtent=Math.max(maxExtent,r.extent)
 }
 for(let n=0;n<=12;n++)for(let j=0;j<2**n;j++)check(Array.from({length:n},(_,i)=>j>>i&1));
 let seed=65001;const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n;
 for(let t=0;t<80;t++){
  const names=Array.from({length:1+rnd(6)},(_,j)=>Array.from({length:t<40?rnd(12):64+j},(_,i)=>rnd(2)));
  for(const x of names)if(x.length)x[x.length-1]=1;
  const F=Array.from({length:rnd(5)},()=>Array.from({length:rnd(5)},()=>({sign:rnd(2),digits:names[rnd(names.length)]})));
  check(encode(F))
 }
 return {valid,invalid,sourceBits,outputCells,maxSteps,maxExtent,states:P.states.length,symbols:P.tags.length,rules:P.rules.size}
}
module.exports={sparseFrameMachine,runSparse,sparseCampaign};
if(require.main===module){const {compact,encode}=require('./check_pnp_terminal_pequalnp_sparse_word.js');console.log(JSON.stringify(sparseCampaign(compact,encode)))}
