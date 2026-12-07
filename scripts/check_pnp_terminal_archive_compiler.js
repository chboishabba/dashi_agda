// Physical archive + moving-scratch wrapper for the exact MCSP Machine.
// One one-way read-only input, one two-way finite-product-alphabet tape.
// The supplied local program is a FIXED finite transition table, not a JS oracle
// at execution time. Conditional magnification still needs a polynomial local
// merge implementation under the collapse hypothesis.
const ck=(p,m)=>{if(!p)throw Error(m||'archive compiler')};
const seq=n=>Array.from({length:n},(_,i)=>i);
// archive symbols: blank, left, zero, one, end. Live mark is a separate track.
// scratch symbols: blank, L, R, unary, then caller's finite data alphabet.
function compile(P,{symbolic=false}={}){
 const A=['_','<','0','1','>'], S=['_','L','R','U',...P.data];
 ck(new Set(S).size===S.length);const hasState=symbolic&&P.hasState?P.hasState:q=>P.states.includes(q);ck(symbolic&&P.hasState||Array.isArray(P.states)&&new Set(P.states).size===P.states.length,'finite local states');ck(hasState(P.init)&&hasState(P.update),'local entry');const symbols=[];
 for(let a of A)for(let live of [0,1])for(let s of S)symbols.push([a,live,s]);
 // Actual Machine ABI blank index 2.
 const blank=symbols.findIndex(x=>x[0]==='_'&&x[1]===0&&x[2]==='_');
 [symbols[2],symbols[blank]]=[symbols[blank],symbols[2]];
 const ids=new Map(symbols.map((x,i)=>[JSON.stringify(x),i]));
 const states=[['start']],Q=new Map([[JSON.stringify(states[0]),0]]),rules=[];
 function local(q,w,input){
  let [phase,...p]=q,[a,live,s]=w;
  const go=(q,d=0,take=false,z=w)=>[q,symbolic?z:ids.get(JSON.stringify(z)),d,take];
  const next=(q,d=0)=>go(q,d);
  const set=(v,q,d=0)=>go(q,d,false,[a,live,v]);
  const halt=b=>go(b?-1:-2);
  switch(phase){
   case 'start':return go(['archive'],1,false,['<',0,'L']);
   case 'archive':return input===2?go(['return','pass',0,0],-1,false,['>',0,'_']):go(['archive'],1,true,[String(input),1,'_']);
   case 'return':return a==='<'?next(p,1):next(q,-1);
   case 'pass':{
    let [odd,pair]=p;
    if(a==='>'){
     if(odd&&!pair)return next(['return','initEnd'],-1);
     if(odd||!pair)return halt(false);
     return next(['return','appendUnary'],-1);
    }
    if(!live)return next(q,1);
    // First of each pair is erased from live track; second survives.
    return go(['pass',1-odd,pair||odd],1,false,[a,odd,s]);
   }
   case 'appendUnary':return s==='U'?next(q,1):s==='_'?set('U',['return','pass',0,0],-1):halt(false);
   case 'initEnd':return s==='U'?next(q,1):s==='_'?set('R',['seekL','init'], -1):halt(false);
   case 'seekL':return s==='L'?next(p,1):next(q,-1);
   case 'init':return next(['sub',P.init,2]);
   case 'read':return a==='>'?(P.eof&&!P.eof(s)?go(-3):halt(true)):a==='0'||a==='1'?next(['sub',P.update,Number(a)]):halt(false);
   case 'sub':{
    let [v,b]=p;
    if(s==='L')return halt(false); // local program contract: one-sided
    if(s==='R')return set('_',['grow',v,b],1);
    let t=P.delta(v,s,b);ck(t&&t.length===3,'fixed local rule');
    let [u,z,d]=t;ck(u==='reject'||u==='unknown'||u==='done'||hasState(u),'finite local control');ck(S.includes(z)&&z!=='L'&&z!=='R'&&[-1,0,1].includes(d),'local alphabet');
    if(u==='reject'||u==='unknown'){
     const end=u==='reject'?-2:-3;
     return set(z,P.abortSafe&&P.abortSafe(v)?['abortFindR',end]:end,d)
    }
    if(u==='done')return set(z,b===2?['seekL','read']:['findR'],d);
    return set(z,['sub',u,b],d);
   }
   case 'grow':return set('R',['sub',...p],-1);
   case 'abortFindR':return s==='R'?next(['abortClear',p[0]],-1):next(q,1);
   case 'abortClear':return P.abortBoundary&&P.abortBoundary(s)?next(p[0]):s==='L'?next(-3):set('_',q,-1);
   case 'findR':return s==='R'?next(['shiftR'],1):next(q,1);
   case 'shiftR':return set('R',['shiftOld'],-1);
   case 'shiftOld':return next(['shiftRead'],-1);
   case 'shiftRead':return next(['shiftWrite',s],1);
   case 'shiftWrite':return set(p[0],p[0]==='L'?['clearOldL']:['shiftBack'],-1);
   case 'shiftBack':return next(['shiftRead'],-1);
   case 'clearOldL':return set('_',['afterL'],1);
   case 'afterL':return next(['read'],1);
   default:return halt(false);
  }
 }
 if(symbolic)return {entry:['start'],blank:['_',0,'_'],symbols,dispatch:local};
 for(let i=0;i<states.length;i++){
  let row=[];
  for(let w of symbols)for(let b=0;b<3;b++){
   let [q,z,d,take]=local(states[i],w,b);
   if(Array.isArray(q)){let k=JSON.stringify(q);if(!Q.has(k)){Q.set(k,states.length);states.push(q)}q=Q.get(k)}
   ck(Number.isInteger(q)&&Number.isInteger(z),'finite compiled transition');row.push([q,z,d,take]);
  }rules.push(row)
 }
 return {states,symbols,rules,step(q,w,a){return rules[q][3*w+a]}}
}
function run(M,word,cap=10000000,observe=null){
 let tape=new Map(),head=0,cursor=0,q=0,t=0,visits={},peak=0,shifts=0,maxScratch=0,scratch=0;
 while(q>=0&&t<cap){
  if(observe)observe({t,q,head,cursor,tape,M});
  let p=M.states[q][0];visits[p]=(visits[p]??0)+1;
  let [z,w,d,take]=M.step(q,tape.get(head)??2,cursor<word.length?word[cursor]:2);
  let old=M.symbols[tape.get(head)??2][2],now=M.symbols[w][2];scratch+=Number(now!=='_')-Number(old!=='_');maxScratch=Math.max(maxScratch,scratch);if(p==='clearOldL')shifts++;if(w===2)tape.delete(head);else tape.set(head,w);
  q=z;head+=d;if(take&&cursor<word.length)cursor++;t++;peak=Math.max(peak,tape.size)
 }
 return {answer:q===-1?true:q===-2?false:null,steps:t,consumed:cursor,peak,visits,shifts,maxScratch}
}
// Local test: retain unary n, scan to right delimiter by extending once,
// then each update sweeps the retained unary word and toggles a data bit.
// Reject on a 1 (optional); otherwise all power-of-two words accepted.
function sweepProgram(rejectOne=false){
 return {states:['init','update'],data:['D0','D1'],init:'init',update:'update',delta(q,s,b){
  if(q==='init')return s==='U'?['init',s,1]:['done','D0',0];
  if(q==='update')return s==='U'?['update',s,1]:
   ['done',s==='D1'?'D0':'D1',0].map((x,i)=>i===0&&rejectOne&&b===1?'reject':x);
  return ['reject',s,0]
 }}
}
// Bounded actual standard basis complete-language local transducer:
// build all size<=1 circuits for n=1,2, retain prefix language in finite
// scratch alphabet. This tests the wrapper on actual MCSP, NOT a uniform
// algorithm at unbounded n. Local table constructed once, not per input.
function tinyMCSP(){
 let pref=new Map(),data=[];
 for(let n of [1,2]){
  let N=2**n,words=new Set();
  for(let i=0;i<n;i++)for(let j=0;j<n;j++)for(let op of [8,14,3])for(let out=0;out<=n;out++){
   if(op===3&&i!==j)continue;let w='';
   for(let k=0;k<N;k++){let x=(k>>i)&1,y=(k>>j)&1;w+=String(out<n?(k>>out)&1:(op>>(2*x+y))&1)}
   words.add(w)
  }
  for(let w of words)for(let k=0;k<=N;k++){let s='P'+n+':'+w.slice(0,k);if(!pref.has(s)){pref.set(s,true);data.push(s)}}
 }
 return {states:['i0','i1','i2','update'],data,init:'i0',update:'update',delta(q,s,b){
  if(q==='i0')return s==='U'?['i1',s,1]:['reject',s,0];
  if(q==='i1')return s==='U'?['i2',s,1]:['done','P1:',0];
  if(q==='i2')return s==='U'?['reject',s,0]:['done','P2:',0];
  if(q==='update'&&s==='U')return ['update',s,1];
  if(q==='update'&&pref.has(s+b))return ['done',s+b,0];
  return ['reject',s,0]
 },words:pref}
}
function campaign(){
 let P=sweepProgram(),M=compile(P),J=compile(sweepProgram(true)),rows=[],checks=0;
 for(let n=0;n<=11;n++){
  let N=2**n,w=seq(N).map(i=>i%2),z=run(M,w);
  ck(z.answer===true&&z.consumed===N,'power length');
  ck(z.steps<=100*(N+1)*(n+2),'physical sweep cost');ck(z.shifts===N&&z.maxScratch<=n+4,'shift and scratch extent');rows.push({n,N,steps:z.steps,peak:z.peak,maxScratch:z.maxScratch});
  ck(run(J,seq(N).map(()=>0)).answer===true);if(N>1)ck(run(J,w).answer===false);
  if(N>2)ck(run(M,w.slice(0,N-1)).answer===false);checks+=3
 }
 ck(run(M,[]).answer===false);
 let T=tinyMCSP(),U=compile(T),tiny=0,low=0;
 const Mix=require('./check_pnp_mixed_source_certificate_20261129.js'),K=require('./check_pnp_section103_full_circuit_hit_20261202.js')(Mix);
 function inventory(n){let D=new Set();for(let out=0;out<n;out++)D.add(String(K.standardReplay(n,{gates:[],out})));for(let a=0;a<n;a++)for(let b=0;b<n;b++)for(let op of [8,14,3])if(op!==3||a===b)D.add(String(K.standardReplay(n,{gates:[[op,a,b]],out:n})));return D}
 for(let n of [1,2])for(let i=0;i<1<<(1<<n);i++){
  let w=seq(1<<n).map(k=>i>>k&1),expected=inventory(n).has(String(i)),z=run(U,w);
  ck(z.answer===expected,'actual complete tiny MCSP');tiny++;low+=Number(expected)
 }
 return {states:M.states.length,symbols:M.symbols.length,tinyStates:U.states.length,tinySymbols:U.symbols.length,checks,tiny,low,rows}
}

 // §48 actual phase receipts over the numeric finite transition table.
 // Counts refer to real tape steps, not host execution time.
 function phaseCampaign(){
  let M=compile(sweepProgram()),rows=[],passChecks=0,shiftChecks=0;
  for(let n=0;n<=10;n++){
   let N=2**n,word=seq(N).map(i=>(i^(i>>2))&1),previous='',pass=null,shift=null,init=null,passes=0,shifts=0;
   const z=run(M,word,10000000,({t,q,head,cursor,tape})=>{
    let phase=M.states[q][0],at=i=>M.symbols[tape.get(i)??2];
    if(phase==='pass'&&previous!=='pass'){
     let live=seq(N).map(i=>at(i+1)[1]);pass={t,live};
     ck(head===1&&cursor===N,'actual pass entry');
    }
    if(previous==='pass'&&phase!=='pass'){
     let k=0;for(let i=0;i<N;i++){let b=pass.live[i];ck(at(i+1)[1]===(b?(k++%2):0),'actual alternating live mask');ck(at(i+1)[0]===String(word[i]),'pass preserved archive')}
     ck(t-pass.t===N+1&&k===2**(n-passes),'pass length and live count');passes++;passChecks++;
    }
    if(phase==='init'&&previous!=='init'){
     ck(head===1&&cursor===N&&at(0)[2]==='L'&&at(n+1)[2]==='R');
     for(let i=1;i<=n;i++)ck(at(i)[2]==='U','actual unary length');
     ck(t===(2*n+4)*N+n*n+5*n+7,'exact archive initialization clock');init=t;
    }
    if(phase==='findR'&&previous!=='findR'){
     let L=head;while(at(L)[2]!=='L'){L--;ck(L>=0)}let R=head;while(at(R)[2]!=='R'){R++;ck(R-L<=n+5)}
     shift={t,h:head,L,R,old:seq(R-L+1).map(i=>at(L+i)[2])};
    }
    if(phase==='read'&&previous==='afterL'){
     let {t:start,h,L,R,old}=shift;ck(head===L+2&&at(L)[2]==='_','relocated left marker');
     for(let i=0;i<old.length;i++)ck(at(L+1+i)[2]===old[i],'exact relative scratch readback');
     for(let i=L;i<=R+1;i++){let a=i===0?'<':i===N+1?'>':i>N+1?'_':String(word[i-1]);ck(at(i)[0]===a,'shift preserved archive')}
     ck(t-start===R-h+3*(R-L)+4,'exact shift clock');shifts++;shiftChecks++;
    }
    previous=phase;
   });
   ck(z.answer===true&&init!==null&&passes===n+1&&shifts===N,'phase coverage');rows.push({n,N,init,passes,shifts,steps:z.steps});
  }
  return {passChecks,shiftChecks,rows}
 }


// §58: uniform fixed program for standard gate budget 0.
// Payload D{alive}{addressBit}; little-endian counter and candidates
// share the same n cells. No finite inventory depending on n.
function projectionMCSP(){
 const states=['init','c00','c01','c10','c11'],data=['D00','D01','D10','D11'];
 return {states,data,init:'init',update:'c10',delta(q,s,b){
  if(q==='init')return s==='U'?['init','D10',1]:s==='_'?['done','_',0]:['reject',s,0];
  if(s==='_')return [q[2]==='1'?'done':'reject','_',0];
  if(!data.includes(s)||b===2)return ['reject',s,0];
  const carry=Number(q[1]),seen=Number(q[2]),alive=Number(s[1]),address=Number(s[2]);
  const a=alive&&address===b?1:0, v=address^carry, c=address&carry, z=seen|a;
  return ['c'+c+z,'D'+a+v,1]
 }}
}
function projectionCampaign(){
 let M=compile(projectionMCSP()),checks=0,low=0,abiChecks=0,rows=[];
 function check(n,word){
  const N=2**n;ck(word.length===N);
  let candidate=seq(n).map(i=>i),k=0,started=false;
  const z=run(M,word,10000000,({q,head,cursor,tape})=>{
   if(M.states[q][0]!=='read')return;
   if(!started){started=true;k=0}else k++;
   ck(head===k+1&&cursor===N,'projection archive head');
   const at=i=>M.symbols[tape.get(i)??2];
   ck(at(head-1)[2]==='L'&&at(head+n)[2]==='_'&&at(head+n+1)[2]==='R','projection scratch ABI');
   if(k>0)candidate=candidate.filter(i=>((k-1)>>i&1)===word[k-1]);
   for(let i=0;i<n;i++){ck(at(head+i)[2]==='D'+Number(candidate.includes(i))+((k>>i)&1),'exact prefix projection survivor and address');abiChecks++}
  });
  let expected=seq(n).some(i=>word.every((v,k)=>v===(k>>i&1)));
  ck(z.answer===expected,'original projection language');ck(z.steps<= (2*n+4)*N+n*n+5*n+7+3+n+2+n+1+N*(5*n+20)+1,'projection polynomial physical clock');
  checks++;low+=Number(expected);return z
 }
 for(let n=1;n<=4;n++)for(let x=0;x<2**(2**n);x++){
   let w=seq(2**n).map(i=>(x>>i)&1);check(n,w)
 }
 for(let n=5;n<=12;n++){
  let z=check(n,seq(2**n).map(i=>i>>(n-1)&1));rows.push({n,N:2**n,steps:z.steps,maxScratch:z.maxScratch});
  check(n,seq(2**n).map(()=>0));check(n,seq(2**n).map(i=>i===(2**n)-1?1:i&1))
 }
 return {states:M.states.length,symbols:M.symbols.length,checks,low,abiChecks,rows}
}


/* §61: finite scratch-local simulator for a supplied FIXED standard
   two-way tape table. The caller prepares a home cell, paired +/- i
   virtual symbols, a single virtual head and a unary exact clock.
   No virtual address, clock integer or tape access is an instruction.
   Missing rule is distinct from a nonaccepting state at full clock. */
function standardScratchCore(M){
 const {states:q,alphabet:a,blank,initial,accept}=M;
 ck(Number.isInteger(q)&&q>0&&Number.isInteger(a)&&a>0);
 ck([initial,accept].every(v=>Number.isInteger(v)&&v>=0&&v<q)&&Number.isInteger(blank)&&blank>=0&&blank<a);
 const table=seq(q).map(i=>seq(a).map(j=>{
  const z=M.step(i,j);if(z===null)return null;
  ck(Array.isArray(z)&&z.length===3&&Number.isInteger(z[0])&&z[0]>=0&&z[0]<q&&Number.isInteger(z[1])&&z[1]>=0&&z[1]<a&&[-1,0,1].includes(z[2]));return [...z]
 }));
 const H=(v,h)=>'H:'+v+':'+h,P=(v,w,h,c)=>'P:'+v+':'+w+':'+h+':'+c;
 const data=[];
 for(let v=0;v<a;v++){for(let h=0;h<2;h++)data.push(H(v,h));for(let w=0;w<a;w++)for(let h=0;h<3;h++)for(let c=0;c<3;c++)data.push(P(v,w,h,c))}
 const states=['exitA','exitN','exitI'];
 for(let i=0;i<q;i++)for(let phase of ['home','clock','search','seek','apply','markP','markN'])states.push(phase+':'+i);
 function parse(s){
  if(s==='_')return ['P',blank,blank,0,0];
  const z=s.split(':');return [z[0],...z.slice(1).map(Number)]
 }
 function delta(state,s,b){
  if(state.startsWith('exit'))return ['done',s,0];
  let [phase,st]=state.split(':'),i=Number(st),z=parse(s),home=z[0]==='H',p=z[0]==='P';
  const go=(phase,j=i,w=s,d=0)=>[phase+':'+j,w,d];
  const fail=()=>['exitI',s,0];
  if(!home&&!p)return fail();
  if(phase==='home')return home?go('clock',i,s,1):go('home',i,s,-1);
  if(phase==='clock'){
   if(!p)return fail();let [_,v,w,h,c]=z;
   if(c===2)return go('clock',i,s,1);
   if(c===1)return go('seek',i,P(v,w,h,2),-1);
   return [i===accept?'exitA':'exitN',s,0]
  }
  if(phase==='seek')return home?go('search'):go('seek',i,s,-1);
  if(phase==='search'){
   if(home?z[2]!==0:z[3]!==0)return go('apply');
   return go('search',i,s,1)
  }
  if(phase==='markP'||phase==='markN'){
   if(home)return go('home',i,H(z[1],1));
   return go('home',i,P(z[1],z[2],phase==='markP'?1:2,z[4]))
  }
  if(phase==='apply'){
   let side=home?0:z[3]===1?1:-1,v=home?z[1]:side===1?z[1]:z[2],t=table[i][v];if(!t)return fail();
   let [j,w,d]=t;
   const write=h=>home?H(w,h):P(side===1?w:z[1],side===-1?w:z[2],h,z[4]);
   if(d===0)return go('home',j,write(home?1:z[3]));
   if(home)return go(d===1?'markP':'markN',j,write(0),1);
   return go(side===1?'markP':'markN',j,write(0),side*d)
  }
  return fail()
 }
 return {states,data,entry:'home:'+initial,delta,H,P,parse,table}
}
function standardScratchCampaign(){
 let seed=61369,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/4294967296)*n),checks=0,cellChecks=0,maxSteps=0,counts={exitA:0,exitN:0,exitI:0};
 for(let tr=0;tr<32;tr++){
  let a=3,q=3,tab=seq(q).map(()=>seq(a).map(()=>rnd(6)===0?null:[rnd(q),rnd(a),rnd(3)-1]));
  let M={states:q,alphabet:a,blank:2,initial:rnd(q),accept:rnd(q),step:(i,j)=>tab[i][j]},C=standardScratchCore(M);
  // Materialize finite local transition table before executing.
  let alphabet=['_',...C.data],rows=new Map();
  for(let st of C.states)for(let v of alphabet)rows.set(st+'|'+v,C.delta(st,v,2));
  for(let L=0;L<=5;L++)for(let T=0;T<=8;T++){
   let word=seq(L).map(()=>rnd(2)),tape=new Map(word.map((v,i)=>[i,v])),i=M.initial,h=0,done=true,executed=0;
   for(let t=0;t<T;t++){let z=tab[i][tape.get(h)??2];if(z===null){done=false;break}i=z[0];tape.set(h,z[1]);h+=z[2];executed++}
   let want=!done?'exitI':i===M.accept?'exitA':'exitN';
   let S=new Map([[0,C.H(word[0]??2,1)]]),extent=Math.max(L-1,T,0);
   for(let j=1;j<=extent;j++)S.set(j,C.P(word[j]??2,2,0,j<=T?1:0));
   let p=0,st=C.entry,steps=0;
   while(!st.startsWith('exit')){
    ck(p>=0&&steps<100000,'local one-sided finite clock');
    let z=rows.get(st+'|'+(S.get(p)??'_'));ck(z,'literal core table');
    S.set(p,z[1]);p+=z[2];st=z[0];steps++
   }
   ck(st===want,'exact standard clock outcome');
   let actualHead=null,used=0;
   for(let j=0;j<=extent+1;j++){
    let z=C.parse(S.get(j)??'_');
    if(j===0){ck(z[1]===(tape.get(0)??2));if(z[2])actualHead=0;cellChecks++}
    else{ck(z[1]===(tape.get(j)??2)&&z[2]===(tape.get(-j)??2),'paired tape readout');
     if(z[3]){ck(actualHead===null,'unique virtual head');actualHead=z[3]===1?j:-j}used+=Number(z[4]===2);cellChecks+=2}
   }
   ck(actualHead===h&&used===executed+Number(!done),'head and consumed clock');
   ck(steps<= (T+1)*(6*(extent+2)+8),'paid physical local sweep');
   counts[st]++;checks++;maxSteps=Math.max(maxSteps,steps)
  }
 }
 return {checks,cellChecks,counts,maxSteps}
}


 // Actual archive integration: repeated standard-machine invocation
 // on a scratch frame of n unary clock cells. The fixed control below
 // resets the frame from each incoming bit and preserves the receipt
 // separately from the caller's verdict. This is a simulator control,
 // not a general MCSP routine.
function standardScratchArchiveProgram(M){
 const C=standardScratchCore(M),a=M.alphabet,blank=M.blank;
 ck(a>=3&&blank===2);
 const receipts=['RA','RN','RI'];
 const states=[...C.states,'initHome','initClock','initFinish','prepare','reset','return','receiptA','receiptN','receiptI'];
 return {states,data:[...C.data,...receipts],init:'initHome',update:'prepare',core:C,delta(q,s,b){
  if(q==='initHome')return ['initClock',C.H(blank,1),1];
  if(q==='initClock'){
   if(s==='U')return ['initClock',C.P(blank,blank,0,1),1];
   if(s==='_')return ['initFinish',C.P(blank,blank,0,1),1];
   return ['reject',s,0]
  }
  if(q==='initFinish')return ['done','_',0];
  if(q==='prepare')return ['reset',C.H(b,1),1];
  if(q==='reset'){
   if(s==='_')return ['return',s,-1];
   let z=C.parse(s);if(z[0]!=='P')return ['reject',s,0];
   return ['reset',C.P(blank,blank,0,1),1]
  }
  if(q==='return')return C.parse(s)[0]==='H'?[C.entry,s,0]:['return',s,-1];
  if(q.startsWith('exit'))return ['receipt'+q.at(-1),s,0];
  if(q.startsWith('receipt')){
   if(C.parse(s)[0]==='H')return ['done','R'+q.at(-1),0];
   return [q,s,-1]
  }
  return C.delta(q,s,b)
 }}
}
function standardScratchArchiveCampaign(){
 // A fixed table that visits both halves and rewrites the origin.
 const M={states:3,alphabet:3,blank:2,initial:0,accept:1,step(q,a){
  if(q===0)return [a===0?1:2,a,-1];
  if(q===1)return [1,1,1];
  if(q===2)return [2,0,1]
 }},P=standardScratchArchiveProgram(M),A=compile(P);
 let rows=[],calls=0;
 for(let n=1;n<=7;n++){
  let word=seq(2**n).map(i=>i%2),reads=0;
  let z=run(A,word,10000000,({q,head,tape})=>{
   if(A.states[q][0]!=='read')return;
   if(reads>0){
    const actual=A.symbols[tape.get(head)??2][2],want=word[reads-1]===0?'RA':'RN';
    ck(actual===want,'repeated scratch result after relocation');calls++;
   }
   reads++
  });
  ck(z.answer===true&&reads===word.length+1,'all archive subcalls returned');
  rows.push({n,N:word.length,steps:z.steps,maxScratch:z.maxScratch,calls:reads-1})
 }
 return {states:A.states.length,symbols:A.symbols.length,calls,rows}
}


/* Fixed physical encoder of ordered CNF into the ORIGINAL Cook
   prefix binary word. Input frame B (C ([+-] u* v)*)* E.
   Every source mark, scan, bit write and return is a local step.
   Output between E and Z. Empty CNF and empty clause are explicit. */
function cookCNFLocal(){
 const src=['B','C','+','-','u','v','E'],marked=src.map(x=>'m'+x);
 const data=[...src,...marked,'0','1','Z'],entry='setup';
 function delta(q,s){
  const go=(q,w=s,d=0)=>[q,w,d],bad=()=>go('reject');
  const emit=(bits,next)=>go('out:'+bits+':'+next,'m'+s,1);
  const tok=(t,next)=>emit(t.toString(2).padStart(3,'0'),next);
  if(q.startsWith('out:')){
   const [_,bits,next]=q.split(':');
   return s==='Z'?go('write:'+bits+':'+next):go(q,s,1)
  }
  if(q.startsWith('write:')){
   const [_,bits,next]=q.split(':');
   return bits.length?go('write:'+bits.slice(1)+':'+next,bits[0],1):go('back:'+next,'Z',-1)
  }
  if(q.startsWith('back:')){
   const next=q.slice(5);
   return marked.includes(s)?go(next,s.slice(1)):go(q,s,-1)
  }
  switch(q){
   case 'setup':return s==='E'?go('putZ',s,1):go(q,s,1);
   case 'putZ':return s==='_'?go('home','Z',-1):bad();
   // Existing FixedWidthCNFToCookFormulaExact: foldr AND true,
   // foldr OR false, including every terminal constant.
   case 'home':return s==='B'?go('clause',s,1):go(q,s,-1);
   case 'clause':return s==='C'?tok(6,'beginClause'):s==='E'?tok(4,'finish'):bad();
   case 'beginClause':return go('literal',s,1);
   case 'literal':
    if(s==='-')return emit('111101010','varNext');
    if(s==='+')return emit('111010','varNext');
    if(s==='C'||s==='E')return tok(3,'clause');
    return bad();
   case 'varNext':return go('varUnary',s,1);
   case 'varUnary':return s==='u'?tok(1,'varNext'):s==='v'?tok(0,'litNext'):bad();
   case 'litNext':return go('literal',s,1);
   case 'finish':return go('done');
   default:return bad()
  }
 }
 // Enumerate reachable finite control for every symbol before any run.
 const states=[entry],seen=new Set(states),rules=new Map();
 for(let i=0;i<states.length;i++)for(let s of ['_',...data]){
  const z=delta(states[i],s);
  if(z[0]!=='done'&&z[0]!=='reject'&&!seen.has(z[0])){seen.add(z[0]);states.push(z[0])}
  rules.set(states[i]+'|'+s,z)
 }
 return {states,data,entry,rules,delta:(q,s)=>rules.get(q+'|'+s)}
}
// Independent structural reference for the existing Agda
// FixedWidthCNFToCookFormulaExact and CookFormulaPrefix/Binary codec.
// Build AST first, then serialize prefix tokens. Not the local machine.
function originalCookFoldBits(F){
 const lit=l=>l<0?[5,[2,Math.abs(l)-1]]:[2,l-1];
 const formula=F.reduceRight((r,c)=>[6,c.reduceRight((s,l)=>[7,lit(l),s],[3]),r],[4]);
 const bits=[],tok=t=>bits.push(t>>2&1,t>>1&1,t&1);
 function emit(f){tok(f[0]);if(f[0]===2){for(let j=0;j<f[1];j++)tok(1);tok(0)}
  else if(f[0]===5)emit(f[1]);else if(f[0]===6||f[0]===7){emit(f[1]);emit(f[2])}}
 emit(formula);return bits
}

function cookCNFPhysicalCampaign(){
 const P=cookCNFLocal(),rows=[],rng0=61371;let seed=rng0,checks=0,bitChecks=0,maxSteps=0;
 const rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/4294967296)*n);
 function check(F){
  let src=['B'];for(let c of F){src.push('C');for(let l of c)src.push(l>0?'+':'-',...seq(Math.abs(l)-1).map(()=> 'u'),'v')}src.push('E');
  let expected=[];
  const tok=t=>expected.push(t>>2&1,t>>1&1,t&1);
  expected.push(...originalCookFoldBits(F));
  let tape=new Map(src.map((x,i)=>[i,x])),h=0,q=P.entry,t=0;
  while(q!=='done'&&q!=='reject'){
   ck(h>=0&&t<100000000,'physical encoder bound');let z=P.delta(q,tape.get(h)??'_');ck(z);q=z[0];tape.set(h,z[1]);h+=z[2];t++
  }
  ck(q==='done'&&src.every((x,i)=>tape.get(i)===x),'source preserved');
  ck(expected.every((b,i)=>tape.get(src.length+i)===String(b))&&tape.get(src.length+expected.length)==='Z','canonical physical bits');
  ck(t<=12*(src.length+expected.length+1)*(expected.length+src.length+1),'quadratic physical encoder bound');
  checks++;bitChecks+=expected.length;maxSteps=Math.max(maxSteps,t);return {sourceCells:src.length,bits:expected.length,steps:t}
 }
 for(let i=0;i<256;i++)check(seq(rnd(7)).map(()=>seq(rnd(5)).map(()=> (rnd(2)?1:-1)*(1+rnd(8)))));
 for(let n of [8,16,32,64])rows.push(check(seq(n).map(i=>[i+1,-(i+1),1])));
 return {states:P.states.length,alphabet:P.data.length+1,checks,bitChecks,maxSteps,rows}
}


/* Fixed size-only unary clock emitter c*(L+1)^d. The d digits
   are marker tracks over the existing L+1 source positions
   (B and each bit); coefficient and degree are CODE constants.
   No unbounded arithmetic in a local instruction. */
function polynomialClockLocal(c,d){
 ck(Number.isSafeInteger(c)&&c>0&&Number.isSafeInteger(d)&&d>=0,'fixed clock parameters');
 // Fixed degree is a code parameter, not an input size. BigInt avoids
 // the old 32-bit mask truncation and arbitrary degree-eight gate.
 // Eager finite alphabet/table construction still consumes host memory.
 const width=1n<<BigInt(d),full=width-1n,tag=(s,m)=>s+':'+BigInt(m);
 const data=['E','Z','U'];for(let s of ['B','0','1'])for(let m=0n;m<width;m++)data.push(tag(s,m));
 const parse=s=>s.includes(':')?[s[0],BigInt(s.slice(2))]:[s,0n];
 const entry='init';
 function delta(q,s){
  let [v,m]=parse(s);const go=(q,w=s,j=0)=>[q,w,j],bad=()=>go('reject');
  let [p,j0]=q.split(':'),j=Number(j0);
  switch(p){
   case 'init':return v==='B'?go('setup',tag('B',full),1):bad();
   case 'setup':return s==='E'?go('putZ',s,1):go(q,s,1);
   case 'putZ':return s==='_'?go('emit:0','Z'):bad();
   case 'emit':
    return s==='Z'?go(j+1===c?'newZ':'emit:'+(j+1),'U',1):
      s==='_'?go(j+1===c?'newZ':'emit:'+(j+1),'U',1):go(q,s,1);
   case 'newZ':return go('back','Z',-1);
   case 'back':return v==='B'?go(d===0?'done':'digit:0'):go(q,s,-1);
   case 'digit':
    if(v==='E')return bad();
    return (m&(1n<<BigInt(j)))?go('advance:'+j,tag(v,m^(1n<<BigInt(j))),1):go(q,s,1);
   case 'advance':
    return v==='E'?go('carry:'+j,s,-1):go('startEmit',tag(v,m|(1n<<BigInt(j))),-1);
   case 'carry':
    if(v!=='B')return go(q,s,-1);
    return go(j+1===d?'done':'digit:'+(j+1),tag(v,m|(1n<<BigInt(j))));
   case 'startEmit':return s==='Z'?go('emit:0'):go(q,s,1);
   default:return bad()
  }
 }
 const states=[entry],seen=new Set(states),rules=new Map();
 for(let i=0;i<states.length;i++)for(let s of ['_',...data]){
  let z=delta(states[i],s);
  if(z[0]!=='done'&&z[0]!=='reject'&&!seen.has(z[0])){seen.add(z[0]);states.push(z[0])}
  rules.set(states[i]+'|'+s,z)
 }
 return {states,data,entry,tag,fullTag:tag('B',full),delta:(q,s)=>rules.get(q+'|'+s)}
}
function polynomialClockCampaign(){
 let checks=0,markers=0,rows=[];
 for(let c of [1,2,3])for(let d=0;d<=3;d++){
  let P=polynomialClockLocal(c,d);
  for(let L=0;L<=8;L++){
   let word=seq(L).map(i=>String(i%2)),S=new Map([[0,P.tag('B',0)],...word.map((v,i)=>[i+1,P.tag(v,0)]),[L+1,'E']]);
   let h=0,q=P.entry,t=0,T=c*(L+1)**d;
   while(q!=='done'&&q!=='reject'){
    ck(h>=0&&t<100000000,'physical clock emitter bound');let z=P.delta(q,S.get(h)??'_');ck(z);q=z[0];S.set(h,z[1]);h+=z[2];t++
   }
   ck(q==='done'&&h===0,'clock full odometer return');
   ck(S.get(0)===P.tag('B',2**d-1)&&word.every((v,i)=>S.get(i+1)===P.tag(v,0)),'clock source and wrap invariant');
   for(let i=0;i<T;i++)ck(S.get(L+2+i)==='U','literal unary clock');
   ck(S.get(L+2+T)==='Z','exact clock delimiter');
   ck(t<=20*(d+1)*(L+T+2)*(T+1),'clock physical bound');ck(BigInt(t)===polynomialClockExactSteps(c,d,L),'exact row-derived transition formula');checks++;markers+=T;
   if(c===3&&d===3)rows.push({L,T,steps:t,states:P.states.length,alphabet:P.data.length+1})
  }
 }
 return {checks,markers,rows}
}


/* Composed literal call pipeline: ordered CNF -> canonical Cook bits ->
   size-only clock -> paired standard scratch frame -> actual code.
   The result is a three-way receipt, NOT a general SAT decider. */
function canonicalStandardCall(M,c,d){
 const E=cookCNFLocal(),K=polynomialClockLocal(c,d),C=standardScratchCore(M),zero=M.zero??0,one=M.one??1;
 ck([zero,one,M.blank].every(v=>Number.isInteger(v)&&v>=0&&v<M.alphabet)&&new Set([zero,one,M.blank]).size===3,'canonical binary symbols');
 const sym=b=>b==='0'?zero:one;
 const data=[...new Set([...E.data,...K.data,...C.data,'I0','I1','X','J'])],entry='enc:'+E.entry;
 const outcomes=['doneA','doneN','doneI'];
 function delta(q,s){
  const go=(q,w=s,j=0)=>[q,w,j],bad=()=>go('doneI');
  if(q.startsWith('enc:')){
   let z=E.delta(q.slice(4),s);if(!z||z[0]==='reject')return bad();
   if(z[0]==='done')return go('tagBits',K.tag('B',0),1);
   return go('enc:'+z[0],z[1],z[2])
  }
  if(q.startsWith('clk:')){
   let z=K.delta(q.slice(4),s);if(!z||z[0]==='reject')return bad();
   if(z[0]==='done')return go('packHome',z[1],1);
   return go('clk:'+z[0],z[1],z[2])
  }
  if(q.startsWith('core:')){
   let st=q.slice(5);if(st.startsWith('exit'))return go('done'+st.at(-1));
   let z=C.delta(st,s,2);return go('core:'+z[0],z[1],z[2])
  }
  let [p,bit,flag]=q.split(':'),v=Number(bit),clock=Number(flag);
  switch(p){
   case 'tagBits':return s==='Z'?go('tagReturn','E',-1):s==='0'||s==='1'?go(q,K.tag(s,0),1):bad();
   case 'tagReturn':return s===K.tag('B',0)?go('clk:'+K.entry):go(q,s,-1);
   case 'packHome':
    if(s==='E')return go('homeEmit:'+M.blank,s,1);
    if(s===K.tag('0',0)||s===K.tag('1',0))return go('homeEmit:'+sym(s[0]),'I'+s[0],1);
    return bad();
   case 'homeEmit':return s==='Z'?go('homeWrite:'+v,s,1):go(q,s,1);
   case 'homeWrite':return go('initJ',C.H(v,1),1);
   case 'initJ':return go('packBack','J',-1);
   case 'packBack':return s===K.fullTag?go('readBit',s,1):go(q,s,-1);
   case 'readBit':
    if(s==='I0'||s==='I1')return go(q,s,1);
    if(s==='E')return go('readClock:'+M.blank+':0',s,1);
    if(s===K.tag('0',0)||s===K.tag('1',0))return go('seekClock:'+sym(s[0])+':1','I'+s[0],1);
    return bad();
   case 'seekClock':return s==='E'?go('readClock:'+v+':1',s,1):go(q,s,1);
   case 'readClock':
    if(s==='X')return go(q,s,1);
    if(s==='U')return go('pairEmit:'+v+':1','X',1);
    if(s==='Z')return clock?go('pairEmit:'+v+':0',s,1):go('clearJ',s,1);
    return bad();
   case 'pairEmit':return s==='J'?go('newJ',C.P(v,M.blank,0,clock),1):go(q,s,1);
   case 'newJ':return go('packBack','J',-1);
   case 'clearJ':return s==='J'?go('findHome','_',-1):go(q,s,1);
   case 'findHome':return C.parse(s)[0]==='H'?go('core:'+C.entry):go(q,s,-1);
   default:return bad()
  }
 }
 const states=[entry],seen=new Set(states),rules=new Map();
 for(let i=0;i<states.length;i++)for(let s of ['_',...data]){
  let z=delta(states[i],s);
  if(!outcomes.includes(z[0])&&!seen.has(z[0])){seen.add(z[0]);states.push(z[0])}
  rules.set(states[i]+'|'+s,z)
 }
 return {states,data,entry,rules,core:C,clock:K,delta:(q,s)=>rules.get(q+'|'+s)}
}
function canonicalStandardCallCampaign(){
 let seed=61399,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/4294967296)*n),checks=0,bitChecks=0,counts={doneA:0,doneN:0,doneI:0},maxSteps=0,rows=[],maxPhase={enc:0,clk:0,pack:0,core:0},maxExtent=0;
 for(let k=0;k<8;k++){
  const q=3,a=3,tab=seq(q).map(()=>seq(a).map(()=>rnd(5)===0?null:[rnd(q),rnd(a),rnd(3)-1]));
  const M={states:q,alphabet:a,blank:(k+2)%3,zero:k%3,one:(k+1)%3,initial:rnd(q),accept:rnd(q),step:(i,j)=>tab[i][j]};
  let c=1+k%2,d=k%2,P=canonicalStandardCall(M,c,d);
  for(let z=0;z<20;z++){
   let F=seq(rnd(4)).map(()=>seq(rnd(4)).map(()=> (rnd(2)?1:-1)*(1+rnd(3)))),src=['B'],bits=[];
   const tok=t=>bits.push(t>>2&1,t>>1&1,t&1);
   for(let clause of F){src.push('C');for(let l of clause)src.push(l>0?'+':'-',...seq(Math.abs(l)-1).map(()=> 'u'),'v')}src.push('E');
   bits.push(...originalCookFoldBits(F));
   let T=c*(bits.length+1)**d,S=new Map(src.map((x,i)=>[i,x])),h=0,st=P.entry,steps=0,last='',phase={enc:0,clk:0,pack:0,core:0},extentSeen=0;
   while(!st.startsWith('done')){
    ck(h>=0&&steps<10000000,'composed finite pipeline');let p=st.split(':')[0];phase[p==='enc'||p==='clk'||p==='core'?p:'pack']++;extentSeen=Math.max(extentSeen,h);let z=P.delta(st,S.get(h)??'_');ck(z);last=st+' @'+h+' '+(S.get(h)??'_');st=z[0];S.set(h,z[1]);h+=z[2];steps++
   }
   let t=new Map(bits.map((v,i)=>[i,v?M.one:M.zero])),p=0,v=M.initial,done=true;
   for(let i=0;i<T;i++){let z=tab[v][t.get(p)??M.blank];if(z===null){done=false;break}v=z[0];t.set(p,z[1]);p+=z[2]}
   let want=!done?'doneI':v===M.accept?'doneA':'doneN';
   ck(st===want,'actual canonical standard call '+JSON.stringify({k,z,F,T,st,want,last}));
   const start=src.length-1;ck(src.slice(0,-1).every((x,i)=>S.get(i)===x),'original occurrence frame unchanged');
   ck(bits.every((b,i)=>S.get(start+1+i)==='I'+b),'actual canonical word preserved');
   let home=start+bits.length+T+3;ck(P.core.parse(S.get(home))[0]==='H','paired frame address');
   let head=null,extent=Math.max(bits.length-1,T);
   for(let j=0;j<=extent;j++){let a=P.core.parse(S.get(home+j)??'_');
    if(j===0){ck(a[1]===(t.get(0)??M.blank));if(a[2])head=0}
    else{ck(a[1]===(t.get(j)??M.blank)&&a[2]===(t.get(-j)??M.blank),'actual paired run');if(a[3])head=a[3]===1?j:-j}
   }
   ck(head===p,'actual virtual head');checks++;bitChecks+=bits.length;counts[st]++;maxSteps=Math.max(maxSteps,steps);
   const size=src.length+bits.length+T+8;ck(extentSeen<=2*size,'bounded combined scratch extent');
   for(let key of Object.keys(phase)){ck(phase[key]<=40*(d+1)*size*size,'paid phase envelope');maxPhase[key]=Math.max(maxPhase[key],phase[key])}maxExtent=Math.max(maxExtent,extentSeen)
  }
  rows.push({states:P.states.length,alphabet:P.data.length+1,c,d})
 }
 return {checks,bitChecks,counts,maxSteps,maxPhase,maxExtent,rows}
}


// Exact logical transition formula for admitted fixed-clock inputs.
// One overflow at digit j per (L+1)^(j+1) tuples, including final wrap.
// This is arithmetic on the emitted rows; never used to skip execution.
function polynomialClockExactSteps(c,d,L){
 const r=BigInt(L)+1n,p=BigInt(d),a=BigInt(c),ell=BigInt(L),J=r**p;
 let wraps=0n,v=J;
 for(let j=0;j<d;j++){v/=r;wraps+=v}
 return ell+3n+J*(a+ell+3n)+(J-1n)*(ell+5n)+a*J*J+(2n*ell+3n)*wraps
}
function unrestrictedFixedClockCampaign(){
 const rows=[];
 for(const [c,d,L] of [[1,9,0],[2,9,1],[1,10,0],[1,10,1]]){
  const P=polynomialClockLocal(c,d),word=seq(L).map(i=>String(i%2)),T=c*(L+1)**d;
  const S=new Map([[0,P.tag('B',0)],...word.map((v,i)=>[i+1,P.tag(v,0)]),[L+1,'E']]);
  let h=0,q=P.entry,t=0,extent=0;
  const cap=20*(d+1)*(L+T+2)*(T+1);
  while(q!=='done'&&q!=='reject'){
   ck(h>=0&&t<cap,'fixed-degree emitter cap');
   const z=P.delta(q,S.get(h)??'_');ck(z,'finite row');
   q=z[0];S.set(h,z[1]);h+=z[2];t++;extent=Math.max(extent,h);
  }
  ck(q==='done'&&h===0&&S.get(0)===P.fullTag,'exact wrapped home');
  ck(word.every((v,i)=>S.get(i+1)===P.tag(v,0))&&S.get(L+1)==='E','source preserved');
  for(let i=0;i<T;i++)ck(S.get(L+2+i)==='U','exact unary output');
  ck(S.get(L+T+2)==='Z'&&extent===L+T+2,'exact delimiter/extent');
  ck(BigInt(t)===polynomialClockExactSteps(c,d,L),'exact row-derived transition formula');
  rows.push({c,d,L,T,steps:t,extent,states:P.states.length,alphabet:P.data.length+1});
 }
 return {rows,checks:rows.length};
}


 // §92: literal numeric rank/unrank of the original symbolic archive
 // product. No input-dependent creation of finite control states.
 // The row function denotes a finite table; materialization of the
 // entire billion-row large fixture is not required for a row probe.
 function compileIndexed(P){
  const M=compile(P,{symbolic:true});
  ck(Array.isArray(P.states)&&new Set(P.states).size===P.states.length,"finite local inventory");
  const fixed=[["start"],["archive"],["return","initEnd"],["return","appendUnary"],
    ...[0,1].flatMap(odd=>[0,1].map(pair=>["return","pass",odd,pair])),
    ...[0,1].flatMap(odd=>[0,1].map(pair=>["pass",odd,pair])),
    ["appendUnary"],["initEnd"],["seekL","init"],["seekL","read"],["init"],["read"],
    ["abortFindR",-2],["abortFindR",-3],["abortClear",-2],["abortClear",-3],
    ["findR"],["shiftR"],["shiftOld"],["shiftRead"],["shiftBack"],["clearOldL"],["afterL"]];
  const F=new Map(fixed.map((q,i)=>[JSON.stringify(q),i])),L=new Map(P.states.map((q,i)=>[q,i]));
  const alphabet=["_","L","R","U",...P.data],A=new Map(alphabet.map((s,i)=>[s,i]));
  const symbols=M.symbols,ids=new Map(symbols.map((w,i)=>[JSON.stringify(w),i]));
  const base=fixed.length,local=P.states.length,shift=base+6*local,count=shift+alphabet.length;
  function encodeState(q){
   if([-1,-2,-3].includes(q))return q;
   if(!Array.isArray(q))throw Error("invalid physical state");
   let k=F.get(JSON.stringify(q));if(k!==undefined)return k;
   if(q.length===3&&(q[0]==="sub"||q[0]==="grow")&&L.has(q[1])&&[0,1,2].includes(q[2]))
    return base+(q[0]==="grow"?3*local:0)+3*L.get(q[1])+q[2];
   if(q.length===2&&q[0]==="shiftWrite"&&A.has(q[1]))return shift+A.get(q[1]);
   throw Error("unindexed control "+JSON.stringify(q))
  }
  function decodeState(q){
   if([-1,-2,-3].includes(q))return q;
   ck(Number.isSafeInteger(q)&&q>=0&&q<count,"numeric physical state");
   if(q<base)return fixed[q].slice();
   if(q<shift){const r=q-base,g=r>=3*local,u=r%(3*local);return [g?"grow":"sub",P.states[Math.floor(u/3)],u%3]}
   return ["shiftWrite",alphabet[q-shift]]
  }
  function encodeSymbol(w){const k=ids.get(JSON.stringify(w));ck(k!==undefined,"physical product symbol");return k}
  function decodeSymbol(k){ck(Number.isSafeInteger(k)&&k>=0&&k<symbols.length,"numeric product symbol");return symbols[k].slice()}
  function step(q,w,b){
   ck(q>=0&&[0,1,2].includes(b),"live numeric row");
   const r=M.dispatch(decodeState(q),decodeSymbol(w),b);
   return [encodeState(r[0]),encodeSymbol(r[1]),r[2],r[3]]
  }
  function dispatch(q,w,b){
   const r=step(encodeState(q),encodeSymbol(w),b);
   return [decodeState(r[0]),decodeSymbol(r[1]),r[2],r[3]]
  }
  ck(encodeState(M.entry)===0&&encodeSymbol(M.blank)===2,"original entry/blank");
  return {stateCount:count,symbolCount:symbols.length,encodeState,decodeState,encodeSymbol,decodeSymbol,
   step,dispatch,entry:M.entry,blank:M.blank,symbols}
 }
 function indexedArchiveCampaign(){
  let checks=0,stateRoundtrips=0,symbolRoundtrips=0,runs=0,rows=[];
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  for(let P of [sweepProgram(),sweepProgram(true),tinyMCSP()]){
   const I=compileIndexed(P),M=compile(P),S=compile(P,{symbolic:true});
   for(let q=0;q<I.stateCount;q++){ck(I.encodeState(I.decodeState(q))===q);stateRoundtrips++}
   for(let w=0;w<I.symbolCount;w++){ck(I.encodeSymbol(I.decodeSymbol(w))===w);symbolRoundtrips++}
   for(let q=0;q<M.states.length;q++)for(let w=0;w<M.symbols.length;w++)for(let b=0;b<3;b++){
    const z=M.step(q,w,b),r=I.step(I.encodeState(M.states[q]),w,b);
    ck(eq([I.decodeState(r[0]),r[1],r[2],r[3]],[z[0]<0?z[0]:M.states[z[0]],z[1],z[2],z[3]]),"literal reachable table correspondence");checks++
   }
   const N={...I,states:Array.from({length:I.stateCount},(_,q)=>I.decodeState(q))};
   for(let n=1;n<=3;n++)for(let w=0;w<1<<(1<<n);w++){
    const word=Array.from({length:1<<n},(_,i)=>w>>i&1),x=run(M,word),y=run(N,word);
    ck(eq(x,y),"numeric archive execution");runs++
   }
   rows.push({localStates:P.states.length,indexedStates:I.stateCount,reachableStates:M.states.length,symbols:I.symbolCount})
  }
  return {checks,stateRoundtrips,symbolRoundtrips,runs,rows}
 }

module.exports={compileIndexed,indexedArchiveCampaign,polynomialClockExactSteps,unrestrictedFixedClockCampaign,originalCookFoldBits,canonicalStandardCall,canonicalStandardCallCampaign,polynomialClockLocal,polynomialClockCampaign,cookCNFLocal,cookCNFPhysicalCampaign,standardScratchArchiveProgram,standardScratchArchiveCampaign,standardScratchCore,standardScratchCampaign,projectionCampaign,projectionMCSP,phaseCampaign,compile,run,sweepProgram,tinyMCSP,campaign};
if(require.main===module)console.log(JSON.stringify(process.argv[2]==='--unrestricted-fixed-clock'?unrestrictedFixedClockCampaign():process.argv[2]==='--canonical-standard-call'?canonicalStandardCallCampaign():process.argv[2]==='--polynomial-clock'?polynomialClockCampaign():process.argv[2]==='--cook-cnf-physical'?cookCNFPhysicalCampaign():process.argv[2]==='--standard-scratch-archive'?standardScratchArchiveCampaign():process.argv[2]==='--standard-scratch'?standardScratchCampaign():process.argv[2]==='--projection'?projectionCampaign():process.argv[2]==='--phases'?phaseCampaign():campaign()));
