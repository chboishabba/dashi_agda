// Physical archive + moving-scratch wrapper for the exact MCSP Machine.
// One one-way read-only input, one two-way finite-product-alphabet tape.
// The supplied local program is a FIXED finite transition table, not a JS oracle
// at execution time. Conditional magnification still needs a polynomial local
// merge implementation under the collapse hypothesis.
const ck=(p,m)=>{if(!p)throw Error(m||'archive compiler')};
const seq=n=>Array.from({length:n},(_,i)=>i);
// archive symbols: blank, left, zero, one, end. Live mark is a separate track.
// scratch symbols: blank, L, R, unary, then caller's finite data alphabet.
function compile(P){
 const A=['_','<','0','1','>'], S=['_','L','R','U',...P.data];
 ck(new Set(S).size===S.length);ck(Array.isArray(P.states)&&new Set(P.states).size===P.states.length&&P.states.includes(P.init)&&P.states.includes(P.update),'finite local states');const symbols=[];
 for(let a of A)for(let live of [0,1])for(let s of S)symbols.push([a,live,s]);
 // Actual Machine ABI blank index 2.
 const blank=symbols.findIndex(x=>x[0]==='_'&&x[1]===0&&x[2]==='_');
 [symbols[2],symbols[blank]]=[symbols[blank],symbols[2]];
 const ids=new Map(symbols.map((x,i)=>[JSON.stringify(x),i]));
 const states=[['start']],Q=new Map([[JSON.stringify(states[0]),0]]),rules=[];
 function local(q,w,input){
  let [phase,...p]=q,[a,live,s]=w;
  const go=(q,d=0,take=false,z=w)=>[q,ids.get(JSON.stringify(z)),d,take];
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
   case 'read':return a==='>'?halt(true):a==='0'||a==='1'?next(['sub',P.update,Number(a)]):halt(false);
   case 'sub':{
    let [v,b]=p;
    if(s==='L')return halt(false); // local program contract: one-sided
    if(s==='R')return set('_',['grow',v,b],1);
    let t=P.delta(v,s,b);ck(t&&t.length===3,'fixed local rule');
    let [u,z,d]=t;ck(u==='reject'||u==='done'||P.states.includes(u),'finite local control');ck(S.includes(z)&&z!=='L'&&z!=='R'&&[-1,0,1].includes(d),'local alphabet');
    if(u==='reject')return set(z,-2,d);
    if(u==='done')return set(z,b===2?['seekL','read']:['findR'],d);
    return set(z,['sub',u,b],d);
   }
   case 'grow':return set('R',['sub',...p],-1);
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

module.exports={projectionCampaign,projectionMCSP,phaseCampaign,compile,run,sweepProgram,tinyMCSP,campaign};
if(require.main===module)console.log(JSON.stringify(process.argv[2]==='--projection'?projectionCampaign():process.argv[2]==='--phases'?phaseCampaign():campaign()));
