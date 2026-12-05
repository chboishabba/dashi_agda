// Section103: exact full bounded B2 circuit family joined to original machine clock.
function kernel(Mix){
 const seq=n=>Array.from({length:n},(_,i)=>i),ck=(x,m)=>{if(!x)throw Error(m||"endpoint")};
 function compile(M,q,n,s,T,B,terminal=false,alphabet=3,query='low-failure',target=null){
  ck([q,n,s,T,alphabet].every(Number.isSafeInteger)&&q>0&&n>0&&n<=((query==='samples'||query==='symbolic-merge')?256:12)&&s>=0&&T>=0&&alphabet>=3);
  const standardClock=terminal&&query==='template-clock-nonaccept',template=terminal&&(query==='template-reject'||standardClock),N=template?target.bits.length:2**n,F=[[-1]],nodes=[null,null],memo=new Map(),inputs=[],zero=1,one=-1,offset=terminal?0:2,free=terminal&&(query==='accept'||query==='timeout'||template);
  ck(!terminal||['low-failure','membership','accept','timeout','samples','symbolic-merge','template-reject','template-clock-nonaccept'].includes(query),'query');
  if(query==='membership')ck(terminal&&T===0&&typeof target==='bigint'&&target>=0n&&target<(1n<<BigInt(N)),'membership target');
  if(query==='samples')ck(terminal&&T===0&&Array.isArray(target)&&target.every(z=>Array.isArray(z)&&z.length===2&&typeof z[0]==='bigint'&&z[0]>=0n&&z[0]<(1n<<BigInt(n))&&(z[1]===0||z[1]===1)),'sample target');
  function add(c){B.pay(1+c.length);F.push(c)}
  function alloc(z){B.pay();nodes.push(z);return nodes.length-1}
  function input(){let x=alloc(null);inputs.push(x);return x}
  function and(a,b){if(a===zero||b===zero||a===-b)return zero;if(a===one||a===b)return b;if(b===one)return a;if(a>b)[a,b]=[b,a];let key=a+","+b;if(memo.has(key))return memo.get(key);let z=alloc([a,b]);memo.set(key,z);add([-z,a]);add([-z,b]);add([z,-a,-b]);return z}
  const or=(a,b)=>-and(-a,-b),all=L=>L.reduce(and,one);
  function mux(x,a,b){if(a===b)return a;return or(and(-x,a),and(x,b))}
  function choice(k){return seq(Math.ceil(Math.log2(k))).map(input)}
  function select(L,S){if(!S.length)return L[0];let A=L.concat(seq(2**S.length-L.length).map(()=>L.at(-1)));for(let x of S){let C=[];for(let j=0;j<A.length;j+=2)C.push(mux(x,A[j],A[j+1]));A=C}return A[0]}
  const choices=seq(free?0:s).map(i=>({a:choice(n+offset+i),b:choice(n+offset+i),op:seq(terminal?2:4).map(input)})),out=free?[]:choice(n+offset+s);
  const selectorInputs=inputs.slice();
  const symbolic=query==='symbolic-merge';let badRoot=null;
  if(symbolic)ck(terminal&&T===0&&target&&typeof target.k==='bigint'&&target.k>=0n&&target.k<(1n<<BigInt(n)),'symbolic prefix');
  function circuitAt(V){for(let c of choices){let a=select(V,c.a),b=select(V,c.b);V.push(terminal?select([and(a,b),or(a,b),-a],c.op):select(c.op,[b,a]))}return select(V,out)}
  let address=symbolic?seq(n).map(input):null;
  const holes=template?seq(target.width).map(input):[];
  const templateLit=v=>typeof v==='number'?(v?one:zero):(v.neg?-holes[v.i]:holes[v.i]);
  if(template)ck(Number.isSafeInteger(target.width)&&target.width>=0&&target.bits.every(v=>v===0||v===1||v&&Number.isSafeInteger(v.i)&&v.i>=0&&v.i<target.width&&typeof v.neg==='boolean'),'template word');
  let words=template?target.bits.map(templateLit):symbolic?[circuitAt(address.slice())]:free?seq(N).map(input):(query==='samples'?target.map(z=>z[0]):seq(N).map(BigInt)).map(i=>{B.pay(1+n);let V=[...(terminal?[]:[zero,one]),...seq(n).map(j=>i>>BigInt(j)&1n?one:zero)];for(let c of choices){let a=select(V,c.a),b=select(V,c.b);V.push(terminal?select([and(a,b),or(a,b),-a],c.op):select(c.op,[b,a]))}return select(V,out)});
  let Q=new Map([["0,0,0",{h:0,p:0,s:standardClock?target.initial:0,w:one}]]),V=new Map(),R=zero,A=zero;
  const blank=()=>seq(alphabet).map(i=>i===(standardClock?target.blank:2)?one:zero);
  if(standardClock){
   ck([target.blank,target.zero,target.one].every(i=>Number.isInteger(i)&&i>=0&&i<alphabet)&&new Set([target.blank,target.zero,target.one]).size===3&&[target.initial,target.accept].every(i=>Number.isInteger(i)&&i>=0&&i<q),'canonical standard ABI');
   for(let h=0;h<words.length;h++){B.pay(alphabet+1);V.set(h,seq(alphabet).map(i=>i===target.zero?-words[h]:i===target.one?words[h]:zero))}
  }
  for(let t=0;t<T&&Q.size;t++){
   let next=new Map(),H=new Map(),W=new Map();
   for(let {h,p,s,w} of Q.values()){
    B.pay();if(w===zero)continue;H.set(h,or(H.get(h)??zero,w));if(!W.has(h))W.set(h,seq(alphabet).map(()=>zero));
    let read=!standardClock&&(terminal||M.read(s))&&p<N,D=read?[-words[p],words[p],zero]:[zero,zero,one],C=V.get(h)??blank();
    for(let v=0;v<alphabet;v++)for(let i=0;i<3;i++){let f=all([w,C[v],D[i]]);if(f===zero)continue;
     let z=M.step(s,v,i);
     if(standardClock&&z===null)continue;
     if(standardClock)ck(Array.isArray(z)&&z[0]>=0&&z[3]===false,'standard partial rule');
     ck(Array.isArray(z)&&z.length===(terminal?4:3)&&Number.isInteger(z[0])&&z[0]>=-2&&z[0]<q&&Number.isInteger(z[1])&&z[1]>=0&&z[1]<alphabet&&[-1,0,1].includes(z[2])&&(!terminal||typeof z[3]==='boolean'),"total transition table");
     let [r,a,j,take]=z;W.get(h)[a]=or(W.get(h)[a],f);if(r===-2){R=or(R,f);continue}if(r===-1){if(terminal)A=or(A,f);continue}
     let k=terminal?h+j:Math.max(0,h+j),u=p+Number(terminal?(take&&p<N):read),id=[k,u,r].join(",");ck(Math.abs(k)<=T);
     next.set(id,{h:k,p:u,s:r,w:or(next.get(id)?.w??zero,f)});
    }
   }
   for(let [h,v] of H){let C=V.get(h)??blank();V.set(h,C.map((a,i)=>or(and(a,-v),W.get(h)[i])))}
   Q=next;
  }
  if(standardClock){for(let z of Q.values())if(z.s!==target.accept)R=or(R,z.w);add([R])}else if(!terminal)add([R]);else if(query==='low-failure')add([-A]);else if(query==='accept')add([A]);else if(template)add([R]);else if(query==='timeout'){add([-A]);add([-R])}else if(symbolic){
   let V=address.slice(),old=target.old;
   ck(old&&Array.isArray(old.gates)&&old.gates.length<=s,'old circuit');
   for(let [op,a,b] of old.gates){B.pay();ck(Number.isSafeInteger(a)&&Number.isSafeInteger(b)&&a>=0&&b>=0&&a<V.length&&b<V.length&&(op===8||op===14||(op===3&&a===b)),'old standard gate');V.push(op===8?and(V[a],V[b]):op===14?or(V[a],V[b]):-V[a])}
   ck(Number.isSafeInteger(old.out)&&old.out>=0&&old.out<V.length,'old output');
   let less=zero;for(let i=0;i<n;i++){B.pay();less=target.k>>BigInt(i)&1n?or(-address[i],less):and(-address[i],less)}
   badRoot=and(less,and(or(V[old.out],words[0]),or(-V[old.out],-words[0])));add([badRoot]);
  }else if(query==='samples')for(let i=0;i<target.length;i++)add([target[i][1]?words[i]:-words[i]]);else for(let i=0;i<N;i++)add([target>>BigInt(i)&1n?words[i]:-words[i]]);
  const nv=nodes.length-1;
  function get(x,z){return Number((x>>BigInt(Math.abs(z)-1))&1n)===Number(z>0)}
  function extend(seed){let x=0n;for(let j=0;j<inputs.length;j++)if(seed>>BigInt(j)&1n)x|=1n<<BigInt(inputs[j]-1);for(let j=2;j<nodes.length;j++){let a=nodes[j];if(a&&a.every(z=>get(x,z)))x|=1n<<BigInt(j-1)}return terminal?{x,reject:get(x,R),accept:get(x,A),timeout:!get(x,R)&&!get(x,A),bad:!get(x,A)}:{x,reject:get(x,R)}}
  function decode(x){if(template)return {seed:String(holes.reduce((a,v,i)=>a|(BigInt(get(x,v))<<BigInt(i)),0n))};if(free)return {word:String(words.reduce((a,z,i)=>a|(BigInt(get(x,z))<<BigInt(i)),0n))};function num(S){return S.reduce((a,v,i)=>a+(get(x,v)?2**i:0),0)}let gates=choices.map((c,i)=>{let a=Math.min(num(c.a),n+offset-1+i),b=Math.min(num(c.b),n+offset-1+i),op=terminal?[8,14,3,3][num(c.op)]:num(c.op);return [op,a,terminal&&op===3?a:b]}),o=Math.min(num(out),n+offset-1+s),word=words.reduce((a,z,i)=>a|(BigInt(get(x,z))<<BigInt(i)),0n);return query==='samples'?{gates,out:o,sampleWord:String(word)}:{gates,out:o,word:String(word)}}
  function encode(p){if(free){let w=BigInt(p.word);ck(w>=0n&&w<(1n<<BigInt(N)));return w}ck(p.gates.length<=s&&p.out>=0&&p.out<n+offset+p.gates.length,"code size");let seed=0n,j=0;
   function put(v,w){ck(Number.isSafeInteger(v)&&v>=0&&v<2**w,"code field");seed|=BigInt(v)<<BigInt(j);j+=w}
   for(let i=0;i<s;i++){let [op,a,b]=p.gates[i]??[terminal?8:0,0,0];ck(a>=0&&a<n+offset+i&&b>=0&&b<n+offset+i);if(terminal)ck(op===8||op===14||(op===3&&a===b),"standard gate");put(a,choices[i].a.length);put(b,choices[i].b.length);put(terminal?[8,14,3].indexOf(op):op,terminal?2:4)}
   put(p.out,out.length);ck(j===inputs.length);return seed}
  return {F,nv,inputs,selectorInputs,address,nodes,badRoot,extend,decode,encode,work:B.cap-B.left};
 }
 function recover(C,M,tape,N,T,cap){let z=Mix.unitGeometrySolve(C.nv,C.F,cap,"watched");if(z.status==="EMPTY"){try{let B=new Mix.Work(cap);ck(Mix.verifyUnit(C.nv,C.F,z.receipt,B),"independent empty replay");return {status:"EMPTY",work:z.work,replay:cap-B.left}}catch(e){if(e instanceof Mix.Refusal)return {status:"UNKNOWN",reason:"replay cap",work:z.work};throw e}}if(z.status!=="WITNESS")return {status:z.status,work:z.work??null};let x=BigInt(z.witness);ck(Mix.valid(C.F,x),"original CNF");let p=C.decode(x),n=Math.log2(N),word=0n;for(let j=0;j<N;j++){let V=[0,1,...seq(n).map(i=>j>>i&1)];for(let [op,a,b] of p.gates){ck(a<V.length&&b<V.length&&a>=0&&b>=0&&op>=0&&op<16);V.push(op>>(2*V[a]+V[b])&1)}if(V[p.out])word|=1n<<BigInt(j)}ck(String(word)===p.word,"independent B2 replay");ck(tape.run(M,i=>Number(BigInt(p.word)>>BigInt(i)&1n),N,T).rows.at(-1)[3]===-2,"literal reject");return {status:"WITNESS",...p,work:z.work??null}}
 // Literal terminal replay independent of symbolic transition DAG.
 function terminalRun(M,n,w,T,B=null){let p=0,h=0,q=0,V=new Map();for(let t=0;t<T&&q>=0;t++){if(B)B.pay();let [r,a,d,c]=M.step(q,V.get(h)??2,p<2**n?Number(w>>BigInt(p)&1n):2);V.set(h,a);h+=d;p+=Number(c&&p<2**n);q=r}return q===-1?'accept':q===-2?'reject':'timeout'}
 function standardAt(n,C,address,B=null){
  ck(Number.isSafeInteger(n)&&n>0&&n<=256&&typeof address==='bigint'&&address>=0n&&address<(1n<<BigInt(n)),'address');
  if(B)B.pay(1+n+C.gates.length);
  let V=seq(n).map(j=>Number(address>>BigInt(j)&1n));
  for(let [op,a,b] of C.gates){ck(Number.isSafeInteger(a)&&Number.isSafeInteger(b)&&a>=0&&b>=0&&a<V.length&&b<V.length&&(op===8||op===14||(op===3&&a===b)),'original standard gate');V.push(op>>(2*V[a]+V[b])&1)}
  ck(Number.isSafeInteger(C.out)&&C.out>=0&&C.out<V.length);return V[C.out]
 }
 function standardReplay(n,C,B=null){ck(n<=12,'literal full table diagnostic bound');let w=0n;for(let i=0;i<2**n;i++)w|=BigInt(standardAt(n,C,BigInt(i),B))<<BigInt(i);return w}
 // Bind the exact source to an immutable literal transition table.
 const bound=new WeakMap();
 function snapshot(M,q,alphabet,B){
  ck(Number.isSafeInteger(q)&&q>0&&Number.isSafeInteger(alphabet)&&alphabet>=3);
  const tab=seq(q).map(i=>seq(alphabet).map(w=>seq(3).map(a=>{B.pay();let z=M.step(i,w,a);ck(Array.isArray(z)&&z.length===4&&Number.isInteger(z[0])&&z[0]>=-2&&z[0]<q&&Number.isInteger(z[1])&&z[1]>=0&&z[1]<alphabet&&[-1,0,1].includes(z[2])&&typeof z[3]==='boolean','total literal table');return Object.freeze([...z])})));
  return {step:(i,w,a)=>tab[i][w][a],tab};
 }
 function compileBound(M,q,n,s,T,B,alphabet=3,query='low-failure',target=null){
  const C=compile(M,q,n,s,T,B,true,alphabet,query,target);
  for(let c of C.F)Object.freeze(c);Object.freeze(C.F);Object.freeze(C.inputs);Object.freeze(C);
  bound.set(C,{M,q,n,s,T,alphabet,query,target});return C;
 }
 function compileTerminal(M,q,n,s,T,B,alphabet=3,query='low-failure',target=null){
  return compileBound(snapshot(M,q,alphabet,B),q,n,s,T,B,alphabet,query,target);
 }
 function solveBound(C,B,blocks=[]){
  const spec=bound.get(C);ck(spec,'unbound terminal source');
  const F=blocks.length?C.F.concat(blocks):C.F;
  let z=Mix.unitGeometrySolve(C.nv,F,B.left,'watched');B.pay(z.work);
  if(z.status==='EMPTY'){
   ck(Mix.verifyUnit(C.nv,F,z.receipt,B),'independent empty replay');return {status:'EMPTY',receipt:z.receipt}
  }
  if(z.status!=='WITNESS')return {status:'UNKNOWN'};
  let x=BigInt(z.witness);B.pay(1+C.nv+F.reduce((a,c)=>a+1+c.length,0));ck(Mix.valid(F,x),'original CNF');
  let p=C.decode(x),{M,n,s,T,query,target}=spec;
  if(query==='samples'){ck(p.gates.length<=s,'gate cap');for(let [i,b] of target)ck(standardAt(n,p,i,B)===b,'literal sample replay');return {status:'WITNESS',gates:p.gates,out:p.out}}
  let w=BigInt(p.word);
  if(query==='membership'||query==='low-failure'){
   ck(p.gates.length<=s&&standardReplay(n,p,B)===w,'independent standard replay');
   if(query==='membership'){ck(w===target,'membership target');return {status:'WITNESS',...p}}
  }
  const outcome=terminalRun(M,n,w,T,B);
  ck(query==='low-failure'?outcome!=='accept':outcome===query,'literal clock outcome');
  return {status:'WITNESS',...p,outcome}
 }
 function recoverTerminal(C,M,n,s,T,cap){
  const B=new Mix.Work(cap);
  try{
   let spec=bound.get(C);ck(spec&&spec.query==='low-failure'&&spec.n===n&&spec.s===s&&spec.T===T,'wrong terminal source');
   let live=snapshot(M,spec.q,spec.alphabet,B);
   ck(JSON.stringify(live.tab)===JSON.stringify(spec.M.tab),'stale machine');
   const z=solveBound(C,B);return {...z,work:cap-B.left}
  }catch(e){if(e instanceof Mix.Refusal||e instanceof RangeError)return {status:'UNKNOWN',work:cap-B.left};throw e}
 }
 // All arms are independent. Reserve a share for each unresolved arm.
 // Reuse the literal machine snapshot and spend unused shares only once.
 function recoverFailure(M,q,n,s,T,cap,alphabet=3,fair=true){
  const B=new Mix.Work(cap);let stage='snapshot',blocked=0;
  const finish=z=>({...z,stage,blocked,work:cap-B.left});
  const arms={};let proofs={},lowWords=[];
  function attempt(kind,share,fn){
   stage=kind;let A=new Mix.Work(share);
   try{return fn(A)}
   catch(e){if(e instanceof Mix.Refusal||e instanceof RangeError)return {status:'UNKNOWN'};throw e}
   finally{B.pay(share-A.left)}
  }
  try{
   M=snapshot(M,q,alphabet,B);
   let z=attempt('low-failure',fair?Math.floor(B.left/3):B.left,A=>solveBound(compileBound(M,q,n,s,T,A,alphabet),A));
   arms.low=z.status;
   if(z.status==='WITNESS')return finish({...z,failure:z.outcome==='timeout'?'timeout':'low-reject',arms});
   if(z.status==='EMPTY')proofs.low=z.receipt;
   else if(!fair)return finish({status:'UNKNOWN',arms});
   z=attempt('free-timeout',fair?Math.floor(B.left/2):B.left,A=>solveBound(compileBound(M,q,n,s,T,A,alphabet,'timeout'),A));
   arms.timeout=z.status;
   if(z.status==='WITNESS')return finish({...z,failure:'timeout',arms});
   if(z.status==='EMPTY')proofs.timeout=z.receipt;
   else if(!fair)return finish({status:'UNKNOWN',arms});
   z=attempt('accepted-table',B.left,A=>{
    let C=compileBound(M,q,n,s,T,A,alphabet,'accept'),blocks=[];
    while(true){
     stage='accepted-table';let z=solveBound(C,A,blocks);
     if(z.status!=='WITNESS')return z;
     const w=BigInt(z.word);stage='membership';
     const P=compileBound(M,q,n,s,0,A,alphabet,'membership',w),m=solveBound(P,A);
     if(m.status==='EMPTY')return {...z,failure:'high-accept',highReceipt:m.receipt};
     if(m.status!=='WITNESS')return {status:'UNKNOWN',candidate:z.word};
     A.pay(1+C.inputs.length);blocks.push(C.inputs.map((v,i)=>w>>BigInt(i)&1n?-v:v));
     lowWords.push({word:m.word,gates:m.gates,out:m.out});blocked++;
    }
   });
   arms.accepted=z.status;
   if(z.status==='WITNESS')return finish({...z,arms});
   if(z.status==='EMPTY')proofs.accepted=z.receipt;
   if(arms.low==='EMPTY'&&arms.timeout==='EMPTY'&&arms.accepted==='EMPTY')
    return finish({status:'NO_FAILURE',arms,receipt:{...proofs,lowWords}});
   return finish({status:'UNKNOWN',arms});
  }catch(e){if(e instanceof Mix.Refusal||e instanceof RangeError)return finish({status:'UNKNOWN',arms});throw e}
 }
 // Independent replay from literal original machine/cap and portable
 // receipts. No trust in the previous solver, status or selector count.
 function verifyFailure(M,q,n,s,T,z,cap,alphabet=3){
  const B=new Mix.Work(cap);const done=status=>({status,work:cap-B.left});
  try{
   ck([n,s,T].every(Number.isSafeInteger)&&n>0&&n<=12&&s>=0&&T>=0,'terminal bounds');
   M=snapshot(M,q,alphabet,B);
   const word=w=>{ck(typeof w==='string'&&/^(0|[1-9][0-9]*)$/.test(w),'word');B.pay(1+w.length);let x=BigInt(w);ck(x>=0n&&x<(1n<<BigInt(2**n)),'word size');return x};
   const circuit=(p,w)=>{ck(Array.isArray(p.gates)&&p.gates.length<=s,'gate cap');ck(standardReplay(n,p,B)===w,'membership replay')};
   const empty=(C,P,blocks=[])=>{ck(Mix.verifyUnit(C.nv,C.F.concat(blocks),P,B),'empty replay')};
   if(z.status==='WITNESS'){
    let w=word(z.word),outcome=terminalRun(M,n,w,T,B);
    if(z.failure==='timeout'){ck(outcome==='timeout','timeout');return done('VERIFIED')}
    if(z.failure==='low-reject'){ck(outcome==='reject','reject');circuit(z,w);return done('VERIFIED')}
    if(z.failure==='high-accept'){ck(outcome==='accept','accept');empty(compileBound(M,q,n,s,0,B,alphabet,'membership',w),z.highReceipt);return done('VERIFIED')}
    return done('REJECTED')
   }
   if(z.status!=='NO_FAILURE')return done('REJECTED');
   const P=z.receipt;
   empty(compileBound(M,q,n,s,T,B,alphabet),P.low);
   empty(compileBound(M,q,n,s,T,B,alphabet,'timeout'),P.timeout);
   const C=compileBound(M,q,n,s,T,B,alphabet,'accept'),blocks=[],seen=new Set();
   for(let p of P.lowWords){
    let w=word(p.word);ck(!seen.has(p.word),'duplicate block');seen.add(p.word);circuit(p,w);
    ck(terminalRun(M,n,w,T,B)==='accept','blocked accepted word');
    B.pay(1+C.inputs.length);blocks.push(C.inputs.map((v,i)=>w>>BigInt(i)&1n?-v:v));
   }
   empty(C,P.accepted,blocks);return done('VERIFIED')
  }catch(e){if(e instanceof Mix.Refusal||e instanceof RangeError)return done('UNKNOWN');return done('REJECTED')}
 }

 // Exact integer calibration for fixed positive rational mu=a/b.
 // No floating rounding or replacing the original threshold by a nearby one.
 // Multiplication charges are conservative bit-length products, not a
 // measured physical tape clock.
 function integerPower(x,e,B){
  let y=1n;const bits=v=>v.toString(2).length;
  const mul=(u,v)=>{B.pay(1+bits(u)*bits(v));return u*v};
  while(e>0n){B.pay();if(e&1n)y=mul(y,x);e>>=1n;if(e)x=mul(x,x)}
  return y
 }
 function floorRoot(X,d,B){
  ck(typeof X==='bigint'&&X>=0n&&typeof d==='bigint'&&d>0n,'integer root');
  let bits=X.toString(2).length;B.pay(1+bits);let lo=0n,hi=1n<<((BigInt(bits)+d-1n)/d);
  while(hi-lo>1n){B.pay(1+bits);let m=(lo+hi)>>1n;if(integerPower(m,d,B)<=X)lo=m;else hi=m}
  ck(integerPower(lo,d,B)<=X&&integerPower(lo+1n,d,B)>X,'exact root sandwich');return lo
 }
 function calibratedNumbers(n,a,b,c,B){
  ck([n,a,b,c].every(Number.isSafeInteger)&&n>=1&&a>0&&b>0&&c>0,'positive calibration');
  let e=BigInt(a)*BigInt(n),f=101n*BigInt(n);
  if(e+f+2n>BigInt(B.left))throw new Mix.Refusal('integer bit allocation');
  B.pay(Number(e+f+2n));
  let s=floorRoot(1n<<e,BigInt(b),B);
  let scale=integerPower(BigInt(c),100n,B);B.pay(1+Number(f)+scale.toString(2).length);
  let T=floorRoot(scale<<f,100n,B);
  return {s,T}
 }
 function calibratedFailure(M,q,n,a,b,c,cap,alphabet=3){
  let B=new Mix.Work(cap);
  try{
   let {s,T}=calibratedNumbers(n,a,b,c,B);
   if(n>12||s>BigInt(Number.MAX_SAFE_INTEGER)||T>BigInt(Number.MAX_SAFE_INTEGER))return {status:'UNKNOWN',stage:'finite host bound',work:cap-B.left};
   let z=recoverFailure(M,q,n,Number(s),Number(T),B.left,alphabet);B.pay(z.work);
   return {...z,calibration:{n,a,b,c,s:String(s),T:String(T)},work:cap-B.left}
  }catch(e){if(e instanceof Mix.Refusal||e instanceof RangeError)return {status:'UNKNOWN',stage:'calibration',work:cap-B.left};throw e}
 }
 function verifyCalibratedFailure(M,q,n,a,b,c,z,cap,alphabet=3){
  let B=new Mix.Work(cap),done=status=>({status,work:cap-B.left});
  try{
   let {s,T}=calibratedNumbers(n,a,b,c,B),v=z.calibration;
   if(!v||v.n!==n||v.a!==a||v.b!==b||v.c!==c||v.s!==String(s)||v.T!==String(T))return done('REJECTED');
   if(n>12||s>BigInt(Number.MAX_SAFE_INTEGER)||T>BigInt(Number.MAX_SAFE_INTEGER))return done('UNKNOWN');
   let p=verifyFailure(M,q,n,Number(s),Number(T),z,B.left,alphabet);B.pay(p.work);return done(p.status)
  }catch(e){if(e instanceof Mix.Refusal||e instanceof RangeError)return done('UNKNOWN');return done('REJECTED')}
 }
 function calibrationCampaign(){
  let rows=[],checks=0,peak=0;
  for(let n of [1,2,3,8,16,32,64,128])for(let a of [1,2,3])for(let b of [2,7,100,1000])for(let c of [1,3,17]){
   let B=new Mix.Work(1000000000000),z=calibratedNumbers(n,a,b,c,B),x=1n<<BigInt(a*n),y=BigInt(c)**100n<<BigInt(101*n);
   ck(z.s**BigInt(b)<=x&&(z.s+1n)**BigInt(b)>x&&z.T**100n<=y&&(z.T+1n)**100n>y,'independent root sandwich');checks++;peak=Math.max(peak,B.cap-B.left)
  }
  for(let n of [1,2])for(let [name,M] of [["reject",{step:(q,w,a)=>[-2,w,0,false]}],["timeout",{step:(q,w,a)=>[0,w,0,false]}],["accept",{step:(q,w,a)=>[-1,w,0,false]}]]){
   let z=calibratedFailure(M,1,n,1,100,1,50000000),v=verifyCalibratedFailure(M,1,n,1,100,1,z,50000000);
   ck(z.status==='WITNESS'&&v.status==='VERIFIED','calibrated failure');
   ck(verifyCalibratedFailure(M,1,n,1,99,1,z,50000000).status==='REJECTED','stale calibration');
   rows.push({n,name,status:z.status,failure:z.failure,calibration:z.calibration,work:z.work,replay:v.status})
  }
  return {checks,peak,rows}
 }

 function compileSamples(n,s,samples,B){
  B.pay(1+samples.length);
  const target=Object.freeze(samples.map(z=>Object.freeze([...z])));
  return compileBound(null,1,n,s,0,B,3,'samples',target)
 }
 function solveSamples(n,s,samples,B){return solveBound(compileSamples(n,s,samples,B),B)}
 // Global exact acquisition: project the existential counterexample
 // address and all gate auxiliaries out of the symbolic miter. The
 // retained CNF describes BAD selectors, not good selectors.

 // §59: keep the existing compact symbolic mismatch DAG quantified.
 // E selectors, A original address bits, E functional auxiliaries.
 // No elimination of the address into an expanded selector support.

 // §60: fixed-width canonical Cook bit word with selector-dependent
 // constants. Unary variable names match the original 3-bit codec.
 function mismatchCookTemplate(Q,B){
  const D=Q.D,tokens=[],pins=new Map(D.selectorInputs.map((v,i)=>[v,i]));
  const tok=t=>{B.pay(3);tokens.push(t>>2&1,t>>1&1,t&1)};
  const variable=v=>{tok(2);for(let i=1;i<v;i++)tok(1);tok(0)};
  const lit=l=>{if(l<0)tok(5);variable(Math.abs(l))};
  const clause=c=>{for(let l of c){tok(7);lit(l)}tok(3)}; // original foldr OR false
  const hole=(i,neg)=>{B.pay(3);tokens.push({i,neg},{i,neg:!neg},{i,neg:!neg})}; // 3 false=011, 4 true=100
  const pin=(v,i)=>{tok(7);tok(6);variable(v);hole(i,false);tok(6);tok(5);variable(v);hole(i,true)};
  for(let c of D.F){tok(6);clause(c)}
  for(let [v,i] of pins){tok(6);pin(v,i)}
  tok(4); // original foldr AND true; pins are explicit BooleanFormula expressions
  return {bits:tokens,width:pins.size}
 }
 function materializeTemplate(T,seed,B){
  B.pay(T.bits.length);return T.bits.map(v=>typeof v==='number'?v:Number(Boolean(seed>>BigInt(v.i)&1n)!==v.neg))
 }
 // Actual pinned inner SAT source, counterexample witness or checked
 // empty receipt. No timeout is used as a negative.
 function innerMismatch(Q,seed,B){
  const D=Q.D,F=D.F.concat(D.selectorInputs.map((v,i)=>[seed>>BigInt(i)&1n?v:-v]));
  B.pay(1+D.nv+F.reduce((a,c)=>a+1+c.length,0));
  let z=Mix.unitGeometrySolve(D.nv,F,Math.floor(B.left/2),'watched');B.pay(z.work);
  if(z.status==='EMPTY'){ck(Mix.verifyUnit(D.nv,F,z.receipt,B),'inner empty receipt');return false}
  if(z.status!=='WITNESS')return null;
  let x=BigInt(z.witness);B.pay(1+D.nv+F.reduce((a,c)=>a+1+c.length,0));ck(Mix.valid(F,x),'inner mismatch witness');
  return true
 }
 // Join actual incoming-bit source to the rejecting run of ONE fixed
 // finite SAT decision table on the canonical mismatch input template.
 // Correctness/totality at supplied clock is required externally;
 // timeout never counts as rejection.

 // Exact size-clock observation of the existing standard input-bearing
 // decider (preloaded canonical word, partial rule table). A missing
 // transition is an incomplete run, NOT an observed false decision.
 function compileStandardNestedOuter(Q,M,q,alphabet,T,abi,B){
  const W={...mismatchCookTemplate(Q,B),...abi};
  const table=seq(q).map(i=>seq(alphabet).map(a=>{
   B.pay();let z=M.step(i,a);
   if(z===null)return null;
   ck(Array.isArray(z)&&z.length===3&&Number.isInteger(z[0])&&z[0]>=0&&z[0]<q&&Number.isInteger(z[1])&&z[1]>=0&&z[1]<alphabet&&[-1,0,1].includes(z[2]),'standard rule table');
   return [...z,false]
  }));
  const D=compile({step:(i,a)=>table[i][a]},q,1,0,T,B,true,alphabet,'template-clock-nonaccept',W);
  let nv=Q.A.nv,map=new Map(D.inputs.map((v,i)=>[v,Q.A.inputs[i]])),F=Q.A.F.map(c=>[...c]);
  ck(D.inputs.length===Q.A.inputs.length,'standard selector interface');
  for(let v=1;v<=D.nv;v++){B.pay();if(!map.has(v))map.set(v,++nv)}
  for(let c of D.F){B.pay(1+c.length);F.push(c.map(l=>Math.sign(l)*map.get(Math.abs(l))))}
  return {F,nv,selectors:Q.A.inputs,W,tableau:D,map}
 }

 function standardNestedOuterCampaign(){
  const abi={blank:2,zero:0,one:1,initial:0,accept:1},
   reject={step(q,a){return [0,a,0]}},accept={step(q,a){return [1,a,0]}},missing={step(){return null}};
  const rows=[];
  for(let z of [{n:1,k:0,b:0,M:reject,want:'WITNESS'},{n:1,k:0,b:0,M:accept,want:'TABLEAU_EMPTY'},
      {n:1,k:0,b:0,M:missing,want:'TABLEAU_EMPTY'},{n:2,k:2,b:1,M:reject,want:'UNKNOWN'}]){
   let B=new Mix.Work(100000000),Q=compileQuantifiedMerge(z.n,0,{gates:[],out:0},BigInt(z.k),z.b,B);
   let q=solveStandardNestedOuter(Q,z.M,2,3,1,abi,B);
   ck(q.status===z.want,'standard outer candidate receiver');rows.push({n:z.n,k:z.k,b:z.b,status:q.status,reason:q.reason??null})
  }
  return rows
 }

 function standardTemplateCampaign(){
  let B=new Mix.Work(100000000),checks=0,counts={accept:0,nonaccept:0,incomplete:0},seed=60369;
  const rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/4294967296)*n);
  const W={width:3,bits:[{i:0,neg:false},1,{i:1,neg:true},0,{i:2,neg:false}],blank:2,zero:0,one:1,initial:1,accept:2};
  for(let trial=0;trial<24;trial++){
   let M=seq(3).map(()=>seq(3).map(()=>rnd(5)===0?null:[rnd(3),rnd(3),rnd(3)-1,false]));
   for(let T=0;T<=8;T++){
    let Z=compile({step:(q,a)=>M[q][a]},3,1,0,T,B,true,3,'template-clock-nonaccept',W);
    for(let x=0n;x<8n;x++){
     const bits=materializeTemplate(W,x,B),tape=new Map(bits.map((b,i)=>[i,b])),initial=W.initial;let h=0,q=initial,done=true;
     for(let t=0;t<T;t++){let z=M[q][tape.get(h)??W.blank];if(z===null){done=false;break}q=z[0];tape.set(h,z[1]);h+=z[2]}
     const outcome=!done?'incomplete':q===W.accept?'accept':'nonaccept';
     ck(Mix.valid(Z.F,Z.extend(x).x)===(outcome==='nonaccept'),'standard exact-clock symbolic replay');
     counts[outcome]++;checks++
    }
   }
  }
  return {checks,counts}
 }

 function compileNestedOuter(Q,M,q,alphabet,T,B){
  const W=mismatchCookTemplate(Q,B);
  const D=compile(snapshot(M,q,alphabet,B),q,1,0,T,B,true,alphabet,'template-reject',W);
  ck(D.inputs.length===Q.A.inputs.length,'selector interface');
  let nv=Q.A.nv,map=new Map(D.inputs.map((v,i)=>[v,Q.A.inputs[i]])),F=Q.A.F.map(c=>[...c]);
  for(let v=1;v<=D.nv;v++){B.pay();if(!map.has(v))map.set(v,++nv)}
  for(let c of D.F){B.pay(1+c.length);F.push(c.map(l=>Math.sign(l)*map.get(Math.abs(l))))}
  return {F,nv,selectors:Q.A.inputs,W,tableau:D,map}
 }

 // A bounded outer witness query can be consumed by the same original
 // checked SAT owner. The inner machine's exactness at T is a caller
 // proof obligation. A concrete candidate additionally gets a paid
 // independent inner mismatch replay before it is promoted.
 function solveNestedOuter(Q,M,q,alphabet,T,B,prefix=[]){
  return solveOuterTableau(Q,compileNestedOuter(Q,M,q,alphabet,T,B),B,prefix)
 }
 function solveStandardNestedOuter(Q,M,q,alphabet,T,abi,B,prefix=[]){
  return solveOuterTableau(Q,compileStandardNestedOuter(Q,M,q,alphabet,T,abi,B),B,prefix)
 }
 function solveOuterTableau(Q,Z,B,prefix){
  ck(prefix.length<=Z.selectors.length&&prefix.every(b=>b===0||b===1),'selector prefix');
  const F=Z.F.concat(prefix.map((b,i)=>[b?Z.selectors[i]:-Z.selectors[i]]));
  B.pay(1+prefix.length);
  let z=Mix.unitGeometrySolve(Z.nv,F,Math.floor(B.left/2),'watched');B.pay(z.work);
  if(z.status==='EMPTY'){
   ck(Mix.verifyUnit(Z.nv,F,z.receipt,B),'outer empty receipt');
   // Only a proof of inner total correctness justifies interpreting
   // this conditional negative as absence of a true merge.
   return {status:'TABLEAU_EMPTY'}
  }
  if(z.status!=='WITNESS')return {status:'UNKNOWN'};
  let x=BigInt(z.witness),seed=0n;B.pay(1+Z.nv+F.reduce((a,c)=>a+1+c.length,0));
  ck(Mix.valid(F,x),'actual outer source witness');
  for(let i=0;i<Z.selectors.length;i++){B.pay(Z.nv+1);if(x>>BigInt(Z.selectors[i]-1)&1n)seed|=1n<<BigInt(i)}
  const inner=innerMismatch(Q,seed,B);
  if(inner!==false)return {status:'UNKNOWN',reason:inner===true?'inner machine false rejection':'independent replay refused'};
  return {status:'WITNESS',seed:String(seed),code:Q.A.decode(x)}
 }
 function templateClockCampaign(){
  let B=new Mix.Work(10000000),checks=0,counts={reject:0,accept:0,timeout:0};
  const M={step(q,w,a){return a===2?[q?-2:-1,w,0,false]:[q^a,w,0,true]}};
  const W={width:2,bits:[{i:0,neg:false},1,{i:1,neg:true},0,{i:0,neg:false}]};
  for(let T=0;T<=W.bits.length+2;T++){
   let Z=compile(snapshot(M,2,3,B),2,1,0,T,B,true,3,'template-reject',W);
   for(let seed=0n;seed<4n;seed++){
    let bits=materializeTemplate(W,seed,B),want=T>bits.length?bits.reduce((a,b)=>a^b,0)?'reject':'accept':'timeout';
    let x=Z.extend(seed).x;
    ck(Mix.valid(Z.F,x)===(want==='reject'),'literal template rejection at exact clock');
    ck(Z.decode(x).seed===String(seed),'template selector readback');
    counts[want]++;checks++
   }
  }
  return {checks,counts}
 }


 // Independent finite nested decision reference: enumerate selectors
 // only, ask the checked original SAT receiver for a mismatch.
 function nestedDecisionReference(Q,prefix,B){
  const q=Q.selectors.length;ck(prefix.length<=q&&prefix.every(b=>b===0||b===1));
  let p=prefix.reduce((a,b,i)=>a|(BigInt(b)<<BigInt(i)),0n),unknown=false;
  for(let t=0n;t<1n<<BigInt(q-prefix.length);t++){
   B.pay(1+q+Q.A.nv+Q.A.F.reduce((a,c)=>a+1+c.length,0));
   let seed=p|(t<<BigInt(prefix.length));
   if(!Mix.valid(Q.A.F,Q.A.extend(seed).x))continue;
   let z=innerMismatch(Q,seed,B);
   if(z===false)return true;
   if(z===null)unknown=true;
  }
  return unknown?null:false
 }
 function nestedOuterCampaign(){
  const reject={step(q,w,a){return [-2,w,0,false]}},accept={step(q,w,a){return [-1,w,0,false]}};
  const cases=[
   {n:1,k:0,b:0,M:reject,T:1,want:'WITNESS'},
   {n:1,k:0,b:0,M:accept,T:1,want:'TABLEAU_EMPTY'},
   {n:1,k:0,b:0,M:reject,T:0,want:'TABLEAU_EMPTY'},
   {n:2,k:2,b:1,M:reject,T:1,want:'UNKNOWN'}
  ],rows=[];
  for(let z of cases){
   let B=new Mix.Work(100000000),Q=compileQuantifiedMerge(z.n,0,{gates:[],out:0},BigInt(z.k),z.b,B);
   let a=solveNestedOuter(Q,z.M,1,3,z.T,B);
   ck(a.status===z.want,'outer source refusal and replay '+JSON.stringify(a));rows.push({n:z.n,k:z.k,b:z.b,T:z.T,status:a.status,reason:a.reason??null})
  }
  let queries=0,checks=0,low=0,high=0;
  for(let n=1;n<=2;n++)for(let s=0;s<=1;s++)for(let k=0;k<2**n;k++)for(let b=0;b<2;b++){
   let B=new Mix.Work(100000000),Q=compileQuantifiedMerge(n,s,{gates:[],out:0},BigInt(k),b,B);
   let expected=quantifiedReference(Q,[],B),z=quantifiedSelfReduce(Q,nestedDecisionReference,B);
   ck(z.status!=='UNKNOWN'&&(z.status==='WITNESS')===expected,'nested inner SAT reference');
   if(expected){ck(standardAt(n,z.code,BigInt(k))===b&&seq(k).every(i=>standardAt(n,z.code,BigInt(i))===standardAt(n,{gates:[],out:0},BigInt(i))));low++}else high++;
   queries+=z.calls;checks++
  }
  return {checks,queries,low,high,rows}
 }

 // Independent AST construction for literal same-object syntax check:
 // original FixedWidthCNFToCookFormulaExact plus explicit Boolean
 // pin expressions. In particular not the shorter unit-clause codec.
 function originalMismatchBits(Q,seed){
  const V=v=>[2,v-1],lit=l=>l<0?[5,V(-l)]:V(l);
  const clauses=Q.D.F.map(c=>c.reduceRight((s,l)=>[7,lit(l),s],[3]));
  Q.D.selectorInputs.forEach((v,i)=>{let b=Boolean(seed>>BigInt(i)&1n);
   clauses.push([7,[6,V(v),[b?4:3]],[6,[5,V(v)],[b?3:4]]])});
  const root=clauses.reduceRight((s,c)=>[6,c,s],[4]),bits=[];
  const tok=t=>bits.push(t>>2&1,t>>1&1,t&1);
  function encode(f){tok(f[0]);if(f[0]===2){for(let i=0;i<f[1];i++)tok(1);tok(0)}
   else if(f[0]===5)encode(f[1]);else if(f[0]===6||f[0]===7){encode(f[1]);encode(f[2])}}
  encode(root);return bits
 }
 function nestedCampaign(){
  let checks=0,innerChecks=0,words=0,tableaux=0,templates=[];
  function evaluateCook(bits,x){
   let p=0;const t=()=>{ck(p+2<bits.length);let z=4*bits[p]+2*bits[p+1]+bits[p+2];p+=3;return z};
   function go(){let z=t();if(z===3||z===4)return z===4;if(z===2){let i=0,a;while((a=t())===1)i++;ck(a===0);return Boolean(x>>BigInt(i)&1n)}if(z===5)return !go();ck(z===6||z===7);let a=go(),b=go();return z===6?a&&b:a||b}
   let y=go();ck(p===bits.length,'canonical trailing bits');return y
  }
  for(let n=1;n<=2;n++)for(let s=0;s<=1;s++)for(let k=0;k<2**n;k++)for(let b=0;b<2;b++){
   let B=new Mix.Work(100000000),Q=compileQuantifiedMerge(n,s,{gates:[],out:0},BigInt(k),b,B),W=mismatchCookTemplate(Q,B);
   for(let seed=0n;seed<1n<<BigInt(W.width);seed++){
    let bits=materializeTemplate(W,seed,B),bad=false;words++;
    ck(bits.join('')===originalMismatchBits(Q,seed).join(''),'original fold and explicit pin syntax exact');
    for(let i=0;i<2**n;i++){
     let y=Q.D.extend(seed|(BigInt(i)<<BigInt(W.width))).x,truth=Mix.valid(Q.D.F,y);
     ck(evaluateCook(bits,y)===truth,'canonical mismatch word');checks++;bad||=truth
    }
    ck(innerMismatch(Q,seed,B)===bad,'actual pinned inner SAT decision');innerChecks++;
   }
  }
  // A fixed literal parity machine validates arbitrary-length input
  // template tableau and joins with the actual sample source. It is
  // NOT a SAT decider. Reject iff parity of the input word is odd.
  const M={step(q,w,a){return a===2?[q? -2:-1,w,0,false]:[q^a,w,0,true]}};
  for(let n=1;n<=2;n++){
   let B=new Mix.Work(100000000),Q=compileQuantifiedMerge(n,0,{gates:[],out:0},0n,0,B),W=mismatchCookTemplate(Q,B),Z=compileNestedOuter(Q,M,2,3,W.bits.length+1,B);
   for(let seed=0n;seed<1n<<BigInt(W.width);seed++){
    let bits=materializeTemplate(W,seed,B),d=Z.tableau.extend(seed),x=Q.A.extend(seed).x;
    for(let [v,w] of Z.map){B.pay();if(d.x>>BigInt(v-1)&1n)x|=1n<<BigInt(w-1)}
    ck(Mix.valid(Z.F,x)===(Mix.valid(Q.A.F,x)&&Boolean(bits.reduce((a,b)=>a^b,0))),'outer actual tableau join');tableaux++
   }
   templates.push({n,bits:W.bits.length,vars:Z.nv,clauses:Z.F.length})
  }
  return {checks,innerChecks,words,tableaux,templates}
 }

 function compileQuantifiedMerge(n,s,old,k,b,B){
  const A=compileSamples(n,s,[[k,b]],B),D=compile(null,1,n,s,0,B,true,3,'symbolic-merge',{old,k});
  ck(A.inputs.length===D.selectorInputs.length&&A.inputs.every((v,i)=>v===D.selectorInputs[i]),'shared selectors');
  ck(D.F.at(-1).length===1&&D.F.at(-1)[0]===D.badRoot,'actual mismatch assertion');
  let nv=A.nv,keep=new Set(A.inputs),map=new Map(D.selectorInputs.map((v,i)=>[v,A.inputs[i]]));
  for(let v=1;v<=D.nv;v++){B.pay();if(!map.has(v))map.set(v,++nv)}
  let F=A.F.map(c=>{B.pay(1+c.length);return [...c]});
  const rename=l=>Math.sign(l)*map.get(Math.abs(l));
  for(let c of D.F.slice(0,-1)){B.pay(1+c.length);F.push(c.map(rename))}
  F.push([-rename(D.badRoot)]);B.pay(2);
  let universal=D.address.map(v=>map.get(v)),U=new Set(universal),aux=[];
  for(let v=1;v<=nv;v++){B.pay();if(!keep.has(v)&&!U.has(v))aux.push(v)}
  function matrixWitness(seed,address){
   let x=A.extend(seed).x,y=D.extend(seed|(address<<BigInt(A.inputs.length))).x;
   for(let [v,w] of map){B.pay(nv+1);if(y&(1n<<BigInt(v-1)))x|=1n<<BigInt(w-1)}
   return x
  }
  return {A,D,F,nv,selectors:[...A.inputs],universal,aux,matrixWitness};
 }
 // Finite reference for the quantified decision receiver. UNKNOWN is
 // propagated by the shared Work meter, not treated as a negative.
 // A collapse-conditional fixed polynomial decision machine replaces
 // this enumeration; the query and self-reduction stay unchanged.
 function quantifiedReference(Q,prefix,B){
  const q=Q.selectors.length,N=1n<<BigInt(Q.universal.length);
  ck(prefix.length<=q&&prefix.every(b=>b===0||b===1));
  let p=prefix.reduce((a,b,i)=>a|(BigInt(b)<<BigInt(i)),0n);
  for(let tail=0n;tail<1n<<BigInt(q-prefix.length);tail++){
   B.pay(1+q);let seed=p|(tail<<BigInt(prefix.length)),ok=true;
   for(let address=0n;address<N;address++){
    B.pay(1+Q.nv+Q.F.reduce((a,c)=>a+1+c.length,0));
    if(!Mix.valid(Q.F,Q.matrixWitness(seed,address))){ok=false;break}
   }
   if(ok)return true;
  }
  return false
 }
 function quantifiedSelfReduce(Q,decide,B){
  let prefix=[],calls=1;B.pay();let first=decide(Q,prefix,B);
  if(first===null)return {status:'UNKNOWN',calls};
  if(!first)return {status:'EMPTY',calls};
  for(let i=0;i<Q.selectors.length;i++){
   B.pay(2+prefix.length);calls++;
   let yes=decide(Q,prefix.concat(0),B);
   if(yes===null)return {status:'UNKNOWN',calls};
   prefix.push(yes?0:1);
  }
  let seed=prefix.reduce((a,b,i)=>a|(BigInt(b)<<BigInt(i)),0n);
  B.pay(1+Q.A.nv);return {status:'WITNESS',calls,seed:String(seed),code:Q.A.decode(Q.A.extend(seed).x)}
 }
 function quantifiedCampaign(){
  let matrices=0,checks=0,queries=0,low=0,high=0,scales=[];
  for(let n=1;n<=3;n++)for(let s=0;s<=1;s++)for(let k=0;k<2**n;k++)for(let b=0;b<2;b++){
   let old={gates:[],out:0},B=new Mix.Work(100000000),Q=compileQuantifiedMerge(n,s,old,BigInt(k),b,B),exists=false;
   for(let seed=0n;seed<1n<<BigInt(Q.selectors.length);seed++){
    let code=Q.A.decode(Q.A.extend(seed).x),good=true;
    for(let i=0;i<2**n;i++){
     let expected=standardAt(n,code,BigInt(k))===b&&(i>=k||standardAt(n,code,BigInt(i))===standardAt(n,old,BigInt(i)));
     let x=Q.matrixWitness(seed,BigInt(i));ck(Mix.valid(Q.F,x)===expected,'quantified matrix original semantics');
     good&&=expected;checks++;
    }exists||=good;
   }
   let z=quantifiedSelfReduce(Q,quantifiedReference,B);queries+=z.calls;
   ck((z.status==='WITNESS')===exists,'quantified exact finite self reduction');
   if(exists){low++;ck(standardAt(n,z.code,BigInt(k))===b&&seq(k).every(i=>standardAt(n,z.code,BigInt(i))===standardAt(n,old,BigInt(i))))}else high++;
   matrices++;
  }
  for(let n of [8,16,32,64,128,256]){
   let B=new Mix.Work(100000000),Q=compileQuantifiedMerge(n,2,{gates:[],out:0},(1n<<BigInt(n))-1n,1,B);
   ck(Q.universal.length===n&&new Set([...Q.selectors,...Q.universal,...Q.aux]).size===Q.nv);
   scales.push({n,s:2,nv:Q.nv,clauses:Q.F.length,selectors:Q.selectors.length,universal:Q.universal.length,work:B.cap-B.left})
  }
  return {matrices,checks,queries,low,high,scales}
 }

 function compileGlobalMerge(n,s,old,k,b,B){
  const A=compileSamples(n,s,[[k,b]],B);
  const D=compile(null,1,n,s,0,B,true,3,'symbolic-merge',{old,k});
  ck(A.inputs.length===D.selectorInputs.length&&A.inputs.every((v,i)=>v===D.selectorInputs[i]),'shared original selectors');
  const keep=new Set(D.selectorInputs),elim=seq(D.nv).map(i=>i+1).filter(v=>!keep.has(v));
  const bad=Mix.projectCNF(D.nv,D.F,elim,B);
  let F=A.F.slice(),nv=A.nv,cert=[];
  // not(and bad clauses) iff some bad clause is falsified.
  // Witness t_j -> every literal of clause j is false.
  for(let c of bad.F){B.pay(1+c.length);let t=++nv;cert.push(t);for(let l of c){ck(keep.has(Math.abs(l)),'retained selector only');B.pay(3);F.push([-t,-l])}}
  B.pay(1+cert.length);F.push(cert);
  return {A,D,bad,F,nv};
 }
 function solveGlobalMerge(n,s,old,k,b,B){
  const C=compileGlobalMerge(n,s,old,k,b,B);
  let z=Mix.unitGeometrySolve(C.nv,C.F,Math.floor(B.left/2),'watched');B.pay(z.work);
  if(z.status==='EMPTY'){
   ck(Mix.verifyUnit(C.nv,C.F,z.receipt,B),'global merge empty replay');
   return {status:'EMPTY',peak:C.bad.peak,badClauses:C.bad.F.length};
  }
  if(z.status!=='WITNESS')return {status:'UNKNOWN',peak:C.bad.peak,badClauses:C.bad.F.length};
  let x=BigInt(z.witness);B.pay(1+C.nv+C.F.reduce((a,c)=>a+1+c.length,0)+C.bad.F.reduce((a,c)=>a+1+c.length,0));
  ck(Mix.valid(C.F,x)&&!Mix.valid(C.bad.F,x),'global selector compatibility');
  const p=C.A.decode(x);
  ck(p.gates.length<=s&&standardAt(n,p,k,B)===b,'global incoming bit');
  return {status:'WITNESS',gates:p.gates,out:p.out,peak:C.bad.peak,badClauses:C.bad.F.length};
 }

 // Functional gate auxiliaries are determined by selectors and address.
 // Project the address bits only, then encode reachable retained gates.
 function compileFactorMerge(n,s,old,k,b,B){
  const A=compileSamples(n,s,[[k,b]],B),D=compile(null,1,n,s,0,B,true,3,'symbolic-merge',{old,k});
  ck(A.inputs.length===D.selectorInputs.length&&A.inputs.every((v,i)=>v===D.selectorInputs[i]),'shared selectors');
  const G=Mix.factorDAG(D.inputs.length,B),map=new Map([[1,1]]);
  for(let i=0;i<D.inputs.length;i++){B.pay();map.set(D.inputs[i],i+2)}
  function convert(l){B.pay();let i=Math.abs(l),z=map.get(i);if(z===undefined){let q=D.nodes[i];ck(q,'undefined original gate');z=G.and(convert(q[0]),convert(q[1]));map.set(i,z)}return l>0?z:-z}
  const root=convert(D.badRoot),q=A.inputs.length,order=seq(n).map(i=>q+i+1);
  ck(D.address.length===n&&D.address.every((v,i)=>v===D.inputs[q+i]),'actual address choice order');
  const bad=G.project([root],order),badRoot=G.all(bad.factors);
  const enc=G.emit([-badRoot],A.inputs,1,A.nv);
  let F=A.F.concat(enc.F,enc.roots.map(l=>[l]));B.pay(1+A.F.length+enc.F.length+enc.roots.length);
  function badAt(x){let seed=0n;for(let i=0;i<q;i++){B.pay();if(x>>BigInt(A.inputs[i]-1)&1n)seed|=1n<<BigInt(i)}return G.evaluator(seed)(badRoot)}
  return {A,D,bad,badAt,F,nv:enc.nv,encodedClauses:enc.F.length,projectedChoices:n}
 }
 function solveFactorMerge(n,s,old,k,b,B){
  let C=compileFactorMerge(n,s,old,k,b,B),stats={peak:C.bad.peak,badClauses:C.encodedClauses,projectedChoices:C.projectedChoices};
  // Preserve the original fast watched route. If it refuses, use the
  // already exact projection-hybrid consumer on the SAME selector CNF.
  let z=Mix.unitGeometrySolve(C.nv,C.F,Math.floor(B.left/4),'watched');B.pay(z.work);
  if(z.status==='UNKNOWN'){
   stats.residualFallback=true;
   z=Mix.unitGeometrySolve(C.nv,C.F,Math.floor(B.left/2),'projection-hybrid');B.pay(z.work);
  }
  if(z.status==='EMPTY'){ck(Mix.verifyUnit(C.nv,C.F,z.receipt,B),'factor merge empty replay');return {status:'EMPTY',...stats}}
  if(z.status!=='WITNESS')return {status:'UNKNOWN',...stats};
  let x=BigInt(z.witness);B.pay(1+C.nv+C.F.reduce((a,c)=>a+1+c.length,0));ck(Mix.valid(C.F,x)&&!C.badAt(x),'factor selector');
  let p=C.A.decode(x);ck(p.gates.length<=s&&standardAt(n,p,k,B)===b,'factor original bit');
  return {status:'WITNESS',gates:p.gates,out:p.out,...stats}
 }

 
 // The same original selector/functional mismatch compiler, but with
 // affine-flat completion as a selectable exact decision arm.
 // All projections and independent miter/verification are still paid.
 function solveAffineFactorMerge(n,s,old,k,b,B){
  let C=compileFactorMerge(n,s,old,k,b,B),stats={peak:C.bad.peak,badClauses:C.encodedClauses,projectedChoices:C.projectedChoices};
  let z=Mix.unitGeometrySolve(C.nv,C.F,Math.floor(B.left/2),'affine-flat');B.pay(z.work);
  if(z.status==='EMPTY'){ck(Mix.verifyUnit(C.nv,C.F,z.receipt,B),'affine selector empty replay');return {status:'EMPTY',...stats}}
  if(z.status!=='WITNESS')return {status:'UNKNOWN',...stats};
  let x=BigInt(z.witness);B.pay(1+C.nv+C.F.reduce((a,c)=>a+1+c.length,0));ck(Mix.valid(C.F,x)&&!C.badAt(x),'affine factor selector');
  let p=C.A.decode(x);ck(p.gates.length<=s&&standardAt(n,p,k,B)===b,'original standard bit');
  return {status:'WITNESS',gates:p.gates,out:p.out,...stats}
 }

 function solveDemandFactorMerge(n,s,old,k,b,B){
  let C=compileFactorMerge(n,s,old,k,b,B),stats={peak:C.bad.peak,badClauses:C.encodedClauses,projectedChoices:C.projectedChoices};
  let z=Mix.unitGeometrySolve(C.nv,C.F,Math.floor(B.left/8),'demand-walk');B.pay(z.work);
  stats.demandHit=z.status==='WITNESS';
  if(z.status!=='WITNESS'){z=Mix.unitGeometrySolve(C.nv,C.F,Math.floor(B.left/2),'watched');B.pay(z.work)}
  if(z.status==='EMPTY'){ck(Mix.verifyUnit(C.nv,C.F,z.receipt,B),'demand selector exact fallback replay');return {status:'EMPTY',...stats}}
  if(z.status!=='WITNESS')return {status:'UNKNOWN',...stats};
  let x=BigInt(z.witness);B.pay(1+C.nv+C.F.reduce((a,c)=>a+1+c.length,0));ck(Mix.valid(C.F,x)&&!C.badAt(x),'demand factor selector');
  let p=C.A.decode(x);ck(p.gates.length<=s&&standardAt(n,p,k,B)===b,'original standard bit');
  return {status:'WITNESS',gates:p.gates,out:p.out,...stats}
 }

 return {solveStandardNestedOuter,standardNestedOuterCampaign,compileStandardNestedOuter,standardTemplateCampaign,nestedDecisionReference,nestedOuterCampaign,templateClockCampaign,solveNestedOuter,mismatchCookTemplate,materializeTemplate,innerMismatch,compileNestedOuter,nestedCampaign,compileQuantifiedMerge,quantifiedReference,quantifiedSelfReduce,quantifiedCampaign,solveDemandFactorMerge,solveAffineFactorMerge,calibrationCampaign,calibratedNumbers,calibratedFailure,verifyCalibratedFailure,floorRoot,compile,recover,compileTerminal,recoverTerminal,recoverFailure,verifyFailure,terminalRun,standardReplay,standardAt,compileSamples,solveSamples,compileGlobalMerge,solveGlobalMerge,compileFactorMerge,solveFactorMerge}
}
function campaign(K,Mix,tape,enumK){
 const seq=n=>Array.from({length:n},(_,i)=>i),ck=(x,m)=>{if(!x)throw Error(m||"campaign")};let seed=103369,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)},tables=0,descriptions=0,coverage=0,solver=[],maxVariables=0,maxClauses=0;
 function test(M,q,n,s,T,solve=false){
  let N=2**n,C=K.compile(M,q,n,s,T,new Mix.Work(100000000)),D=new Set(),hits=new Set();maxVariables=Math.max(maxVariables,C.nv);maxClauses=Math.max(maxClauses,C.F.length);
  for(let i=0;i<2**C.inputs.length;i++){let z=C.extend(BigInt(i)),p=C.decode(z.x),word=enumK.replay(n,p);ck(String(word)===p.word,"gate replay");
   let r=tape.run(M,word,N,T).rows.at(-1)[3]===-2;ck(z.reject===r&&Mix.valid(C.F,z.x)===r,"CNF original decision");
   D.add(word);if(r)hits.add(word);descriptions++}
  let E=enumK.tables(n,s).D;ck(D.size===E.size&&[...D].every(x=>E.has(x)),"complete circuit family");coverage+=D.size;tables++;
  if(solve){let z=K.recover(C,M,tape,N,T,3000000);if(z.status==="WITNESS")ck(hits.has(Number(z.word)),"solver witness");else if(z.status==="EMPTY")ck(!hits.size,"empty");solver.push({n,s,T,variables:C.nv,clauses:C.F.length,lowCircuitWords:D.size,actualHits:hits.size,status:z.status,work:z.work,...(z.replay===undefined?{}:{replay:z.replay})})}
 }
 for(let n of [1,2])for(let s of [0,1])for(let i=0;i<5;i++){let q=3,T=2**n+2,R=seq(q).map(()=>!!rnd(2)),A=seq(q).map(()=>seq(3).map(()=>seq(3).map(()=>[rnd(q+2)-2,rnd(3),rnd(3)-1])));test({read:q=>R[q],step:(q,v,x)=>A[q][v][x]},q,n,s,T,i<2)}
 for(let n of [1,2,3])for(let s of [0,1]){let N=2**n;
 test({read:()=>true,step:(q,v,x)=>x===2?[-2,v,0]:[q,x,x]},1,n,s,N+1,true);
 test({read:()=>true,step:(q,v,x)=>x===2?[-1,v,0]:[q,x,x]},1,n,s,N+1,true)}
 return {tables,descriptions,coverage,maxVariables,maxClauses,solver}
}
module.exports=kernel;module.exports.campaign=campaign;
if(require.main===module){let M=require('./check_pnp_mixed_source_certificate_20261129.js');console.log(JSON.stringify(process.argv[2]==='--calibration'?kernel(M).calibrationCampaign():campaign(kernel(M),M,require('./check_pnp_actual_tape_hyperfabric_20261130.js')(true),require('./check_pnp_mcsp_antichecker_reference_20261129.js')),null,2))}
