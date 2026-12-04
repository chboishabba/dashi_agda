// Section103: exact full bounded B2 circuit family joined to original machine clock.
function kernel(Mix){
 const seq=n=>Array.from({length:n},(_,i)=>i),ck=(x,m)=>{if(!x)throw Error(m||"endpoint")};
 function compile(M,q,n,s,T,B,terminal=false,alphabet=3){
  ck([q,n,s,T,alphabet].every(Number.isSafeInteger)&&q>0&&n>0&&n<=12&&s>=0&&T>=0&&alphabet>=3);
  const N=2**n,F=[[-1]],nodes=[null,null],memo=new Map(),inputs=[],zero=1,one=-1,offset=terminal?0:2;
  function add(c){B.pay(1+c.length);F.push(c)}
  function alloc(z){B.pay();nodes.push(z);return nodes.length-1}
  function input(){let x=alloc(null);inputs.push(x);return x}
  function and(a,b){if(a===zero||b===zero||a===-b)return zero;if(a===one||a===b)return b;if(b===one)return a;if(a>b)[a,b]=[b,a];let key=a+","+b;if(memo.has(key))return memo.get(key);let z=alloc([a,b]);memo.set(key,z);add([-z,a]);add([-z,b]);add([z,-a,-b]);return z}
  const or=(a,b)=>-and(-a,-b),all=L=>L.reduce(and,one);
  function mux(x,a,b){if(a===b)return a;return or(and(-x,a),and(x,b))}
  function choice(k){return seq(Math.ceil(Math.log2(k))).map(input)}
  function select(L,S){if(!S.length)return L[0];let A=L.concat(seq(2**S.length-L.length).map(()=>L.at(-1)));for(let x of S){let C=[];for(let j=0;j<A.length;j+=2)C.push(mux(x,A[j],A[j+1]));A=C}return A[0]}
  const choices=seq(s).map(i=>({a:choice(n+offset+i),b:choice(n+offset+i),op:seq(terminal?2:4).map(input)})),out=choice(n+offset+s);
  let words=seq(N).map(i=>{let V=[...(terminal?[]:[zero,one]),...seq(n).map(j=>i>>j&1?one:zero)];for(let c of choices){let a=select(V,c.a),b=select(V,c.b);V.push(terminal?select([and(a,b),or(a,b),-a],c.op):select(c.op,[b,a]))}return select(V,out)});
  let Q=new Map([["0,0,0",{h:0,p:0,s:0,w:one}]]),V=new Map(),R=zero,A=zero;
  const blank=()=>seq(alphabet).map(i=>i===2?one:zero);
  for(let t=0;t<T&&Q.size;t++){
   let next=new Map(),H=new Map(),W=new Map();
   for(let {h,p,s,w} of Q.values()){
    B.pay();if(w===zero)continue;H.set(h,or(H.get(h)??zero,w));if(!W.has(h))W.set(h,seq(alphabet).map(()=>zero));
    let read=(terminal||M.read(s))&&p<N,D=read?[-words[p],words[p],zero]:[zero,zero,one],C=V.get(h)??blank();
    for(let v=0;v<alphabet;v++)for(let i=0;i<3;i++){let f=all([w,C[v],D[i]]);if(f===zero)continue;
     let z=M.step(s,v,i);ck(Array.isArray(z)&&z.length===(terminal?4:3)&&Number.isInteger(z[0])&&z[0]>=-2&&z[0]<q&&Number.isInteger(z[1])&&z[1]>=0&&z[1]<alphabet&&[-1,0,1].includes(z[2])&&(!terminal||typeof z[3]==='boolean'),"total transition table");
     let [r,a,j,take]=z;W.get(h)[a]=or(W.get(h)[a],f);if(r===-2){R=or(R,f);continue}if(r===-1){if(terminal)A=or(A,f);continue}
     let k=terminal?h+j:Math.max(0,h+j),u=p+Number(terminal?(take&&p<N):read),id=[k,u,r].join(",");ck(Math.abs(k)<=T);
     next.set(id,{h:k,p:u,s:r,w:or(next.get(id)?.w??zero,f)});
    }
   }
   for(let [h,v] of H){let C=V.get(h)??blank();V.set(h,C.map((a,i)=>or(and(a,-v),W.get(h)[i])))}
   Q=next;
  }
  add([terminal?-A:R]);const nv=nodes.length-1;
  function get(x,z){return Number((x>>BigInt(Math.abs(z)-1))&1n)===Number(z>0)}
  function extend(seed){let x=0n;for(let j=0;j<inputs.length;j++)if(seed>>BigInt(j)&1n)x|=1n<<BigInt(inputs[j]-1);for(let j=2;j<nodes.length;j++){let a=nodes[j];if(a&&a.every(z=>get(x,z)))x|=1n<<BigInt(j-1)}return terminal?{x,reject:get(x,R),accept:get(x,A),timeout:!get(x,R)&&!get(x,A),bad:!get(x,A)}:{x,reject:get(x,R)}}
  function decode(x){function num(S){return S.reduce((a,v,i)=>a+(get(x,v)?2**i:0),0)}let gates=choices.map((c,i)=>{let a=Math.min(num(c.a),n+offset-1+i),b=Math.min(num(c.b),n+offset-1+i),op=terminal?[8,14,3,3][num(c.op)]:num(c.op);return [op,a,terminal&&op===3?a:b]}),o=Math.min(num(out),n+offset-1+s),word=words.reduce((a,z,i)=>a|(BigInt(get(x,z))<<BigInt(i)),0n);return {gates,out:o,word:String(word)}}
  function encode(p){ck(p.gates.length<=s&&p.out>=0&&p.out<n+offset+p.gates.length,"code size");let seed=0n,j=0;
   function put(v,w){ck(Number.isSafeInteger(v)&&v>=0&&v<2**w,"code field");seed|=BigInt(v)<<BigInt(j);j+=w}
   for(let i=0;i<s;i++){let [op,a,b]=p.gates[i]??[terminal?8:0,0,0];ck(a>=0&&a<n+offset+i&&b>=0&&b<n+offset+i);if(terminal)ck(op===8||op===14||(op===3&&a===b),"standard gate");put(a,choices[i].a.length);put(b,choices[i].b.length);put(terminal?[8,14,3].indexOf(op):op,terminal?2:4)}
   put(p.out,out.length);ck(j===inputs.length);return seed}
  return {F,nv,inputs,extend,decode,encode,work:B.cap-B.left};
 }
 function recover(C,M,tape,N,T,cap){let z=Mix.unitGeometrySolve(C.nv,C.F,cap,"watched");if(z.status==="EMPTY"){try{let B=new Mix.Work(cap);ck(Mix.verifyUnit(C.nv,C.F,z.receipt,B),"independent empty replay");return {status:"EMPTY",work:z.work,replay:cap-B.left}}catch(e){if(e instanceof Mix.Refusal)return {status:"UNKNOWN",reason:"replay cap",work:z.work};throw e}}if(z.status!=="WITNESS")return {status:z.status,work:z.work??null};let x=BigInt(z.witness);ck(Mix.valid(C.F,x),"original CNF");let p=C.decode(x),n=Math.log2(N),word=0n;for(let j=0;j<N;j++){let V=[0,1,...seq(n).map(i=>j>>i&1)];for(let [op,a,b] of p.gates){ck(a<V.length&&b<V.length&&a>=0&&b>=0&&op>=0&&op<16);V.push(op>>(2*V[a]+V[b])&1)}if(V[p.out])word|=1n<<BigInt(j)}ck(String(word)===p.word,"independent B2 replay");ck(tape.run(M,i=>Number(BigInt(p.word)>>BigInt(i)&1n),N,T).rows.at(-1)[3]===-2,"literal reject");return {status:"WITNESS",...p,work:z.work??null}}
 // Literal terminal replay independent of symbolic transition DAG.
 function terminalRun(M,n,w,T){let p=0,h=0,q=0,V=new Map();for(let t=0;t<T&&q>=0;t++){let [r,a,d,c]=M.step(q,V.get(h)??2,p<2**n?Number(w>>BigInt(p)&1n):2);V.set(h,a);h+=d;p+=Number(c&&p<2**n);q=r}return q===-1?'accept':q===-2?'reject':'timeout'}
 function standardReplay(n,C){let word=0n;for(let i=0;i<2**n;i++){let V=seq(n).map(j=>i>>j&1);for(let [op,a,b] of C.gates){ck(a>=0&&b>=0&&a<V.length&&b<V.length&&(op===8||op===14||(op===3&&a===b)),"original standard gate");V.push(op>>(2*V[a]+V[b])&1)}ck(C.out>=0&&C.out<V.length);word|=BigInt(V[C.out])<<BigInt(i)}return word}
 function recoverTerminal(C,M,n,s,T,cap){
  let z=Mix.unitGeometrySolve(C.nv,C.F,cap,"watched");
  if(z.status==="EMPTY"){try{let B=new Mix.Work(cap);ck(Mix.verifyUnit(C.nv,C.F,z.receipt,B),"independent empty replay");return {status:"EMPTY",work:z.work,replay:cap-B.left}}catch(e){if(e instanceof Mix.Refusal)return {status:"UNKNOWN",reason:"replay cap",work:z.work};throw e}}
  if(z.status!=="WITNESS")return {status:z.status,work:z.work??null};
  let x=BigInt(z.witness);ck(Mix.valid(C.F,x),"original CNF");let p=C.decode(x);ck(p.gates.length<=s,"original gate cap");
  let w=standardReplay(n,p);ck(String(w)===p.word,"independent standard replay");
  let outcome=terminalRun(M,n,w,T);ck(outcome!=="accept","literal low failure");
  return {status:"WITNESS",...p,outcome,work:z.work??null}
 }
 return {compile,recover,compileTerminal:(M,q,n,s,T,B,alphabet=3)=>compile(M,q,n,s,T,B,true,alphabet),recoverTerminal,terminalRun,standardReplay}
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
if(require.main===module){let M=require('./check_pnp_mixed_source_certificate_20261129.js');console.log(JSON.stringify(campaign(kernel(M),M,require('./check_pnp_actual_tape_hyperfabric_20261130.js')(true),require('./check_pnp_mcsp_antichecker_reference_20261129.js')),null,2))}
