// Section100: actual-clock backward product-domain rejection certificate and independent forward verifier.
function kernel(){
 const seq=n=>Array.from({length:n},(_,i)=>i),ck=(v,m)=>{if(!v)throw Error(m||"rectangle")},set=a=>[...new Set(a)].sort((a,b)=>a-b);
 // Partial fixture tables are not authority for missing transitions.
 function step(M,q,s,v,x){if(s<0||s>=q)return null;try{let z=M.step(s,v,x);return Array.isArray(z)&&z.length===3&&Number.isInteger(z[0])&&z[0]>=-2&&z[0]<q&&[0,1,2].includes(z[1])&&[-1,0,1].includes(z[2])?z:null}catch(e){return null}}
 function produce(tape,M,q,N,T,x,order=0){
  const rows=tape.run(M,i=>Number(x>>BigInt(i)&1n),N,T).rows;if(rows.at(-1)[3]!==-2)return {status:"UNKNOWN"};
  let H=Array(T+1).fill(2),actual=[];
  for(let t=0;t<rows.length-1;t++){let [_,h,p,s]=rows[t],b=rows[t+1],z=b[2]>p?Number(x>>BigInt(p)&1n):2;actual.push([s,H[h],z]);H[h]=M.step(s,H[h],z)[1]}
  let Q=[-2],V=seq(T+1).map(()=>[0,1,2]),pin=Array(N).fill(-1),freed=0,work=0;
  for(let t=actual.length-1;t>=0;t--){
   let [_,h,p]=rows[t],b=rows[t+1],read=b[2]>p,[s,v,z]=actual[t],A=[s],D=[v],I=[z],goalQ=Q,goalV=V[h];
   function good(A,D,I){for(let a of A)for(let d of D)for(let i of I){work++;if(Number(M.read(a)&&p<N)!==Number(read))return false;let u=step(M,q,a,d,i);if(!u)return false;let [r,w,j]=u;if(Math.max(0,h+j)!==b[1]||!goalQ.includes(r)||!goalV.includes(w))return false}return true}
   ck(good(A,D,I),"actual lies in goal");
   const enlarge={i:()=>{if(read&&good(A,D,[0,1]))I=[0,1]},q:()=>{for(let a=0;a<q;a++)if(!A.includes(a)&&good(A.concat([a]),D,I))A.push(a)},v:()=>{for(let d=0;d<3;d++)if(!D.includes(d)&&good(A,D.concat([d]),I))D.push(d)}};
   for(let k of ["iqv","qiv","viq"][order])enlarge[k]();
   if(read){if(I.length===1)pin[p]=I[0];else freed++}Q=set(A);V[h]=set(D)
  }
  ck(Q.includes(0)&&V.every(a=>a.includes(2)),"initial");
  let one=pin.filter(i=>i===1).length,zero=pin.filter(i=>i===0).length,fill=Number(zero<one),word=pin.reduce((a,b,i)=>a|(BigInt(b===-1?fill:b)<<BigInt(i)),0n);
  return {status:"WITNESS",pin,trajectory:rows.map(r=>[r[1],r[2]]),word:String(word),patch:Math.min(one,zero),fill,pins:one+zero,freed,work}
 }
 // Independent forward verifier: propagate Cartesian overapproximations.
 // The backward domains and the claimed pin/patch counts are not trusted.
 function verify(M,q,N,T,R){
  if(R.status!=="WITNESS"||R.pin.length!==N||R.pin.some(i=>![-1,0,1].includes(i))||!R.trajectory.length||R.trajectory.length>T+1||R.trajectory[0][0]!==0||R.trajectory[0][1]!==0)return false;
  let Q=[0],V=seq(T+1).map(()=>[2]);
  for(let t=0;t<R.trajectory.length-1;t++){
   let [h,p]=R.trajectory[t],[j,u]=R.trajectory[t+1];if(!Number.isInteger(h)||h<0||h>T||!Number.isInteger(j)||j<0||j>T||!Number.isInteger(p)||p<0||p>N||!Number.isInteger(u)||u<p||u>Math.min(p+1,N))return false;
   let read=u===p+1,I=read?(R.pin[p]===-1?[0,1]:[R.pin[p]]):[2],Q1=[],V1=[];
   for(let s of Q)for(let v of V[h])for(let x of I){if(s<0||s>=q||Number(M.read(s)&&p<N)!==Number(read))return false;let z=step(M,q,s,v,x);if(!z)return false;let [r,w,d]=z;if(Math.max(0,h+d)!==j)return false;Q1.push(r);V1.push(w)}
   Q=set(Q1);V[h]=set(V1)
  }
  if(Q.length!==1||Q[0]!==-2)return false;
  if(typeof R.word!=="string"||!/^[0-9]+$/.test(R.word))return false;let x=BigInt(R.word);return x<(1n<<BigInt(N))&&R.pin.every((p,i)=>p===-1||Number(x>>BigInt(i)&1n)===p)
 }
 return {produce,verify}
}
function campaign(K,tape,sweep,cut){
 const seq=n=>Array.from({length:n},(_,i)=>i),ck=(x,m)=>{if(!x)throw Error(m||"campaign")};let seed=100370,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)},machines=0,words=0,rejects=0,certs=0,completions=0,mutants=0,controls=[];
 function test(N,T,M,q,name){
  let maxPins=0,minPins=N,maxPatch=0,maxCut=0,pinSum=0,nn=0;
  for(let x=0;x<2**N;x++){
   let run=tape.run(M,i=>x>>i&1,N,T);words++;let reject=run.rows.at(-1)[3]===-2;
   let R=[0,1,2].map(o=>K.produce(tape,M,q,N,T,BigInt(x),o));if(!reject){ck(R.every(z=>z.status==="UNKNOWN"));continue}
   rejects++;for(let z of R){ck(K.verify(M,q,N,T,z),"verify");ck(tape.run(M,i=>Number(BigInt(z.word)>>BigInt(i)&1n),N,T).rows.at(-1)[3]===-2);certs++;
    for(let y=0;y<2**N;y++)if(z.pin.every((p,i)=>p===-1||(y>>i&1)===p)){let v=tape.run(M,i=>y>>i&1,N,T);ck(v.rows.at(-1)[3]===-2&&JSON.stringify(v.rows.map(r=>[r[1],r[2]]))===JSON.stringify(z.trajectory),"all completions");completions++}
   }
   let z=R.reduce((a,b)=>a.patch<b.patch?a:a.patch>b.patch?b:a.pins<=b.pins?a:b);maxPins=Math.max(maxPins,z.pins);minPins=Math.min(minPins,z.pins);maxPatch=Math.max(maxPatch,z.patch);pinSum+=z.pins;nn++;
   let bad={...z,trajectory:z.trajectory.map(a=>a.slice())};bad.trajectory[0][0]=1;ck(!K.verify(M,q,N,T,bad));mutants++;
   if(z.pins){let i=z.pin.findIndex(p=>p!==-1),bad={...z,pin:z.pin.slice()};bad.pin[i]=1-bad.pin[i];ck(!K.verify(M,q,N,T,bad));mutants++}
   if(name!=="random"&&x===0){let g=cut.build(tape,M,N,T,x);maxCut=Math.max(...cut.optimal(g.G).loads)}
  }
  machines++;if(name!=="random")controls.push({name,N,T,rejects:nn,minPins:nn?minPins:null,maxPins,maxPatch,pinSum,maxPhysicalCut:maxCut})
 }
 for(let N of [2,3,4,5])for(let i=0;i<12;i++){
  let q=3,T=N+5,R=seq(q).map(()=>!!rnd(2)),A=seq(q).map(()=>seq(3).map(()=>seq(3).map(()=>[rnd(q+2)-2,rnd(3),rnd(3)-1])));test(N,T,{read:s=>R[s],step:(s,v,x)=>A[s][v][x]},q,"random")
 }
 for(let N of [4,8]){
  test(N,N+1,{read:()=>true,step:(s,v,x)=>x===2?[-2,v,0]:[s^x,x,0]},2,"discarded parity and writes");
  test(N,N+1,{read:()=>true,step:(s,v,x)=>x===2?[s?-2:-1,v,0]:[s^x,x,0]},2,"live parity");
  for(let k of [1,2,3]){let q=2,rules=seq(k).map(()=>seq(N).map(()=>seq(q).map(s=>seq(2).map(v=>[s^v,v])))),C=sweep.compile(N,q,rules,[true,true]);test(N,N*(k+1),C.machine(),N+N*k*q,"reject-all sweep")}
 }
 return {machines,words,rejects,certs,completions,mutants,controls}
}
module.exports=kernel();module.exports.campaign=campaign;
if(require.main===module)console.log(JSON.stringify(campaign(module.exports,require('./check_pnp_actual_tape_hyperfabric_20261130.js')(true),require('./check_pnp_section97_sweep_hitting_20261202.js'),require('./check_pnp_section99_optimal_owner_cuts_20261202.js')),null,2));
