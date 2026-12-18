// Section102: exact nonlinear trace indicator with backward consumer demand.
function globalBall(Mix,M,q,N,T,d,b,B){
 const seq=n=>Array.from({length:n},(_,i)=>i),wt=a=>{let n=0;while(a){a&=a-1n;n++}return n},ck=(x,m)=>{if(!x)throw Error(m||"global ball")};
 ck([q,N,T,d].every(Number.isSafeInteger)&&q>0&&N>0&&T>=0&&d>=0);b=BigInt(b);ck(b>=0n&&b<(1n<<BigInt(N)));
 let Q=new Map([["0,0,0",{h:0,p:0,s:0,P:new Set([0n])}]]),V=new Map(),R=new Set(),peak=1,frontier=1,omitted=0,steps=0,transitions=0;
 const zero=()=>new Set(),one=()=>new Set([0n]),blank=()=>[zero(),zero(),one()],limit=N+1;
 function toggle(S,a){B.pay(limit);if(wt(a)>d){omitted++;return}if(S.has(a))S.delete(a);else S.add(a)}
 function add(S,P){for(let a of P)toggle(S,a)}
 function prod(A,C){let S=zero();for(let a of A)for(let c of C)toggle(S,a|c);return S}
 function out(status,reason,extra={}){return {status,reason,background:String(b),radius:d,steps,transitions,peak,frontier,omitted,work:B.cap-B.left,...extra}}
 try{
  B.pay(1+N);
  for(let t=0;t<T&&Q.size;t++){
   let Q1=new Map(),W=new Map(),H=new Map();
   for(let {h,p,s,P} of Q.values()){
    B.pay();if(!P.size)continue;
    if(!H.has(h))H.set(h,zero());add(H.get(h),P);if(!W.has(h))W.set(h,seq(3).map(zero));
    let read=M.read(s)&&p<N,x=1n<<BigInt(p),v=Number(b>>BigInt(p)&1n),D=read?(d===0?(v?[zero(),one(),zero()]:[one(),zero(),zero()]):(v?[new Set([x]),new Set([0n,x]),zero()]:[new Set([0n,x]),new Set([x]),zero()])):blank(),C=V.get(h)??blank();
    for(let a=0;a<3;a++)for(let i=0;i<3;i++){
     B.pay();if(!C[a].size||!D[i].size)continue;
     let F=prod(prod(P,C[a]),D[i]);if(!F.size)continue;let z;
     try{z=M.step(s,a,i)}catch(e){return out("UNKNOWN","undefined transition")}
     if(!Array.isArray(z)||z.length!==3||!Number.isInteger(z[0])||z[0]<-2||z[0]>=q||![0,1,2].includes(z[1])||![-1,0,1].includes(z[2]))return out("UNKNOWN","invalid transition");
     transitions++;let [r,w,j]=z;add(W.get(h)[w],F);
     if(r===-2){add(R,F);continue}if(r===-1)continue;
     let k=Math.max(0,h+j),u=p+Number(read);if(k>T)return out("UNKNOWN","space");let id=[k,u,r].join(",");
     if(!Q1.has(id))Q1.set(id,{h:k,u,p:u,s:r,P:zero()});add(Q1.get(id).P,F)
    }
   }
   for(let [h,A] of H){let keep=one();add(keep,A);let C=V.get(h)??blank(),D=W.get(h).map((P,i)=>{let S=prod(C[i],keep);add(S,P);return S});V.set(h,D);for(let P of D)peak=Math.max(peak,P.size)}
   Q=new Map([...Q1].filter(([k,z])=>z.P.size));for(let {P} of Q.values())peak=Math.max(peak,P.size);peak=Math.max(peak,R.size);frontier=Math.max(frontier,Q.size);steps++;
  }
  let P=[...R].sort((a,b)=>wt(a)-wt(b)||(a<b?-1:a>b?1:0));if(!P.length)return out("NO_BALL_REJECT",null,{polynomial:[]});let y=P[0];return out("WITNESS",null,{polynomial:P.map(String),word:String(y^b),patch:wt(y)});
 }catch(e){if(e instanceof Mix.Refusal)return out("UNKNOWN","cap");throw e}
}
function kernel(Mix){
 const seq=n=>Array.from({length:n},(_,i)=>i),ck=(x,m)=>{if(!x)throw Error(m||"trace ANF")},wt=a=>{let n=0;while(a){a&=a-1n;n++}return n},val=(P,x)=>P.reduce((a,m)=>a^Number((m&x)===m),0);
 function compile(M,q,N,T,traj,degree,B,live=true,ball=null){
  const one=()=>new Set([0n]),zero=()=>new Set(),ind=(k,j)=>seq(k).map(i=>i===j?one():zero()),limit=1+N;
  let peak=0,maxDegree=0,cancel=0,dead=0,omitted=0;
  const bg=ball===null?0n:BigInt(ball);if(bg<0n||bg>=(1n<<BigInt(N)))return {status:'UNKNOWN',reason:'background'};
  const out=(status,reason,extra={})=>({status,reason,peak,maxDegree,cancel,dead,work:B.cap-B.left,...extra});
  function toggle(S,a){B.pay(limit);if(ball!==null&&wt(a)>degree){omitted++;return}if(S.has(a)){S.delete(a);cancel++}else S.add(a)}
  function prod(A,C){let S=zero();for(let a of A)for(let b of C)toggle(S,a|b);return S}
  function bound(S){peak=Math.max(peak,S.size);for(let a of S){B.pay(limit);let d=wt(a);maxDegree=Math.max(maxDegree,d);if(d>degree)return false}return true}
  if(!Array.isArray(traj)||traj.length<2||traj.length>T+1||String(traj[0])!=="0,0")return out("UNKNOWN","trajectory");
  for(let t=0;t<traj.length-1;t++){let [h,p]=traj[t],[j,u]=traj[t+1];if(![h,p,j,u].every(Number.isSafeInteger)||h<0||j<0||h>T||j>T||p<0||p>N||u<p||u>Math.min(p+1,N))return out("UNKNOWN","trajectory")}
  const last=traj.length-2;
  function local(t,s,v,x,keep){
   const [h,p]=traj[t],[j,u]=traj[t+1];if(Number(M.read(s)&&p<N)!==u-p)return null;
   try{let z=M.step(s,v,x);if(!Array.isArray(z)||z.length!==3||!Number.isInteger(z[0])||z[0]<-2||z[0]>=q||![0,1,2].includes(z[1])||![-1,0,1].includes(z[2])||Math.max(0,h+z[2])!==j||(t===last?z[0]!==-2:z[0]<0))return null;return [z[0]+2,keep?z[1]:0]}catch(e){return null}
  }
  try{
   let need=[],keep=[],D=new Set();
   for(let t=last;t>=0;t--){let [h,p]=traj[t],read=traj[t+1][1]>p,k=!live||D.has(h),n=!live;keep[t]=k;
    for(let s=0;s<q;s++)for(let x of read?[0,1]:[2]){B.pay(3);let a=JSON.stringify(local(t,s,0,x,k));if(a!==JSON.stringify(local(t,s,1,x,k))||a!==JSON.stringify(local(t,s,2,x,k)))n=true}
    need[t]=n;if(n)D.add(h);else D.delete(h);if(!k)dead++;
   }
   let Q=ind(q+2,2),V=new Map();
   for(let t=0;t<=last;t++){
    let [h,p]=traj[t],read=traj[t+1][1]>p,X=read?(ball!==null&&degree===0?ind(3,Number(bg>>BigInt(p)&1n)):(bg>>BigInt(p)&1n?[new Set([1n<<BigInt(p)]),new Set([0n,1n<<BigInt(p)]),zero()]:[new Set([0n,1n<<BigInt(p)]),new Set([1n<<BigInt(p)]),zero()])):ind(3,2),C=need[t]?(V.get(h)??ind(3,2)):ind(3,2),Q1=seq(q+2).map(zero),C1=seq(3).map(zero);
    for(let s=0;s<q;s++)for(let v=0;v<3;v++)for(let x=0;x<3;x++){
     B.pay();if(!Q[s+2].size||!C[v].size||!X[x].size)continue;let z=local(t,s,v,x,keep[t]);if(!z)continue;
     let P=prod(prod(Q[s+2],C[v]),X[x]);for(let m of P){toggle(Q1[z[0]],m);if(keep[t])toggle(C1[z[1]],m)}
    }
    if(Q1.some(P=>!bound(P))||(keep[t]&&C1.some(P=>!bound(P))))return out("UNKNOWN","degree");
    Q=Q1;if(keep[t])V.set(h,C1);else V.delete(h)
   }
   let P=[...Q[0]].sort((a,b)=>wt(a)-wt(b)||(a<b?-1:a>b?1:0));
   if(!P.length)return out(ball===null?"EMPTY_TRACE":"NO_BALL_REJECT",null,{polynomial:[],trajectory:traj,live,...(ball===null?{}:{background:String(bg),radius:degree,omitted})});
   let x=P[0];ck(val(P,x)===1);
   return out("WITNESS",null,{polynomial:P.map(String),word:String(x^bg),patch:wt(x),trajectory:traj,live,...(ball===null?{}:{background:String(bg),radius:degree,omitted})});
  }catch(e){if(e instanceof Mix.Refusal)return out("UNKNOWN","cap");throw e}
 }
 function produce(tape,M,q,N,T,x,d,cap,live=true,ball=null){let r=tape.run(M,i=>Number(x>>BigInt(i)&1n),N,T);if(r.rows.at(-1)[3]!==-2)return {status:"UNKNOWN",reason:"nonreject"};return compile(M,q,N,T,r.rows.map(z=>[z[1],z[2]]),d,new Mix.Work(cap),live,ball)}
 function verify(M,q,N,T,R,d,cap){if(R.status!=="WITNESS")return false;let z=compile(M,q,N,T,R.trajectory,d,new Mix.Work(cap),R.live===true,R.background??null);return z.status==="WITNESS"&&z.word===R.word&&JSON.stringify(z.polynomial)===JSON.stringify(R.polynomial)}
 return {produce,compile,verify,val,wt,global:(M,q,N,T,d,b,cap)=>globalBall(Mix,M,q,N,T,d,b,new Mix.Work(cap))}
}
function campaign(K,A,tape,Mix){
 const seq=n=>Array.from({length:n},(_,i)=>i),ck=(x,m)=>{if(!x)throw Error(m||"campaign")};
 let seed=102369,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)},fixtures=0,certs=0,points=0,mutants=0,controls=[];
 const machine={read:()=>true,step(s,v,x){let p=s&1;if(x===2)return [p?-2:-1,2,0];if(s<2)return [2+2*x+p,2,0];return [p^((s>>1)-1)*x,2,0]}};
 function test(M,q,N,T,anchors,name){let rank=0,patch=0,terms=0,n=0,d=0;for(let x of anchors){let r=tape.run(M,i=>Number(x>>BigInt(i)&1n),N,T),z=K.produce(tape,M,q,N,T,x,N,50000000);if(r.rows.at(-1)[3]!==-2){ck(z.status==="UNKNOWN");continue}
  ck(z.status==="WITNESS"&&K.verify(M,q,N,T,z,N,50000000),"replay");certs++;n++;let P=z.polynomial.map(BigInt);patch=Math.max(patch,z.patch);terms=Math.max(terms,P.length);d=Math.max(d,...P.map(K.wt));
  ck(tape.run(M,i=>Number(BigInt(z.word)>>BigInt(i)&1n),N,T).rows.at(-1)[3]===-2);
  if(N<=8)for(let y=0;y<2**N;y++){let rr=tape.run(M,i=>y>>i&1,N,T),same=JSON.stringify(rr.rows.map(z=>[z[1],z[2]]))===JSON.stringify(z.trajectory);ck(K.val(P,BigInt(y))===Number(same&&rr.rows.at(-1)[3]===-2),"literal path");points++}
  ck(!K.verify(M,q,N,T,{...z,polynomial:[]},N,50000000));mutants++;
  if(name==="pair AND parity"){let b=A.produce(tape,M,q,N,T,x,50000000,true);ck(b.status==="WITNESS"&&b.rank>=N/2);rank=Math.max(rank,b.rank);ck(z.patch===2&&P.length===N/2&&P.every(p=>K.wt(p)===2))}
 }fixtures++;if(name!=="random")controls.push({name,N,certs:n,rank,patch,terms,degree:d})}
 for(let N of [2,4,8,16,32,64])test(machine,6,N,N+1,N<=8?seq(2**N).map(BigInt):[3n,3n<<BigInt(N-2)],"pair AND parity");
 for(let N of [2,3,4,5])for(let i=0;i<20;i++){let q=3,T=N+4,R=seq(q).map(()=>!!rnd(2)),S=seq(q).map(()=>seq(3).map(()=>seq(3).map(()=>[rnd(q+2)-2,rnd(3),rnd(3)-1])));test({read:s=>R[s],step:(s,v,x)=>S[s][v][x]},q,N,T,seq(2**N).map(BigInt),"random")}
 // Independent symplectic test: all affine subspaces for N<=4, no
 // all-reject fibre can have dimension > N/2. Generate linear spans.
 let spaces=0,cosets=0;for(let N of [2,4]){let L=new Map([["0",[0]]]);for(let v=1;v<2**N;v++)for(let S of [...L.values()])if(!S.includes(v)){let A=S.concat(S.map(x=>x^v)).sort((a,b)=>a-b);L.set(A.join(","),A)}
  let q=x=>{let a=0;for(let j=0;j<N;j+=2)a^=(x>>j&1)*(x>>(j+1)&1);return a};for(let S of L.values()){spaces++;for(let x=0;x<2**N;x++){if(S.every(v=>q(v^x)===1))ck(S.length<=2**(N/2));cosets++}}
 }
 return {fixtures,certs,points,mutants,spaces,cosets,controls}
}
module.exports=kernel;module.exports.campaign=campaign;
if(require.main===module){const M=require('./check_pnp_mixed_source_certificate_20261129.js');console.log(JSON.stringify(campaign(kernel(M),require('./check_pnp_section101_affine_fibre_20261202.js')(M.Work,M.Refusal),require('./check_pnp_actual_tape_hyperfabric_20261130.js')(true),M),null,2))}
