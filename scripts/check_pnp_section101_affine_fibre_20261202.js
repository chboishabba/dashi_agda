// Section101: trace-conditioned affine fibre and original-clock replay.
function kernel(Work,Refusal){
 const seq=n=>Array.from({length:n},(_,i)=>i),ck=(x,m)=>{if(!x)throw Error(m||"affine")},par=x=>{let v=0;while(x){x&=x-1n;v^=1}return v},evalF=(f,x)=>par(f&((x<<1n)|1n)),width=x=>x.toString(2).length;
 function basis(N,B){
  let R=new Map();
  function reduce(a){for(let [j,r] of [...R].sort((a,b)=>b[0]-a[0])){B.pay(1+N);if(a>>BigInt(j)&1n)a^=r}return a}
  function add(a){a=reduce(a);if(a<=1n)return a===0n;R.set(width(a)-1,a);return true}
  function model(fill){let x=fill?(1n<<BigInt(N))-1n:0n;for(let [j,r] of [...R].sort((a,b)=>a[0]-b[0])){B.pay(1+N);if(evalF(r,x))x^=1n<<BigInt(j-1)}return x}
  return {reduce,add,model,R}
 }
 function compile(M,q,N,T,traj,anchor,B,receipt=null,live=false){
  const d=Math.ceil(Math.log2(q+2)),D=d+4;if(D>15)return {status:"UNKNOWN",reason:"local width"};
  const mask=(1<<d)-1,constant=(x,k)=>seq(k).map(i=>BigInt(x>>i&1)),E=basis(N,B),steps=[];
  let Q=constant(2,d),V=seq(T+1).map(()=>constant(2,2)),rank=0,peak=0,reads=[],writes=[];
  function raw(t,v,keep){let [h,p]=traj[t],[j,u]=traj[t+1],s=(v&mask)-2,w=v>>d&3,x=v>>(d+2)&3;
   if(s<0||s>=q||w>2||x>2||Number(M.read(s)&&p<N)!==u-p)return null;
   try{let z=M.step(s,w,x);if(!Array.isArray(z)||z.length!==3||!Number.isInteger(z[0])||z[0]<-2||z[0]>=q||![0,1,2].includes(z[1])||![-1,0,1].includes(z[2])||Math.max(0,h+z[2])!==j)return null;
    if(t===traj.length-2?z[0]!==-2:z[0]<0)return null;return z[0]+2+(keep?z[1]<<d:0)
   }catch(e){return null}
  }
  function transition(t,v){return raw(t,v,!live||writes[t])}
  function image(F){
   let G=F.map(E.reduce),base=0,C=new Map();for(let i=0;i<G.length;i++){let f=G[i];if(f&1n)base|=1<<i;for(let x=f>>1n;x;x&=x-1n){B.pay(1+N);let j=width(x&-x)-1;C.set(j,(C.get(j)??0)^(1<<i))}}
   let S=[0],A=new Set(S);for(let v of C.values())if(!A.has(v)){B.pay(S.length);let z=S.map(x=>x^v);z.forEach(x=>A.add(x));S=S.concat(z)}
   return {base,S,A}
  }
  function val(F,x){return F.reduce((a,f,i)=>a|(evalF(f,x)<<i),0)}
  function affineTable(t,a,dirs){let P=[a],Y=[transition(t,a)];B.pay();if(Y[0]===null)return null;for(let v of dirs){let y=transition(t,a^v);B.pay();if(y===null)return null;let m=Y[0]^y,old=P.length;for(let j=0;j<old;j++){let z=P[j]^v,u=Y[j]^m;B.pay();if(transition(t,z)!==u)return null;P.push(z);Y.push(u)}}return {P,Y}}
  function linear(F,a,dirs,values){ // local affine extension via linear equations on coefficients
   let b=basis(F.length,B);for(let j=0;j<dirs.length;j++)ck(b.add((BigInt(dirs[j])<<1n)|BigInt(values[j])));
   let c=b.model(0),v=BigInt(par(c&BigInt(a)));for(let i=0;i<F.length;i++)if(c>>BigInt(i)&1n)v^=F[i];return v;
  }
  try{
   if(!Array.isArray(traj)||traj.length<2||traj.length>T+1||String(traj[0])!=="0,0")return {status:"UNKNOWN",reason:"trajectory"};
   for(let t=0;t<traj.length-1;t++){let [h,p]=traj[t],[j,u]=traj[t+1];if(![h,p,j,u].every(Number.isSafeInteger)||h<0||j<0||h>T||j>T||p<0||p>N||u<p||u>Math.min(p+1,N))return {status:"UNKNOWN",reason:"trajectory"}}
   if(live){let demand=new Set();for(let t=traj.length-2;t>=0;t--){let [h,p]=traj[t],read=traj[t+1][1]>p,keep=demand.has(h),need=false;writes[t]=keep;for(let s=0;s<q;s++)for(let x of read?[0,1]:[2]){let u=s+2+(x<<(d+2));B.pay(3);let z=raw(t,u+(2<<d),keep);if(raw(t,u,keep)!==z||raw(t,u+(1<<d),keep)!==z)need=true}reads[t]=need;if(need)demand.add(h);else demand.delete(h)}}
   for(let t=0;t<traj.length-1;t++){
    let [h,p]=traj[t],[j,u]=traj[t+1];if(![h,p,j,u].every(Number.isSafeInteger)||h<0||j<0||h>T||j>T||p<0||p>N||u<p||u>Math.min(p+1,N))return {status:"UNKNOWN",reason:"trajectory"};
    let F=Q.concat(live&&!reads[t]?constant(2,2):V[h],u>p?[1n<<BigInt(p+1),0n]:constant(2,2)),I=image(F),a0=receipt?receipt[t]?.a:val(F,anchor),dirs=[];
    if(!Number.isInteger(a0)||!I.A.has(a0^I.base))return {status:"UNKNOWN",reason:"anchor"};
    if(receipt){dirs=receipt[t].dirs;if(!Array.isArray(dirs)||dirs.some(v=>!Number.isInteger(v)||!I.A.has(v)))return {status:"UNKNOWN",reason:"direction"}}
    else{let S=new Set([0]);for(let v of I.S){if(S.has(v))continue;let test=affineTable(t,a0,dirs.concat([v]));if(test){dirs.push(v);S=new Set(test.P.map(z=>z^a0))}}}
    let C=affineTable(t,a0,dirs);if(!C||new Set(C.P).size!==C.P.length)return {status:"UNKNOWN",reason:"table"};
    // Annihilator of selected local directions: restrict original
    // variables only via equations on their current affine forms.
    let old=E.R.size;
    for(let m=1;m<1<<F.length;m++){B.pay(1+dirs.length);if(dirs.every(v=>!par(BigInt(v&m)))){let f=BigInt(par(BigInt(a0&m)));for(let i=0;i<F.length;i++)if(m>>i&1)f^=F[i];if(!E.add(f))return {status:"UNKNOWN",reason:"inconsistent"}}}
    let r=E.R.size-old;ck(r===Math.log2(I.S.length)-dirs.length,"rank loss");rank+=r;peak=Math.max(peak,I.S.length);
    let G=seq(d+2).map(i=>linear(F,a0,dirs,dirs.map((v,j)=>(C.Y[1<<j]^C.Y[0])>>i&1))^BigInt(C.Y[0]>>i&1));
    Q=G.slice(0,d);V[h]=G.slice(d);steps.push({a:a0,dirs,loss:r});
   }
   if(receipt&&receipt.length!==steps.length)return {status:"UNKNOWN",reason:"length"};
   let a=E.model(0),b=E.model(1),w=x=>{let k=0;while(x){x&=x-1n;k++}return k},pa=w(a),pb=N-w(b),x=pa<=pb?a:b;
   ck(rank===E.R.size&&Math.min(pa,pb)<=rank);
   return {status:"WITNESS",word:String(x),rank,patch:Math.min(pa,pb),fill:Number(pa>pb),equations:[...E.R.values()].map(String),steps,trajectory:traj,peak,work:B.cap-B.left,...(live?{live:true,deadWrites:writes.filter(x=>!x).length,deadReads:reads.filter(x=>!x).length}:{})}
  }catch(e){if(e instanceof Refusal)return {status:"UNKNOWN",reason:"cap"};throw e}
 }
 function produce(tape,M,q,N,T,x,cap,live=false){let r=tape.run(M,i=>Number(x>>BigInt(i)&1n),N,T);if(r.rows.at(-1)[3]!==-2)return {status:"UNKNOWN",reason:"nonreject"};return compile(M,q,N,T,r.rows.map(r=>[r[1],r[2]]),x,new Work(cap),null,live)}
 function verify(M,q,N,T,R,cap){if(R.status!=="WITNESS")return false;let z=compile(M,q,N,T,R.trajectory,0n,new Work(cap),R.steps,R.live===true);return z.status==="WITNESS"&&z.word===R.word&&z.rank===R.rank&&z.patch===R.patch&&JSON.stringify(z.equations)===JSON.stringify(R.equations)}
 return {produce,verify}
}
function campaign(K,tape,rect){
 const seq=n=>Array.from({length:n},(_,i)=>i),ck=(x,m)=>{if(!x)throw Error(m||"check")},par=x=>{let a=0;while(x){x&=x-1n;a^=1}return a};let seed=101369,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)},fixtures=0,words=0,certs=0,completions=0,mutants=0,controls=[];
 function test(N,T,M,q,name,all=true){
  let rank=0,patch=0,pins=0,nn=0,anchors=all?seq(2**N).map(BigInt):[1n,(1n<<BigInt(N))-1n];
  for(let x of anchors){words++;let run=tape.run(M,i=>Number(x>>BigInt(i)&1n),N,T);let z=K.produce(tape,M,q,N,T,x,30000000);if(run.rows.at(-1)[3]!==-2){ck(z.status==="UNKNOWN");continue}
   ck(z.status==="WITNESS"&&K.verify(M,q,N,T,z,30000000),"certificate");certs++;nn++;rank=Math.max(rank,z.rank);patch=Math.max(patch,z.patch);
   ck(z.equations.every(e=>!par(BigInt(e)&((x<<1n)|1n))),"anchor");
   let R=tape.run(M,i=>Number(BigInt(z.word)>>BigInt(i)&1n),N,T);ck(R.rows.at(-1)[3]===-2,"reopen");
   if(all){let count=0;for(let y=0;y<2**N;y++)if(z.equations.every(e=>!par(BigInt(e)&((BigInt(y)<<1n)|1n)))){let r=tape.run(M,i=>y>>i&1,N,T);ck(r.rows.at(-1)[3]===-2&&JSON.stringify(r.rows.map(r=>[r[1],r[2]]))===JSON.stringify(z.trajectory),"all fibre");count++;completions++}ck(count===2**(N-z.rank))}
   let bad={...z,rank:z.rank+1};ck(!K.verify(M,q,N,T,bad,30000000));mutants++;
   let b=rect.produce(tape,M,q,N,T,x);pins=Math.max(pins,b.pins);
  }fixtures++;if(name!=="random")controls.push({name,N,anchors:nn,rank,patch,rectanglePins:pins})
 }
 for(let N of [2,3,4,5])for(let i=0;i<15;i++){let q=3,T=N+5,R=seq(q).map(()=>!!rnd(2)),A=seq(q).map(()=>seq(3).map(()=>seq(3).map(()=>[rnd(q+2)-2,rnd(3),rnd(3)-1])));test(N,T,{read:s=>R[s],step:(s,v,x)=>A[s][v][x]},q,"random")}
 for(let N of [4,8,32,128]){
  test(N,N+1,{read:()=>true,step:(s,v,x)=>x===2?[s?-2:-1,v,0]:[s^x,x,0]},2,"live parity",N<=8);
  test(N,N+1,{read:()=>true,step:(s,v,x)=>x===2?[-2,v,0]:[s^x,x,0]},2,"discarded parity",N<=8);
  test(N,N+1,{read:()=>true,step:(s,v,x)=>x===2?[s?-2:-1,v,0]:[s&x,x,0]},2,"and from zero",N<=8);
 }
 return {fixtures,words,certs,completions,mutants,controls}
}
module.exports=kernel;module.exports.campaign=campaign;
if(require.main===module){const M=require('./check_pnp_mixed_source_certificate_20261129.js');console.log(JSON.stringify(campaign(kernel(M.Work,M.Refusal),require('./check_pnp_actual_tape_hyperfabric_20261130.js')(true),require('./check_pnp_section100_terminal_rectangles_20261202.js')),null,2))}
