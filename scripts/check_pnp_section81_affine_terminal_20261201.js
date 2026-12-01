// Section81 affine terminal observation: certified uniform phase/head schedule.
// All local transition tables checked on their entire abstract Boolean domain.
function campaign(tape){
 const ck=(p,m)=>{if(!p)throw Error(m||"check")};
 function observe(M,N,T){
  let h=0,p=0,phase=0,q=0n,mem=new Map(),checks=0,peak=0;
  for(let t=0;t<T;t++){
   let reads=M.read(2*phase);if(reads!==M.read(2*phase+1))return {status:"UNKNOWN",reason:"read"};
   let cell=mem.get(h)??null,read=reads&&p<N?1n<<BigInt(p+1):null;
   let vars=[q];if(cell!==null)vars.push(cell);if(read!==null)vars.push(read);
   const rows=[];
   for(let a=0;a<1<<vars.length;a++){
    let j=1,v=cell===null?2:a>>j++&1,x=read===null?2:a>>j++&1;
    let [r,w,d]=M.step(2*phase+(a&1),v,x);checks++;
    if(!Number.isSafeInteger(r)||r< -2||![0,1,2].includes(w)||![-1,0,1].includes(d))return {status:"UNKNOWN",reason:"transition"};
    rows.push({phase:r<0?-1:r>>1,b:r<0?Number(r===-2):r&1,w,d});
   }
   let z=rows[0];
   if(rows.some(r=>r.phase!==z.phase||r.d!==z.d||(r.w===2)!==(z.w===2)))return {status:"UNKNOWN",reason:"nonuniform schedule"};
   function lift(key){
    let c=rows[0][key],a=BigInt(c);let coeff=vars.map((v,i)=>rows[1<<i][key]^c);
    for(let x=0;x<rows.length;x++){let y=c;for(let i=0;i<vars.length;i++)if(x>>i&1)y^=coeff[i];if(y!==rows[x][key])return null}
    for(let i=0;i<vars.length;i++)if(coeff[i])a^=vars[i];return a
   }
   let next=lift("b"),w=z.w===2?null:lift("w");if(next===null||z.w!==2&&w===null)return {status:"UNKNOWN",reason:"nonaffine"};
   if(w===null)mem.delete(h);else mem.set(h,w);
   peak=Math.max(peak,mem.size);h=Math.max(0,h+z.d);if(read!==null)p++;
   if(z.phase<0)return {status:"EXACT",reject:String(next),steps:t+1,checks,peak,read:p};
   phase=z.phase;q=next;
  }
  return {status:"UNKNOWN",reason:"clock"};
 }
 function evalAffine(a,input,N){let z=Number(a&1n);for(let i=0;i<N;i++)if((a>>BigInt(i+1))&1n)z^=input(i);return z}
 // Three phases: leave blank sentinel, write all N bits, revisit them in reverse.
 // Affine local transforms, with optional offset and nonlinear guard control.
 function machine(offset,nonlinear=false,branch=false){
  return {read:q=>(q>>1)===1,step(q,v,x){let p=q>>1,b=q&1;
   if(p===0)return [2+b,2,1];
   if(p===1)return x===2?[4+b,2,-1]:[2+b,x,branch&&x?0:1];
   if(v===2)return [(b^offset)?-2:-1,2,0];
   return [4+(nonlinear?(b&v):b^v),v,-1];
  }}
 }
 let exhaustive=0,large=0,rejectReopens=0,addresses=0,rows=[];
 for(let N of [1,2,4,8,16,32,64,128,256,1024,4096])for(let offset of [0,1]){
  let M=machine(offset),T=2*N+4,z=observe(M,N,T);ck(z.status==="EXACT"&&z.peak===N&&z.steps===2*N+3);
  let a=BigInt(z.reject);ck(a===(((1n<<BigInt(N+1))-2n)|BigInt(offset)),"affine parity");
  if(N<=8)for(let x=0;x<1<<N;x++){let f=i=>x>>i&1,r=tape.run(M,f,N,T);ck((r.rows.at(-1)[3]===-2)===!!evalAffine(a,f,N));exhaustive++}
  // A fixed affine nonzero reject form always has a zero/one-hot witness.
  let j=-1;if(!(a&1n)){let b=a>>1n;ck(b!==0n);j=(b&-b).toString(2).length-1}
  const n=Math.log2(N),f=i=>Number(i===j);
  // Explicit equality circuit: at most n negations and n-1 ANDs; constants free.
  let gates=[],inv=i=>{gates.push(["not",i]);return n+gates.length-1},and=(a,b)=>{gates.push(["and",a,b]);return n+gates.length-1};
  let out=-1;if(j>=0){let wires=Array.from({length:n},(_,i)=>j>>i&1?i:inv(i));out=wires.length?wires.reduce(and):-2}
  function c(i){let v=Array.from({length:n},(_,j)=>i>>j&1);for(let [op,a,b] of gates)v.push(op==="not"?1-v[a]:v[a]&v[b]);return out===-1?0:out===-2?1:v[out]}
  for(let i=0;i<N;i++){ck(c(i)===f(i),"address");addresses++}
  let r=tape.run(M,c,N,T);ck(r.rows.at(-1)[3]===-2&&r.rows.at(-1)[0]===z.steps);rejectReopens++;
  if(N>8)large++;
  rows.push({N,offset,steps:z.steps,peak:z.peak,localChecks:z.checks,gates:gates.length,oneHot:j});
 }
 ck(observe(machine(0,true),8,20).reason==="nonaffine");ck(observe(machine(0,false,true),8,20).reason==="nonuniform schedule");
 ck(observe(machine(0),8,1).reason==="clock");
 return {status:"PASS",exhaustive,large,rejectReopens,addresses,rows};
}

// Indexed Boolean ANF observer. Exact substitution in original address masks;
// [] is the zero polynomial, null is blank. Time edges retain pre/post values.
function observeANF(M,N,T,degree=3,cap=1000000){
 let work=0,cancel=0,trace=[],mem=new Map(),h=0,p=0,phase=0,q=new Set(),peak=0;
 const pay=n=>{if(work+n>cap)throw Error("cap");work+=n};
 const dump=a=>a===null?null:[...a].sort((x,y)=>x<y?-1:x>y?1:0).map(String);
 const wt=a=>{let k=0;while(a){pay(1);a&=a-1n;k++}return k};
 const toggle=(S,a)=>{pay(1);if(S.has(a)){S.delete(a);cancel++}else S.add(a)};
 const product=(A,B)=>{const S=new Set();for(let a of A)for(let b of B)toggle(S,a|b);return S};
 const out=(status,reason,extra={})=>({status,reason,work,cancel,peak,trace,...extra});
 try{
 for(let t=0;t<T;t++){
  pay(1);let reads=M.read(2*phase);if(reads!==M.read(2*phase+1))return out("UNKNOWN","read");
  const cell=mem.get(h)??null,input=reads&&p<N?new Set([1n<<BigInt(p)]):null,vars=[q];
  if(cell!==null)vars.push(cell);if(input!==null)vars.push(input);
  const R=[];
  for(let i=0;i<1<<vars.length;i++){
   pay(1);let j=1,v=cell===null?2:i>>j++&1,x=input===null?2:i>>j++&1;
   let [r,w,d]=M.step(2*phase+(i&1),v,x);
   if(!Number.isSafeInteger(r)||r< -2||![0,1,2].includes(w)||![-1,0,1].includes(d))return out("UNKNOWN","transition");
   R.push({phase:r<0?-1:r>>1,b:r<0?Number(r===-2):r&1,w,d});
  }
  const z=R[0];if(R.some(a=>a.phase!==z.phase||a.d!==z.d||(a.w===2)!==(z.w===2)))return out("UNKNOWN","schedule");
  function lift(key){
   let a=R.map(z=>z[key]),S=new Set();
   for(let i=0;i<vars.length;i++)for(let j=0;j<a.length;j++)if(j>>i&1){pay(1);a[j]^=a[j^(1<<i)]}
   for(let j=0;j<a.length;j++)if(a[j]){
    let P=new Set([0n]);for(let i=0;i<vars.length;i++)if(j>>i&1)P=product(P,vars[i]);
    for(let v of P)toggle(S,v);
   }
   return {value:S,coeff:a};
  }
  let next=lift("b"),w=z.w===2?null:lift("w");
  let residual=[...next.value,...(w?.value??[])].filter(a=>wt(a)>degree);
  let h1=Math.max(0,h+z.d),p1=p+Number(input!==null);
  pay(1+q.size+(cell?.size??0)+next.value.size+(w?.value.size??0)+residual.length);
  trace.push({time:t,degree,phase,head:h,position:p,control:dump(q),cell:dump(cell),input:dump(input),nextPhase:z.phase,nextHead:h1,nextPosition:p1,nextControl:dump(next.value),write:dump(w?.value??null),controlANF:next.coeff,writeANF:w?.coeff??null,residual:residual.map(String),cancel});
  if(residual.length)return out("UNKNOWN","degree");
  if(w===null)mem.delete(h);else mem.set(h,w.value);peak=Math.max(peak,mem.size);h=h1;p=p1;
  if(z.phase<0)return out("EXACT",null,{reject:dump(next.value),steps:t+1});
  q=next.value;phase=z.phase;
 }
 return out("UNKNOWN","clock");
 }catch(e){if(e.message==="cap")return out("UNKNOWN","cap");throw e}
}

if(typeof module!=="undefined"){campaign.observeANF=observeANF;module.exports=campaign;if(require.main===module)console.log(JSON.stringify(campaign(require("./check_pnp_actual_tape_hyperfabric_20261130.js")(true)),null,2));}
