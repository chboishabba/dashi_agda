// Johl Brown / DASHI, ChatGPT-assisted; independent JS audit, not compiled Rust.
function auditNativeAlgorithms(src){
 const ok=(p,m)=>{if(!p)throw Error(m)},eq=(a,b)=>a.flat(Infinity).join(",")===b.flat(Infinity).join(","),read=name=>JSON.parse(src.match(new RegExp("const "+name+":[^=]+=(\\[[^;]+);"))[1]),I=read("I"),H=read("H"),HI=read("HI"),D=read("D"),B=read("B"),G=read("G"),R=read("SECTION");
 const dot=(a,b)=>a.reduce((s,v,i)=>s+v*b[i],0),T=a=>a[0].map((_,i)=>a.map(r=>r[i])),mm=(a,b)=>a.map(r=>T(b).map(v=>dot(r,v))),mv=(a,b)=>a.map(r=>dot(r,b)),add=(a,b)=>a.map((v,i)=>v+b[i]),pow=(a,n)=>{let x=I;while(n--)x=mm(a,x);return x},mod=(x,n)=>(x%n+n)%n;
 const reps=Array.from({length:81},(_,i)=>mv(R,Array.from({length:4},(_,j)=>Math.floor(i/3**j)%3)));
 function ring(order){
  const h=order===1?0:order/3,d=order===1?1:2*h,scalar=x=>Array.from({length:d},(_,i)=>i===0?BigInt(x):0n);
  const shift=(a,e)=>{let x=scalar(0);for(let i=0;i<d;i++){let j=mod(i+e,order);if(j<d)x[j]+=a[i];else{x[j-h]-=a[i];x[j-2*h]-=a[i]}}return x};
  const plus=(a,b)=>a.map((v,i)=>v+b[i]);
  function stage(x,inv){
   const n=x.length,rs=[];for(let q=n;q>1;q/=3)rs.push(3);
   const ids=[];function visit(b,s,ds){if(!ds.length)ids.push(b);else for(let j=0;j<3;j++)visit(b+j*s,s*3,ds.slice(1))}
   visit(0,1,rs);let a=ids.map(i=>x[i]);for(let span=3;span<=n;span*=3){let m=span/3,b=[];for(let i=0;i<n;i++){let base=Math.floor(i/span)*span,k=i%span,v=scalar(0);for(let j=0;j<3;j++)v=plus(v,shift(a[base+j*m+k%m],(inv?-1:1)*j*k*(order/span)));b.push(v)}a=b}return a;
  }
  return {scalar,shift,plus,stage};
 }
 let scalarChecks=0,inverseChecks=0;
 for(const n of [1,3,9,27,81,243]){
  const r=ring(n),x=Array.from({length:n},(_,i)=>r.scalar((i*i+7*i)%23-11)),y=r.stage(x,false);
  const ks=n===243?[0,1,2,3,9,17,81,121,242]:Array.from({length:n},(_,i)=>i);
  for(const k of ks){let z=r.scalar(0);x.forEach((v,j)=>z=r.plus(z,r.shift(v,j*k)));ok(eq(z,y[k]),"scalar direct");scalarChecks++}
  const b=r.stage(y,true);ok(b.every((v,i)=>eq(v,x[i].map(a=>a*BigInt(n)))),"scalar inverse");inverseChecks+=n;
 }
 let chartStates=0,phaseChecks=0,axisChecks=0,globalInverse=0;
 for(let n=0;n<=3;n++){
  const shape=Array.from({length:8},(_,i)=>3**Math.floor((n+i%2)/2)),size=81**n,order=Math.max(...shape),den=3**n,r=ring(order),steps=Array.from({length:n},(_,j)=>reps.map(x=>mv(mm(H,pow(D,j)),x))),gather=new Uint32Array(size),seen=new Uint8Array(size);
  function coord(i){let x=Array(8).fill(0);for(const step of steps){x=add(x,step[i%81]);i=Math.floor(i/81)}return x.map((v,j)=>mod(v,shape[j]))}
  for(let i=0;i<size;i++){let a=coord(i).reduce((s,v,j)=>s*shape[j]+v,0);ok(!seen[a],"chart collision");seen[a]=1;gather[i]=a;chartStates++}
  const rows=mm(mm(G,pow(B,n)),HI),gp=mm(G,pow(B,n));
  for(let s=0;s<257;s++){const i=(s*1009+17)%size,k=I[s%8].map((v,j)=>v*((s%7)-3)+(j===s%8?0:(s*j)%5-2)),a=mv(T(rows),k).map((v,j)=>{ok(v*shape[j]%den===0,"integer frequency");return mod(v*shape[j]/den,shape[j])});let x=Array(8).fill(0),j=i;for(let h=0;h<n;h++){x=add(x,mv(pow(D,h),reps[j%81]));j=Math.floor(j/81)}const p=dot(k,mv(gp,x)),t=coord(i).reduce((v,z,j)=>v+z*a[j]*(order/shape[j]),0);ok(mod(p*order,den*order)===mod(t*den,den*order),"actual phase equality");phaseChecks++}
  if(n>2)continue;
  function axes(a,inv){let stride=1;for(const m of shape.slice().reverse()){if(m===1)continue;for(let s=0;s<size;s+=m*stride)for(let o=0;o<stride;o++){let ids=Array.from({length:m},(_,j)=>s+o+j*stride),y=r.stage(ids.map(j=>a[j]),inv);ids.forEach((j,k)=>a[j]=y[k])}stride*=m}return a}
  const x=Array.from({length:size},(_,i)=>r.scalar(i%11-5)),a=Array(size);x.forEach((v,i)=>a[gather[i]]=v);const y=axes(a,false);
  for(const k of I){const freq=mv(T(rows),k).map((v,j)=>mod(v*shape[j]/den,shape[j])),idx=freq.reduce((s,v,j)=>s*shape[j]+v,0);let z=r.scalar(0);for(let i=0;i<size;i++){const c=coord(i),e=c.reduce((s,v,j)=>s+v*freq[j]*(order/shape[j]),0);z=r.plus(z,r.shift(x[i],e))}ok(eq(z,y[idx]),"global selected direct");axisChecks++}
  const z=axes(y.slice(),true);ok(x.every((v,i)=>eq(z[gather[i]],v.map(a=>a*BigInt(size)))),"global inverse");globalInverse+=size;
 }
 return {scalarChecks,inverseChecks,chartStates,phaseChecks,axisChecks,globalInverse};
}
function auditGate(){
 const dv=new DataView(new ArrayBuffer(8)),bits=x=>{dv.setFloat64(0,x);return dv.getBigUint64(0)},val=x=>{dv.setBigUint64(0,x);return dv.getFloat64(0)},finite=x=>{if(!Number.isFinite(x))throw Error("nonfinite");return x},up=x=>{finite(x);if(x===0)return Number.MIN_VALUE;return finite(val(bits(x)+(x>0?1n:-1n)))},down=x=>-up(-x),au=(a,b)=>a===0&&b===0?0:up(a+b),mu=(a,b)=>a===0||b===0?0:up(a*b);
 function sqrtUpper(x){if(x===0)return 0;if(x<2**-1022)return up(sqrtUpper(x*2**54)/2**27);let y=up(Math.sqrt(x));for(let i=0;i<4;i++){if(down(y*y)>=x)return y;y=up(y)}throw Error("sqrt refusal")}
 function gate(x,w,tol){for(let p=0;p<=4;p++){let ex=0,ew=0,lo=0,hi=0,score=0;for(let i=0;i<x.length;i++){const a=x[i],b=w[i];if(Math.floor((i%8)/2)<p){if(a===0||b===0)continue;const m=finite(a*b);lo=down(lo+down(m));hi=up(hi+up(m));score=finite(score+m)}else{ex=au(ex,mu(Math.abs(a),Math.abs(a)));ew=au(ew,mu(Math.abs(b),Math.abs(b)))}}const rounding=lo===hi&&hi===score?0:up(Math.max(hi-score,score-lo,0)),error=au(rounding,mu(sqrtUpper(ex),sqrtUpper(ew)));if(error<=tol)return {p,score,error,ex,ew}}return null}
 // exact dyadic integer numerator at denominator 2^1074
 function dyadic(x){let b=bits(x),e=Number((b>>52n)&2047n),m=b&((1n<<52n)-1n);if(e)m|=1n<<52n;let z=m<<BigInt(e?e-1:0);return b>>63n?-z:z}
 let checked=0,accepted=0,refused=0,arithmeticRefusals=0,subnormal=0;let seed=369;const rnd=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};
 for(let s=0;s<240;s++){const n=8*(1+s%7),x=Array.from({length:n},()=>s%11===0?Number.MIN_VALUE*(1+rnd()%8):((rnd()%257)-128)*2**((rnd()%81)-40)),w=Array.from({length:n},()=>((rnd()%129)-64)*2**((rnd()%41)-20));
  const exact=x.reduce((a,v,i)=>a+dyadic(v)*dyadic(w[i]),0n);
  for(const tol of [0,1e-12,1e-3,1,1e30]){
   let c;try{c=gate(x,w,tol)}catch(e){arithmeticRefusals++;continue}checked++;if(!c){refused++;continue}
   accepted++;if(s%11===0)subnormal++;
   let diff=(dyadic(c.score)<<1074n)-exact;if(diff<0n)diff=-diff;
   if(diff>(dyadic(c.error)<<1074n)||c.error>tol)throw Error("incorrect certified dot");
   let ex=0n,ew=0n;for(let i=0;i<n;i++)if(Math.floor((i%8)/2)>=c.p){ex+=dyadic(x[i])**2n;ew+=dyadic(w[i])**2n}
   if(ex>(dyadic(c.ex)<<1074n)||ew>(dyadic(c.ew)<<1074n))throw Error("incorrect energy bound");
  }
 }
 return {checked,accepted,refused,arithmeticRefusals,subnormal};
}
const fs=require('node:fs');
const s=fs.readFileSync(process.argv[2],'utf8');
console.log(JSON.stringify({nativeAlgorithmIndependentReplay:auditNativeAlgorithms(s),gateIndependentReplay:auditGate()},null,2));
