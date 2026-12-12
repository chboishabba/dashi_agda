// Section91: exact local Toeplitz hash and actual input-boundary sparse-horizon quotient checks.
function campaign(tape){
 const ck=(v,s)=>{if(!v)throw Error(s||"check")}, bit=i=>1n<<BigInt(i),par=x=>{let a=0;while(x){x&=x-1n;a^=1}return a};
 function hash(B,d,b,x){let y=b;for(let i=0;i<B;i++){let v=0;for(let j=0;j<B;j++)if((x&bit(j))&&(d&bit(B-1+i-j)))v^=1;if(v)y^=bit(i)}return y}
 function packed(B,d,b,x){let slot=BigInt(Math.ceil(Math.log2(B+1))),a=0n,c=0n;for(let i=0;i<B;i++)if(x&bit(i))a|=1n<<(slot*BigInt(i));for(let i=0;i<2*B-1;i++)if(d&bit(i))c|=1n<<(slot*BigInt(i));let p=a*c,y=b;for(let i=0;i<B;i++)if((p>>(slot*BigInt(B-1+i)))&1n)y^=bit(i);return y}
 let pairs=0,packedChecks=0,pathChecks=0,seed=913701;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 for(let B=1;B<=3;B++){let q=2**B,D=2**(2*B-1);for(let x=0;x<q;x++)for(let y=x+1;y<q;y++){let count=Array(q*q).fill(0);for(let d=0;d<D;d++)for(let b=0;b<q;b++){let a=hash(B,BigInt(d),BigInt(b),BigInt(x)),c=hash(B,BigInt(d),BigInt(b),BigInt(y));count[Number(a)*q+Number(c)]++;ck(a===packed(B,BigInt(d),BigInt(b),BigInt(x)),"packed");packedChecks++}ck(count.every(v=>v===D/q),"pairwise uniform");pairs++}}
 for(let B of [4,8,16,31,64,128])for(let t=0;t<40;t++){let r=k=>Array.from({length:k},(_,i)=>rnd(2)?bit(i):0n).reduce((a,b)=>a|b,0n),x=r(B),H=Array.from({length:6},()=>[r(2*B-1),r(B)]);
  for(let [d,b] of H){ck(hash(B,d,b,x)===packed(B,d,b,x),"packed");packedChecks++}
  function tree(i,x){if(i<0)return [x];let [d,b]=H[i];return tree(i-1,x).concat(tree(i-1,hash(B,d,b,x)))}
  let a=tree(H.length-1,x);for(let j=0;j<a.length;j++){let y=x;for(let k=H.length-1;k>=0;k--)if(j>>k&1)y=packed(B,H[k][0],H[k][1],y);ck(a[j]===y,"indexed path");pathChecks++}}
 // Macro state immediately before the next read or at halt/timeout.
 // Exact horizon cone retirement; overflow is NOT original rejection.
 function trunc(M,N,T,K,trim){
  const blank=2, layers=[], edges=[];
  function normalize(s,p){let {q,h,t,mem}=s;mem=new Map(mem);while(q>=0&&t<T&&(!M.read(q)||p===N)){let [r,w,d]=M.step(q,mem.get(h)??blank,blank);if(w===blank)mem.delete(h);else mem.set(h,w);q=r;h=Math.max(0,h+d);t++}
   if(q<0||t===T)return {q:q<0?q:-3,h:0,t:0,mem:[]};
   if(trim)for(let j of mem.keys())if(Math.abs(j-h)>=T-t)mem.delete(j);
   if(mem.size>K)return {q:-4,h:0,t:0,mem:[]};
   return {q,h,t,mem:[...mem].sort((a,b)=>a[0]-b[0])}
  }
  const key=s=>JSON.stringify(s);
  let init=normalize({q:0,h:0,t:0,mem:[]},0);layers.push([init]);
  for(let p=0;p<N;p++){let D=new Map(),L=[],E=[];for(let s of layers[p]){let row=[];for(let b=0;b<2;b++){let z=s;if(s.q>=0){let mem=new Map(s.mem),[q,w,d]=M.step(s.q,mem.get(s.h)??blank,b);if(w===blank)mem.delete(s.h);else mem.set(s.h,w);z=normalize({q,h:Math.max(0,s.h+d),t:s.t+1,mem:[...mem]},p+1)}let k=key(z);if(!D.has(k)){D.set(k,L.length);L.push(z)}row.push(D.get(k))}E.push(row)}edges.push(E);layers.push(L)}
  return {width:Math.max(...layers.map(x=>x.length)),classify:x=>{let i=0;for(let p=0;p<N;p++)i=edges[p][i][x>>p&1];return layers[N][i].q}}
 }
 function literal(M,x,N,T,K,trim){let q=0,h=0,t=0,p=0,mem=new Map(),over=false;while(q>=0&&t<T){let read=M.read(q)&&p<N;if(read){let l=[...mem.keys()].filter(j=>!trim||Math.abs(j-h)<T-t).length;if(l>K)over=true}
  let [r,w,d]=M.step(q,mem.get(h)??2,read?(x>>p&1):2);if(w===2)mem.delete(h);else mem.set(h,w);q=r;h=Math.max(0,h+d);p+=Number(read);t++}return {q:q<0?q:-3,over}}
 let originalInputs=0,comparisons=0,overflows=0,trimSaved=0,controls=[];
 for(let N of [4,6,8]){let T=2*N+6, machines=[
 {name:"write-only parity",read:q=>true,step:(q,v,x)=>x===2?[q===0?-1:-2,v,0]:[q^x,x,1]},
 {name:"reverse equality",read:q=>true,step:(q,v,x)=>q<N/2?[q+1,x,q===N/2-1?0:1]:x!==v?[-2,v,0]:[q===N-1?-1:q+1,v,-1]},
 {name:"delayed scan",read:q=>q%2===0,step:(q,v,x)=>q===2*N?[-1,v,0]:q%2===0?[q+1,x,1]:[q+1,v,-1]}];
 for(let k=0;k<8;k++){let Q=5,R=Array.from({length:Q},()=>!!rnd(2)),D=Array.from({length:Q},()=>Array.from({length:3},()=>Array.from({length:3},()=>[rnd(Q+2)-2,rnd(3),rnd(3)-1])));machines.push({name:"random"+k,read:q=>R[q],step:(q,v,x)=>D[q][v][x]})}
 for(let M of machines){for(let x=0;x<2**N;x++){let a=literal(M,x,N,T,T,false);ck(a.q===tape.run(M,x,N,T).rows.at(-1)[3]||a.q===-3&&tape.run(M,x,N,T).rows.at(-1)[3]>=0,"original run");originalInputs++}
 for(let K of [0,1,2,4,T]){let g=trunc(M,N,T,K,true),h=trunc(M,N,T,K,false),counts={reject:0,overflow:0};
  for(let x=0;x<2**N;x++){let a=literal(M,x,N,T,K,true),b=literal(M,x,N,T,K,false),c=g.classify(x),d=h.classify(x);ck(c===(a.over?-4:a.q)&&d===(b.over?-4:b.q),"literal macro");if(c===-4)overflows++;if(d===-4&&c!==-4)trimSaved++;if(c===-2)counts.reject++;if(c===-4)counts.overflow++;comparisons+=2}
  if(M.name==="write-only parity"||M.name==="reverse equality")controls.push({N,K,machine:M.name,trimWidth:g.width,rawWidth:h.width,...counts})}
 }}
 return {status:"PASS",pairs,packedChecks,pathChecks,originalInputs,comparisons,overflows,trimSaved,controls}
}
module.exports=campaign;
if(require.main===module)console.log(JSON.stringify(campaign(require('./check_pnp_actual_tape_hyperfabric_20261130.js')(true)),null,2));
