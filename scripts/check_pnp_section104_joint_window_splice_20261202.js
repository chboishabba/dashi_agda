// Section104: original-clock simultaneous spatial/temporal window splice.
function kernel(tape){
 const ck=(x,m)=>{if(!x)throw Error(m||"window splice")},seq=n=>Array.from({length:n},(_,i)=>i);
 function trace(M,N,T,x){
  let writes=[];let r=tape.run({read:M.read,step(s,v,i){let z=M.step(s,v,i);writes.push(z[1]);return z}},i=>Number(x>>BigInt(i)&1n),N,T);
  let V=seq(T+1).map(()=>2),snap=[V.slice()];for(let i=0;i<writes.length;i++){V[r.rows[i][1]]=writes[i];snap.push(V.slice())}
  return {x,rows:r.rows,snap,accept:r.accept}
 }
 function cell(z,a,b,l,h){
  if(z.rows.length<=b)return null;
  const inside=i=>i>=l&&i<=h;let cross=[],owned=0n;
  for(let t=a;t<b;t++){let u=z.rows[t],v=z.rows[t+1];if(inside(u[1])!==inside(v[1]))cross.push(v);if(inside(u[1])&&v[2]>u[2])owned|=1n<<BigInt(u[2])}
  let record=JSON.stringify([a,b,l,h,z.rows[a],z.rows[b],z.snap[a].slice(l,h+1),z.snap[b].slice(l,h+1),cross]);
  return {record,owned}
 }
 function rectangles(z,T,dt,dx){
  let R=[],end=z.rows.length-1;for(let a=0;a<end;a+=dt)for(let l=0;l<=T;l+=dx){let b=Math.min(a+dt,end),h=Math.min(l+dx-1,T),c=cell(z,a,b,l,h);if(c.owned)R.push({a,b,l,h,...c})}
  return R
 }
 function fibre(z,donors,T,dt,dx,prefix=0,plant=null){
  ck(z.accept);let R=rectangles(z,T,dt,dx),mask=0n,P=(1n<<BigInt(prefix))-1n;
  let cells=R.map(c=>{ck(!(mask&c.owned),"double ownership");mask|=c.owned;
   let allowed=new Set([String(z.x&c.owned)]),labels=0n;
   if(plant){for(let i=prefix;i<plant.length;i++)if(c.owned>>BigInt(i)&1n)labels|=1n<<BigInt(plant[i]);for(let i=0;i<prefix;i++)if(c.owned>>BigInt(i)&1n)labels&=~(1n<<BigInt(plant[i]))}
   for(let w of donors){if(!w.accept)continue;let d=cell(w,c.a,c.b,c.l,c.h);if(!d||d.record!==c.record)continue;ck(d.owned===c.owned,"derived ownership");
    if((w.x^z.x)&c.owned&P)continue;
    if(plant&&((w.x^z.x)&P&~labels))continue;
    allowed.add(String(w.x&c.owned))
   }
   return {...c,labels,options:[...allowed].map(BigInt)}
  });
  let words=[z.x&~mask],product=1n;
  for(let c of cells){product*=BigInt(c.options.length);words=words.flatMap(x=>c.options.map(y=>x|y))}
  ck(BigInt(new Set(words.map(String)).size)===product,"injectivity");
  return {cells,words,product}
 }
 return {trace,cell,fibre}
}
function campaign(K,tape){
 const ck=(x,m)=>{if(!x)throw Error(m||"campaign")},seq=n=>Array.from({length:n},(_,i)=>i);let seed=104369,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)},tables=0,anchors=0,rectangles=0,hybrids=0,joint=0,nontrivial=0,plantCases=0,plantBounds=0,rows=[];
 function test(M,N,T,plant=null){
  let A=seq(2**N).map(x=>K.trace(M,N,T,BigInt(x))).filter(z=>z.accept),S=new Set(A.map(z=>String(z.x)));tables++;
  for(let dt of [2,4])for(let dx of [1,3]){let count=0,max=0;
   for(let z of A){let f=K.fibre(z,A,T,dt,dx,0);anchors++;rectangles+=f.cells.length;hybrids+=f.words.length;ck(f.words.every(x=>S.has(String(x))),"literal global splice");if(f.words.length>1)nontrivial++;if(f.cells.filter(c=>c.options.length>1).length>1)joint++;max=Math.max(max,f.words.length);count+=f.words.length}
   if(plant){let p=plant[0],labels=plant[1],base=seq(2**p).map(g=>labels.reduce((x,l,i)=>x|(BigInt(g>>l&1)<<BigInt(i)),0n)),D=base.map(x=>A.find(z=>z.x===x));ck(D.every(Boolean),"plant not accepted");let total=0,all=new Set(),maxProduct=0;
    for(let z of D){let f=K.fibre(z,D,T,dt,dx,p,labels);for(let x of f.words){ck(S.has(String(x))&&((x^z.x)&((1n<<BigInt(p))-1n))===0n);ck(!all.has(String(x)),"cross prefix");all.add(String(x))}
     total+=f.words.length;maxProduct=Math.max(maxProduct,f.words.length);plantCases++;let count=A.filter(w=>((w.x^z.x)&((1n<<BigInt(p))-1n))===0n).length;ck(f.words.length<=count);plantBounds++}
    ck(total===all.size&&total<=A.length,"joint ambiguity bound");rows.push({N,dt,dx,accepted:A.length,plants:D.length,jointHybrids:total,maxProduct,aggregateAll:count,maxAll:max})}
  }
 }
 // Repeated payloads, all even parity words accepted, head revisits.
 let parity={read:()=>true,step(s,v,x){return x===2?[s===0?-1:-2,v,0]:[s^x,v,s?1:-1]}};
 test(parity,6,8,[3,[0,1,2,1,2,0]]);
 let all={read:()=>true,step(s,v,x){return x===2?[-1,v,0]:[0,v,1]}};
 test(all,8,10,[2,[0,1,0,1,1,0,0,1]]);
 for(let N of [4,6])for(let j=0;j<16;j++){let q=4,R=seq(q).map(()=>!!rnd(2)),A=seq(q).map(()=>seq(3).map(()=>seq(3).map(()=>[rnd(q+2)-2,rnd(3),rnd(3)-1])));test({read:s=>R[s],step:(s,v,x)=>A[s][v][x]},N,N+4)}
 ck(joint>0&&rows.some(r=>r.maxProduct>2),"joint controls");return {tables,anchors,rectangles,hybrids,joint,nontrivial,plantCases,plantBounds,rows}
}
module.exports=kernel;module.exports.campaign=campaign;
if(require.main===module){let t=require('./check_pnp_actual_tape_hyperfabric_20261130.js')(true);console.log(JSON.stringify(campaign(kernel(t),t),null,2))}
