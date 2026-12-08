'use strict';
// JMD/DASHI; exact noncommuting quaternion and original comb/ribbon controls.
// Finite Q8 fixtures, not measured Wilson moments or a continuum estimate.
const ck=(b,m)=>{if(!b)throw Error(m)};
const plus=(x,i)=>x.map((a,j)=>a+Number(i===j));
const key=(x,i)=>x.join(',')+':'+i;
const path=x=>x.flatMap((a,i)=>Array(a).fill(i));
const basis=(i,sign=1)=>Array.from({length:4},(_,j)=>j===i?sign:0);
const G=Array.from({length:8},(_,i)=>basis(i%4,i<4?1:-1));
const one=G[0];
function mul(a,b){const [w,x,y,z]=a,[s,i,j,k]=b;return [w*s-x*i-y*j-z*k,w*i+x*s+y*k-z*j,w*j-x*k+y*s+z*i,w*k+x*j-y*i+z*s]}
const inv=a=>[a[0],-a[1],-a[2],-a[3]];
const norm=(a,b=one)=>a.reduce((s,x,i)=>s+(x-b[i])**2,0);
const eq=(a,b)=>norm(a,b)===0;
function points(d,b){return Array.from({length:b**d},(_,j)=>Array.from({length:d},(_,i)=>Math.floor(j/b**i)%b))}
function walk(U,w,d){let x=Array(d).fill(0),h=one;for(const i of w){h=mul(h,U(x,i));x=plus(x,i)}return h}
// Swap adjacent different axes by moving all normal i steps to front;
// the non-normal steps keep their original relative order.
function ribbon(x,i){let w=path(x).concat(i),faces=[],d=x.length;
 for(let k=0;k<w.length;k++){if(w[k]!==i)continue;let j=k;
  while(j>0&&w[j-1]!==i){const a=w[j-1],z=Array(d).fill(0);for(const h of w.slice(0,j-1))z[h]++;
   faces.push({z,a,i,pos:j-1});[w[j-1],w[j]]=[w[j],w[j-1]];j--}
 }return {w,faces}
}
function plaquette(U,x,i,j){return mul(mul(U(x,i),U(plus(x,i),j)),inv(mul(U(x,j),U(plus(x,j),i))))}
function campaign(){
 let c={ribbons:0,swaps:0,boundary:0,chords:0,oneDirection:0,twoDirection:0,orientationBounds:0,coarseNonzero:0};
 let seed=36926;const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n;
 for(const d of [2,3,4])for(const b of [2,3,4]){
  const p=points(d,b);const max=d*(b-1)*b;const multiplicity=new Map();
  const edges=new Map();const U=(x,i)=>{const k=key(x,i);if(!edges.has(k))edges.set(k,G[rnd(8)]);return edges.get(k)};
  for(const x of p)for(let i=0;i<d;i++)if(x[i]===b-1){
   const {w,faces}=ribbon(x,i),target=Array(b).fill(i).concat(path(x.map((a,j)=>i===j?0:a)));
   ck(w.join()===target.join(),'target');ck(faces.length===b*x.slice(0,i).reduce((a,b)=>a+b,0)+x.slice(i+1).reduce((a,b)=>a+b,0),'length');ck(faces.length<=max,'radius');c.ribbons+=3;
   let original=path(x).concat(i),total=0;const seen=new Set();
   for(const {z,a,i,pos} of faces){ck(original[pos]===a&&original[pos+1]===i,'swap');const w2=original.slice();[w2[pos],w2[pos+1]]=[w2[pos+1],w2[pos]];
    const cost=norm(plaquette(U,z,a,i));ck(norm(walk(U,original,d),walk(U,w2,d))===cost,'noncommuting chord');total+=cost;original=w2;c.swaps+=2;
    const k=key(z,Math.min(a,i))+':'+Math.max(a,i);ck(!seen.has(k),'no duplicate face');seen.add(k);multiplicity.set(k,(multiplicity.get(k)||0)+1);
   }
   const a=walk(U,path(x).concat(i),d),h=walk(U,target,d);
   ck(eq(walk(U,original,d),h),'actual target holonomy');ck(norm(a,h)<=faces.length*total,'ribbon chord');c.chords+=2;
   // Abelian edge boundary as a separate exact identity.
   const v=new Map();function add(x,i,s){const k=key(x,i);v.set(k,(v.get(k)||0)+s)}
   function wsum(word,s){let z=Array(d).fill(0);for(const i of word){add(z,i,s);z=plus(z,i)}}
   wsum(path(x).concat(i),1);wsum(target,-1);
   for(const {z,a,i} of faces){add(z,a,-1);add(plus(z,a),i,-1);add(z,i,1);add(plus(z,i),a,1)}
   ck([...v.values()].every(x=>x===0),'chain boundary');c.boundary++;
  }
  ck([...multiplicity.values()].every(x=>x<=d*b**(d-1)),'ribbon local inventory cap');c.boundary++;
 }
 // Original plaquette in the seam chart: each fine variable is an internal
 // link or a relative seam coordinate; each reference is shared by its face.
 // Four distinct fine variables, at most four reference occurrences.
 for(let t=0;t<128;t++){
  const H=[G[rnd(8)],G[rnd(8)]],K=[G[rnd(8)],G[rnd(8)]];
  const X=Array.from({length:4},()=>[G[rnd(8)],G[rnd(8)]]);
  for(let bits=0;bits<64;bits++){
   const f=X.map((p,j)=>p[bits>>j&1]),h=H[bits>>4&1],k=K[bits>>5&1];
   // normal lower seam, upper internal, upper seam inverse, lower internal inverse
   const word=mul(mul(mul(mul(mul(f[0],h),f[1]),inv(h)),inv(f[2])),inv(f[3]));
   const coarse=mul(h,inv(h));ck(eq(coarse,one),'one seam coarse word');
   ck(norm(word)<=4*f.reduce((s,a)=>s+norm(a),0),'all orientations one seam energy');c.orientationBounds++;c.oneDirection++;
   // Two crossing directions retain a genuine coarse plaquette.
   const h2=G[(t+2)%8],k2=G[(t+5)%8],p=mul(mul(h,k2),inv(mul(k,h2)));
   if(!eq(p,one))c.coarseNonzero++;
   c.twoDirection++;
  }
 }
 ck(c.coarseNonzero>0,'coarse obstruction control');return c
}
module.exports={campaign};if(require.main===module)console.log(JSON.stringify(campaign()));
