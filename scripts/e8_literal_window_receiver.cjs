// Johl Brown / DASHI, ChatGPT-assisted. Original Elser–Sloane and recursive LP/Farkas prior art retained.
function receiver(data){
 const ok=(b,m)=>{if(!b)throw Error(m)},range=n=>Array.from({length:n},(_,i)=>i),I=range(8),gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a};
 const q=(a,b=0n,d=1n)=>{a=BigInt(a);b=BigInt(b);d=BigInt(d);ok(d!==0n,"zero denominator");if(d<0n){a=-a;b=-b;d=-d}const g=gcd(gcd(a,b),d);return [a/g,b/g,d/g]};
 const z=q(0),one=q(1),plus=(x,y)=>q(x[0]*y[2]+y[0]*x[2],x[1]*y[2]+y[1]*x[2],x[2]*y[2]),neg=x=>q(-x[0],-x[1],x[2]),sub=(x,y)=>plus(x,neg(y)),mul=(x,y)=>q(x[0]*y[0]+5n*x[1]*y[1],x[0]*y[1]+x[1]*y[0],x[2]*y[2]),div=(x,y)=>mul(x,q(y[0]*y[2],-y[1]*y[2],y[0]*y[0]-5n*y[1]*y[1]));
 const sign=x=>{let [a,b]=x;if(!a)return b>0n?1:b<0n?-1:0;if(!b||(a>0n&&b>0n)||(a<0n&&b<0n))return a>0n?1:-1;let k=a*a-5n*b*b;return k>0n?(a>0n?1:-1):(b>0n?1:-1)};
 const eq=(a,b)=>sign(sub(a,b))===0, dot=(a,b)=>a.reduce((s,x,i)=>plus(s,mul(x,b[i])),z),vadd=(a,b)=>a.map((x,i)=>plus(x,b[i])),vs=(a,c)=>a.map(x=>mul(x,c)),zeros=n=>Array(n).fill(z),veq=(a,b)=>a.every((x,i)=>eq(x,b[i]));
 const L=data.originalInflationTwice,K=L.map((row,i)=>row.map((v,j)=>v-+(i===j))),S=data.sourceChart;
 const eye=I.map(i=>I.map(j=>+(i===j))),mat=(a,b)=>a.map(r=>b[0].map((_,j)=>r.reduce((s,x,i)=>s+x*b[i][j],0)));
 ok(JSON.stringify(mat(K,K))===JSON.stringify(eye.map(r=>r.map(x=>5*x))),"K²");ok(K.every((r,i)=>r.every((x,j)=>x===K[j][i])),"K symmetry");
 const N=sign=>eye.map((row,i)=>row.map((v,j)=>q(5*v,sign*K[i][j],10))),P=N(1),M=N(-1),mv=(a,v)=>a.map(r=>dot(r,v)),source=x=>mv(S.map(r=>r.map(t=>q(t))),x.map(t=>q(t)));
 const basis=range(4).map(j=>P.map(r=>r[j]));
 // Upper-left block is ((5+s)/10)I, so these four columns are independent;
 // trace K=0 and K²=5I imply rank P=4.
 ok(range(4).every(i=>range(4).every(j=>K[i][j]===+(i===j))),"physical basis");
 const roots=[];for(let i=0;i<8;i++)for(let j=i+1;j<8;j++)for(const a of [-2,2])for(const b of [-2,2])roots.push(I.map(k=>q(k===i?a:k===j?b:0)));
 for(let m=0;m<256;m++){const v=I.map(j=>(m>>j)&1?-1:1);if(v.filter(t=>t<0).length%2===0)roots.push(v.map(t=>q(t)))}
 ok(roots.length===240,"root count");
 const rows=roots.map(r=>basis.map(b=>dot(r,b))),four=q(4);
 // Original check_e8_elser_sloane_window.cjs recursive feasibility method,
 // generalized to a public arbitrary-field receiver. Each branch eliminates
 // one dimension and only earlier inequalities; no numerical tolerances.
 // Ordered RHS module: coefficients and elimination weights remain scalar.
 function solve(cs,n,rhs={zero:z,add:plus,sub,scale:mul,sign}){
  const rd=(a,x)=>a.reduce((s,v,i)=>rhs.add(s,rhs.scale(x[i],v)),rhs.zero);
  let x=Array(n).fill(rhs.zero);
  for(let i=0;i<cs.length;i++){
   const h=cs[i];if(rhs.sign(rhs.sub(rd(h.a,x),h.b))<=0)continue;
   const j=h.a.findIndex(sign);if(j<0)return {bad:new Map([[i,one]])};
   const others=range(n).filter(k=>k!==j),ratios=cs.slice(0,i).map(r=>div(r.a[j],h.a[j]));
   const reduced=cs.slice(0,i).map((r,k)=>({a:others.map(l=>sub(r.a[l],mul(ratios[k],h.a[l]))),b:rhs.sub(r.b,rhs.scale(h.b,ratios[k]))}));
   const s=solve(reduced,n-1,rhs);
   if(s.bad){let coeff=z;const bad=new Map(s.bad);for(const [k,t] of bad)coeff=sub(coeff,mul(t,ratios[k]));ok(sign(coeff)>=0,"Farkas lift sign");bad.set(i,coeff);return {bad}}
   const t=rhs.scale(rhs.sub(h.b,rd(others.map(l=>h.a[l]),s.x)),div(one,h.a[j]));x=Array(n);x[j]=t;others.forEach((l,k)=>x[l]=s.x[k]);
  }
  return {x};
 }
 const lift=(y,x)=>basis.reduce((v,b,j)=>vadd(v,vs(b,x[j])),y);
 const normal=weights=>[...weights].reduce((v,[i,a])=>vadd(v,vs(roots[i],a)),zeros(8));
 const total=weights=>[...weights].reduce((s,[i,a])=>plus(s,a),z);
 const margin=u=>roots.map(r=>sub(four,dot(r,u))).reduce((a,b)=>sign(sub(a,b))<=0?a:b);
 // Canonical exact field values and dimensions at the trust boundary.
 const scalarValid=t=>Array.isArray(t)&&t.length===3&&t.every(x=>typeof x==="bigint")&&t[2]>0n&&gcd(gcd(t[0],t[1]),t[2])===1n;
 const vectorValid=v=>Array.isArray(v)&&v.length===8&&v.every(scalarValid);
 function verify(y,c){
  ok(vectorValid(y),"invalid internal coordinate encoding");
  ok(c&&["interior","boundary","outside"].includes(c.kind),"kind");
  ok(veq(mv(M,y),y),"not internal");
  if(c.kind!=="outside")ok(vectorValid(c.lift),"invalid lift encoding");
  if(c.kind==="interior")ok(scalarValid(c.margin),"invalid margin encoding");
  else ok(c.weights instanceof Map&&[...c.weights].every(([,t])=>scalarValid(t)),"invalid weight encoding");
  if(c.kind!=="outside"){
   ok(veq(mv(M,c.lift),y),"wrong lift");ok(sign(margin(c.lift))>=0,"invalid feasible lift");
  }
  if(c.kind==="interior"){ok(sign(c.margin)>0&&eq(c.margin,margin(c.lift)),"strict margin");return true}
  ok(c.kind==="boundary"||c.kind==="outside","kind");
  ok(c.weights.size<=5&&[...c.weights].every(([i,a])=>Number.isInteger(i)&&i>=0&&i<240&&sign(a)>=0),"sparse nonnegative weights");
  const w=total(c.weights),n=normal(c.weights);ok(sign(w)>0&&veq(mv(M,n),n),"nonzero mass and physical annihilation");
  const gap=sub(dot(y,n),mul(four,w));ok(c.kind==="outside"?sign(gap)>0:eq(gap,z),"wrong support gap");
  return true;
 }
 function classify(y){
  ok(vectorValid(y)&&veq(mv(M,y),y),"input must be a canonical internal vector");
  const cs=rows.map((a,i)=>({a,b:sub(four,dot(roots[i],y))})),s=solve(cs,4);
  let out;
  if(s.bad)out={kind:"outside",weights:s.bad};
  else{
   const u=lift(y,s.x),slack=roots.map(r=>sub(four,dot(r,u))),active=I.slice(0,0);
   slack.forEach((t,i)=>{if(!sign(t))active.push(i)});
   if(!active.length)out={kind:"interior",lift:u,margin:margin(u)};
   else{
    const d=solve(active.map(i=>({a:rows[i],b:q(-1)})),4);
    if(d.bad)out={kind:"boundary",lift:u,weights:new Map([...d.bad].map(([j,t])=>[active[j],t]))};
    else{
     const direction=lift(zeros(8),d.x);let eps=one;
     for(let i=0;i<240;i++){const gain=dot(roots[i],direction);if(sign(gain)>0){const bound=div(slack[i],mul(q(2),gain));if(sign(sub(bound,eps))<0)eps=bound}}
     ok(sign(eps)>0,"positive perturbation");const v=vadd(u,vs(direction,eps));out={kind:"interior",lift:v,margin:margin(v)};
    }
   }
  }
  verify(y,out);return out;
 }
 function serialize(c){const out={kind:c.kind};if(c.lift)out.lift=c.lift.map(t=>t.map(String));if(c.margin)out.margin=c.margin.map(String);if(c.weights)out.weights=[...c.weights].map(([i,t])=>[i,t.map(String)]);return out}
 // Explicit parser for untrusted JSON receipts: reject noncanonical
 // encodings, duplicate root indices, unknown fields and mixed branches.
 function deserializePoint(v){
  const scalar=t=>{
   ok(Array.isArray(t)&&t.length===3&&t.every(x=>typeof x==="string"&&/^(0|-?[1-9][0-9]*)$/.test(x)),"integer decimal encoding");
   const a=t.map(BigInt);ok(scalarValid(a),"noncanonical field triple");return a;
  };
  ok(Array.isArray(v)&&v.length===8,"point dimension");return v.map(scalar);
 }
 function deserialize(c){
  ok(c&&typeof c==="object"&&!Array.isArray(c),"receipt object");
  const fields={interior:["kind","lift","margin"],boundary:["kind","lift","weights"],outside:["kind","weights"]};
  const wanted=fields[c.kind];ok(Array.isArray(wanted)&&Object.keys(c).length===wanted.length&&wanted.every(k=>Object.hasOwn(c,k)),"receipt shape");
  const scalar=t=>deserializePoint(Array(8).fill(t))[0],out={kind:c.kind};
  if(c.kind!=="outside")out.lift=deserializePoint(c.lift);
  if(c.kind==="interior")out.margin=scalar(c.margin);
  else{
   ok(Array.isArray(c.weights)&&c.weights.length>0&&c.weights.length<=5,"support size");
   out.weights=new Map();
   for(const item of c.weights){
    ok(Array.isArray(item)&&item.length===2,"weight pair");const [i,t]=item;
    ok(Number.isInteger(i)&&i>=0&&i<240&&!out.weights.has(i),"invalid or repeated root index");
    out.weights.set(i,scalar(t));
   }
  }
  return out;
 }
 function verifySerialized(y,c){return verify(deserializePoint(y),deserialize(c))}
 return {q,sign,eq,dot,vs,vadd,mv,M,P,source,classify,verify,serialize,deserializePoint,deserialize,verifySerialized,roots,solve,rows,basis,plus,sub,mul,div,neg,scalarValid,vectorValid};
}
function audit(data){
 const a=receiver(data),{q,sign,eq,dot,vs,mv,M,source,classify,serialize,verify}=a,ok=(b,m)=>{if(!b)throw Error(m)},receipts=[],counts={interior:0,boundary:0,outside:0};
 const test=(label,y,expect)=>{const c=classify(y);if(expect)ok(c.kind===expect,label+" "+c.kind+" != "+expect);counts[c.kind]++;receipts.push({label,y:y.map(t=>t.map(String)),...serialize(c)});return c};
 test("zero",Array(8).fill(q(0)),"interior");
 for(const [i,o] of data.orbits.entries()){const y=mv(M,source(o.representative));const c=test("original shell orbit "+i,y,o.accepted?null:"outside");ok((c.kind!=="outside")===o.accepted,"donor shell acceptance");test("negative orbit "+i,vs(y,q(-1)),c.kind)}
 // Recover a radial exposed point from the actual Table-II families.
 // v/6 is the doubled source coordinate. Maximum norm is exact by the
 // donor's previously executed full Table-II projected norm distribution.
 const patterns=[[12,0,0,0,0,0,0,0],[6,6,6,6,0,0,0,0],[9,3,3,3,3,3,3,3],[4,4,4,4,4,4,4,4],[8,4,4,4,4,0,0,0],[6,6,6,2,2,2,2,2],[10,2,2,2,2,2,2,2]];
 const parity=[null,null,1,1,null,1,0],K=data.originalInflationTwice.map((r,i)=>r.map((x,j)=>x-+(i===j)));
 let best=null,bestN=null;function permutations(x){if(!x.length)return [[]];let out=[],seen=new Set;for(let i=0;i<x.length;i++){if(seen.has(x[i]))continue;seen.add(x[i]);for(const t of permutations(x.filter((_,j)=>j!==i)))out.push([x[i],...t])}return out}
 let vertexCount=0;for(let k=0;k<patterns.length;k++)for(const p of permutations(patterns[k])){const nz=p.map((v,i)=>v?i:-1).filter(i=>i>=0);for(let m=0;m<2**nz.length;m++){let v=p.slice(),bits=0;for(let j=0;j<nz.length;j++)if(m>>j&1){v[nz[j]]*=-1;bits++}if(parity[k]!==null&&bits%2!==parity[k])continue;
 const aa=v.reduce((s,x)=>s+x*x,0),bb=v.reduce((s,x,i)=>s-x*K[i].reduce((t,b,j)=>t+b*v[j],0),0),n=q(5*aa,bb,360);vertexCount++;
 // Compare exact norm using field sign, avoiding floating sqrt.
 if(!bestN||sign(q(n[0]*bestN[2]-bestN[0]*n[2],n[1]*bestN[2]-bestN[1]*n[2],n[2]*bestN[2]))>0){best=v;bestN=n}
 }}
 ok(vertexCount===19440,"Table II count");const y=mv(M,best.map(t=>q(t,0,6)));ok(eq(dot(y,y),bestN),"norm scaling");
 test("exposed Table II point",y,"boundary");test("antipodal boundary",vs(y,q(-1)),"boundary");
 for(const d of [2,16,1024,65536]){test("inside radial "+d,vs(y,q(d-1,0,d)),"interior");test("outside radial "+d,vs(y,q(d+1,0,d)),"outside")}
 // Independent verifier rejects a deliberately corrupted boundary witness.
 let rejected=false;try{const c=classify(y);verify(vs(y,q(2)),c)}catch(e){rejected=true}ok(rejected,"wrong-point certificate accepted");
 return {counts,tableIIScanned:vertexCount,boundaryGenerator:best,boundaryNormDoubled:bestN.map(String),maxSupport:Math.max(...receipts.map(c=>c.weights?.length||0)),negativeControl:rejected,receipts};
}
module.exports={receiver,audit};
if(require.main===module){const fs=require('node:fs'),path=require('node:path');const data=JSON.parse(fs.readFileSync(path.join(__dirname,'../outputs/e8_elser_sloane_window_exact_receipt.json'),'utf8'));console.log(JSON.stringify(audit(data),null,2));}
