// Johl Brown / DASHI, ChatGPT-assisted. Classical orbit-stabilizer and Haar averaging; original Weyl actors reused.
// groupOrder function copied verbatim from #1579 d5cde55d94dffcb80b8c6f711448b6667dddffac scripts/check_t5_e8_joint_weyl_lift.cjs.
function groupOrder(gens){
 const n=gens[0].length,I=Array.from({length:n},(_,i)=>i),mul=(a,b)=>b.map(x=>a[x]),inv=a=>{let b=[];a.forEach((v,i)=>b[v]=i);return b},key=a=>a.join(","),isI=a=>a.every((v,i)=>v===i);
 for(const s of gens)if(s.length!==n||new Set(s).size!==n||s.some(x=>!Number.isInteger(x)||x<0||x>=n))throw Error("invalid generator");
 const S=gens.slice(),known=new Set(S.map(key)),levels=[];
 function rebuild(){levels.length=0;let rem=S.slice();for(let b=0;b<n;b++){let trans=new Map([[b,I]]),queue=[b];for(let k=0;k<queue.length;k++){let x=queue[k];for(const s of rem){let y=s[x];if(!trans.has(y)){trans.set(y,mul(s,trans.get(x)));queue.push(y)}}}levels.push({b,rem,trans,queue,inverse:new Map([...trans].map(([x,a])=>[x,inv(a)]))});rem=rem.filter(s=>s[b]===b);if(!rem.length)break;}}
 function sift(a,start){for(let k=start;k<levels.length;k++){const {b,inverse}=levels[k],p=inverse.get(a[b]);if(!p)return a;a=mul(p,a)}return a}
 let rounds=0,checks=0;
 while(true){rebuild();let fresh=null;outer:for(let l=0;l<levels.length;l++){const {rem,trans,queue,inverse}=levels[l];for(const x of queue)for(const s of rem){let a=sift(mul(inverse.get(s[x]),mul(s,trans.get(x))),l+1);checks++;if(!isI(a)){if(known.has(key(a)))throw Error("stalled");fresh=a;break outer}}}rounds++;if(!fresh)break;S.push(fresh);known.add(key(fresh));if(rounds>200)throw Error("too many");}
 let size=1n;for(const l of levels)size*=BigInt(l.queue.length);return {order:String(size),orbits:levels.map(l=>l.queue.length).filter(x=>x>1),strongGenerators:S.length,rounds,checks};
}

function orbitAudit(t,c,r,co,groupOrder,source){
 const ok=(x,m)=>{if(!x)throw Error(m)},key=x=>x.join(","),mod=x=>(x%3+3)%3,dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0),mv=(A,x)=>A.map(a=>dot(a,x));
 const U=JSON.parse(source.match(/U = np.array\((\[[\s\S]*?\])\s*,\s*dtype=int\)/)[1].replace(/,\s*\]/g,"]")),I=t.roots.map((_,i)=>i),gens=[...r.perms,...co.perms.slice(0,2)];
 function permutations(a){return a.length===0?[[]]:a.flatMap((v,i)=>permutations(a.filter((_,j)=>i!==j)).map(p=>[v,...p]))}
 const ps=permutations([0,1,2,3,4,5,6,7]).filter(p=>p.every((i,a)=>p.every((j,b)=>dot(t.S[i],t.S[j])===4*c.G[a][b])));ok(ps.length===1,"unique Dynkin chart");
 const p=ps[0],embed=x=>t.S[0].map((_,j)=>x.reduce((s,v,i)=>s+v*t.S[p[i]][j],0));
 const coords=new Map(c.roots.map(x=>[key(embed(x)),x])),xs=t.roots.map(x=>coords.get(key(x)));ok(xs.every(Boolean),"root chart");
 const canon=a=>{const m=new Map();return a.map(v=>{if(!m.has(v))m.set(v,m.size);return m.get(v)})};
 const partition=canon(xs.map(x=>key(mv(U,x).map(mod))));ok(new Set(partition).size===80,"80 root fibres");
 const transport=(p,a)=>{const out=[];p.forEach((j,i)=>out[j]=a[i]);return canon(out)};
 const seen=new Map([[key(partition),0]]),q=[partition],edges=[];
 for(let k=0;k<q.length;k++){const row=[];for(const g of gens){const a=transport(g,q[k]),id=key(a);if(!seen.has(id)){seen.set(id,q.length);q.push(a)}row.push(seen.get(id))}edges.push(row);ok(q.length<=10000,"partition orbit bound")}
 const rootOrder=BigInt(groupOrder(gens).order),orbit=BigInt(q.length);ok(rootOrder%orbit===0n,"orbit stabilizer");
 const preserving=edges[0].flatMap((v,i)=>v===0?[i]:[]);
 let collision=null;for(let a=0;a<gens.length&&!collision;a++)for(let i=0;i<240&&!collision;i++)for(let j=i+1;j<240;j++)if(partition[i]===partition[j]&&partition[gens[a][i]]!==partition[gens[a][j]]){collision={actor:a,left:xs[i],right:xs[j],leftImage:xs[gens[a][i]],rightImage:xs[gens[a][j]],before:mv(U,xs[i]).map(mod),after:[mv(U,xs[gens[a][i]]).map(mod),mv(U,xs[gens[a][j]]).map(mod)]};break}
 ok(collision,"fixed quotient obstruction");
 let covariance=0;const f=I.map(i=>(i*i*17+3*i)%101-50);
 const avg=(a,f)=>{let sums=[];for(let i=0;i<240;i++)sums[a[i]]=(sums[a[i]]||0)+f[i];return a.map(j=>sums[j])};
 for(let k=0;k<q.length;k++){let af=avg(q[k],f);for(let d=0;d<gens.length;d++){let g=gens[d],mf=[];g.forEach((j,i)=>mf[j]=f[i]);let bf=avg(q[edges[k][d]],mf);ok(g.every((j,i)=>bf[j]===af[i]),"moving partition covariance");covariance+=240}}
 let span=new Map([[key(Array(8).fill(0)),Array(8).fill(0)]]);for(let i=0;i<240;i++)for(let j=i+1;j<240;j++)if(partition[i]===partition[j]){let v=xs[i].map((x,k)=>mod(x-xs[j][k]));if(span.has(key(v)))continue;let old=[...span.values()];for(const a of old)for(let k=1;k<=2;k++){let b=a.map((x,i)=>mod(x+k*v[i]));span.set(key(b),b)}}
 ok(span.size===81&&[...span.values()].every(v=>mv(U,v).every(x=>mod(x)===0)),"root differences span kernel");
 // Signed lift: use original monomial actions; exact coefficient identity
 // conjugates the three-root average, retaining gauge instead of erasing it.
 const actions=[...r.actions,...co.actions.slice(0,2)],scales=[1,1,1,1,3,3];let signedChecks=0,plainFailures=0;
 for(let d=0;d<6;d++){const A=actions[d],g=gens[d],sign=A.slice(0,240).map((row,i)=>{ok(row.length===1&&row[0][0]===g[i]&&Math.abs(row[0][1])===scales[d],"original signed lift");return Math.sign(row[0][1])});
  for(let i=0;i<240;i++)for(let j=0;j<240;j++)if(partition[i]===partition[j]){const moved=q[edges[0][d]];ok(moved[g[i]]===moved[g[j]],"transported fibre");const coeff=sign[i]*sign[j];ok(coeff*sign[j]===sign[i],"signed conjugation");signedChecks++;if(coeff!==1)plainFailures++}
 }
 return {partitionOrbit:q.length,rootWeylOrder:String(rootOrder),idealStabilizerOrder:String(rootOrder/orbit),preservingGeneratorIndices:preserving,rootDifferenceSpan:span.size,movingPartitionCovarianceChecks:covariance,signedProjectionCoefficientChecks:signedChecks,ungaugedCoefficientFailures:plainFailures,collision,edges:edges.length*gens.length};
}
const fs=require('node:fs'),path=require('node:path');
const read=p=>fs.readFileSync(path.join(__dirname,p),'utf8');
const {build}=require('./check_t5_antipodal5_e8_chevalley.cjs');
const {liftAudit}=require('./check_t5_antipodal5_e8_rotation_lift.cjs');
const {crossAudit}=require('./check_t5_e8_tetracode_coxeter_crosschart.cjs');
const {audit}=require('./check_e8_coxeter_golden_phase_weld.cjs');
const t=read('check_tetracode_e8_explicit_map.py'),c=read('exceptional_e8_centralizer_transport.py');
console.log(JSON.stringify(orbitAudit(build(t),audit(c,true),liftAudit(t,build,true),crossAudit(t,c,build,audit,true),groupOrder,c),null,2));
