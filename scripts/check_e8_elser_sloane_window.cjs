// Johl Brown / DASHI: selected Coxeter chart of the ORIGINAL Elser-Sloane
// window, not a 600-cell substitute. Elser/Sloane 1987, sections 3-4,
// DOI 10.1088/0305-4470/20/18/016: projected E8 Voronoi, 240 inequalities.
// Exact Q(sqrt(5)) arithmetic and checked feasibility/Farkas certificates.
function audit(source,coxeterAudit,options=null){
 const c=coxeterAudit(source,true),{G,w,F,A,roots}=c,ok=(b,m)=>{if(!b)throw Error(m)};
 const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a};
 const q=(a,b=0n,d=1n)=>{a=BigInt(a);b=BigInt(b);d=BigInt(d);if(!d)throw Error("zero denominator");if(d<0n){a=-a;b=-b;d=-d}let h=gcd(gcd(a,b),d);return [a/h,b/h,d/h]};
 const z=q(0),one=q(1),plus=(x,y)=>q(x[0]*y[2]+y[0]*x[2],x[1]*y[2]+y[1]*x[2],x[2]*y[2]),neg=x=>q(-x[0],-x[1],x[2]),sub=(x,y)=>plus(x,neg(y)),mul=(x,y)=>q(x[0]*y[0]+5n*x[1]*y[1],x[0]*y[1]+x[1]*y[0],x[2]*y[2]),div=(x,y)=>mul(x,q(y[0]*y[2],-y[1]*y[2],y[0]*y[0]-5n*y[1]*y[1]));
 const sign=x=>{let [a,b]=x;if(!a)return b>0n?1:b<0n?-1:0;if(!b||a>0n&&b>0n||a<0n&&b<0n)return a>0n?1:-1;let k=a*a-5n*b*b;return k>0n?(a>0n?1:-1):(b>0n?1:-1)};
 const eq=(x,y)=>sign(sub(x,y))===0, dot=(a,b)=>a.reduce((s,x,i)=>plus(s,mul(x,b[i])),z);
 const I=Array.from({length:8},(_,i)=>Array.from({length:8},(_,j)=>+(i===j))),mm=(a,b)=>a.map(r=>b[0].map((_,j)=>r.reduce((s,x,i)=>s+x*b[i][j],0))),mv=(m,v)=>m.map(r=>r.reduce((s,x,i)=>s+x*v[i],0)),id=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0),key=x=>x.join(","),equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const P=I.map((r,i)=>r.map((v,j)=>q(5*v,2*A[i][j]+v,10))),M=P.map((r,i)=>r.map((x,j)=>sub(q(I[i][j]),x)));
 const qm=(a,b)=>a.map(r=>b[0].map((_,j)=>dot(r,b.map(t=>t[j])))),qv=(m,v)=>m.map(r=>dot(r,v));
 const ident=I.map(r=>r.map(x=>q(x)));
 ok(qm(P,P).every((r,i)=>r.every((v,j)=>eq(v,P[i][j])))&&qm(M,M).every((r,i)=>r.every((v,j)=>eq(v,M[i][j]))),"orthogonal projections");
 const gram=G.map(r=>r.map(x=>q(x))),gdot=(x,y)=>dot(x,qv(gram,y));
 const vectors=roots.map(r=>r.map(x=>q(x))),projected= vectors.map(v=>qv(M,v));
 // Choose a rank-four physical column basis by exact elimination.
 const rank=rows=>{let m=rows.map(r=>r.slice()),k=0;for(let j=0;j<m[0].length;j++){let i=m.findIndex((r,i)=>i>=k&&sign(r[j]));if(i<0)continue;[m[i],m[k]]=[m[k],m[i]];for(let h=k+1;h<m.length;h++)if(sign(m[h][j])){let t=div(m[h][j],m[k][j]);m[h]=m[h].map((x,l)=>sub(x,mul(t,m[k][l])))}k++}return k};
 const basis=[];for(let i=0;i<8;i++){let v=P.map(r=>r[i]);if(rank([...basis,v])>basis.length)basis.push(v)}ok(basis.length===4,"physical basis");
 const rows=vectors.map(v=>basis.map(b=>gdot(v,b)));
 // Deterministic incremental fixed-dimensional feasibility. A violated
 // inequality may be made tight: segment from current feasible point to
 // any hypothetical new solution crosses its hyperplane. Eliminate one
 // coordinate, recurse on preceding constraints, lift solution exactly.
 // Infeasible subproblem gives a sparse nonnegative Farkas combination.
 function solve(cs,n){
  let x=Array(n).fill(z);
  for(let i=0;i<cs.length;i++){
   let h=cs[i];if(sign(sub(dot(h.a,x),h.b))<=0)continue;
   const j=h.a.findIndex(sign);
   if(j<0)return {bad:new Map([[i,one]])};
   const others=Array.from({length:n},(_,k)=>k).filter(k=>k!==j);
   const ratios=cs.slice(0,i).map(r=>div(r.a[j],h.a[j]));
   const reduced=cs.slice(0,i).map((r,k)=>({a:others.map(l=>sub(r.a[l],mul(ratios[k],h.a[l]))),b:sub(r.b,mul(ratios[k],h.b))}));
   const s=solve(reduced,n-1);
   if(s.bad){let coeff=z;const bad=new Map(s.bad);for(const [k,t] of bad)coeff=sub(coeff,mul(t,ratios[k]));ok(sign(coeff)>=0,"Farkas lift sign");bad.set(i,coeff);return {bad}}
   const v=s.x;let t=div(sub(h.b,dot(others.map(l=>h.a[l]),v)),h.a[j]);x=Array(n);x[j]=t;others.forEach((l,k)=>x[l]=v[k]);
  }
  return {x};
 }

 // Reusable exact source-window receiver. Input is an arbitrary point
 // in the original cyclic chart over Q(sqrt(5)), projected internally.
 // Closure policy: classify exterior / boundary / interior, never
 // silently perturb a boundary point. The original exact LP is reused.
 function classifyInternal(y){
  ok(y.length===8&&y.every(x=>Array.isArray(x)&&x.length===3),"Q(sqrt5) vector");
  y=y.map(t=>q(...t));ok(qv(M,y).every((x,i)=>eq(x,y[i])),"not in internal subspace");
  const cs=rows.map((a,i)=>({a,b:sub(one,gdot(vectors[i],y))}));
  const checkFeasible=(constraints,x)=>constraints.every(r=>sign(sub(dot(r.a,x),r.b))<=0);
  const checkDual=(constraints,bad,strict)=>{let a=Array(4).fill(z),b=z,total=z;
   for(const [i,t] of bad){ok(Number.isInteger(i)&&i>=0&&i<constraints.length&&sign(t)>=0,"dual weight");a=a.map((v,j)=>plus(v,mul(t,constraints[i].a[j])));b=plus(b,mul(t,constraints[i].b));total=plus(total,t)}
   ok(a.every(v=>!sign(v))&&(strict?sign(b)<0:!sign(b)&&sign(total)>0),"invalid dual");return {b,total};
  };
  const encode=x=>x.map(t=>t.map(String)),weights=m=>[...m].filter(([,t])=>sign(t)).map(([i,t])=>[i,t.map(String)]);
  const result=solve(cs,4);
  if(result.bad){checkDual(cs,result.bad,true);return {kind:"exterior",weights:weights(result.bad)}}
  let x=result.x;ok(checkFeasible(cs,x),"invalid initial lift");
  const active=cs.map((r,i)=>({r,i})).filter(({r})=>!sign(sub(r.b,dot(r.a,x))));
  if(active.length){
   // A strict feasible lift exists iff there is a direction decreasing
   // every active inequality. Normalize that direction to decrease by 1.
   const tangent=active.map(({r})=>({a:r.a,b:neg(one)})),direction=solve(tangent,4);
   if(direction.bad){
    checkDual(tangent,direction.bad,true);
    const dual=new Map([...direction.bad].map(([i,t])=>[active[i].i,t]));
    checkDual(cs,dual,false);
    return {kind:"boundary",coordinates:encode(x),weights:weights(dual)};
   }
   ok(checkFeasible(tangent,direction.x),"invalid inward direction");
   let step=one;
   for(const r of cs){const rate=dot(r.a,direction.x),slack=sub(r.b,dot(r.a,x));
    if(sign(rate)>0){ok(sign(slack)>0,"active constraint increases");const bound=div(slack,mul(q(2),rate));if(sign(sub(bound,step))<0)step=bound;}
   }
   ok(sign(step)>0,"nonpositive inward step");
   x=x.map((a,i)=>plus(a,mul(step,direction.x[i])));
  }
  ok(cs.every(r=>sign(sub(r.b,dot(r.a,x)))>0),"invalid strict lift");
  return {kind:"interior",coordinates:encode(x)};
 }
 function classifyPoint(v){ok(v.length===8,"point dimension");return classifyInternal(qv(M,v.map(x=>Array.isArray(x)?q(...x):q(x))))}
 // Early return before shell/hull census; same exact root constraints,
 // same source projection and same LP, no alternate acceptance window.
 if(options&&options.query)return classifyPoint(options.query);
 if(options&&options.internal)return classifyInternal(options.internal);
 if(options&&options.receiver)return {classifyPoint,classifyInternal,project:v=>qv(M,v.map(x=>Array.isArray(x)?q(...x):q(x))).map(t=>t.map(String)),physicalBasis:basis.map(v=>v.map(t=>t.map(String)))};

 let lpCalls=0,certificates=0;const windowReceipts=[];
 const window=v=>{const y=qv(M,v.map(x=>q(x))),cs=rows.map((a,i)=>({a,b:sub(one,gdot(vectors[i],y))}));lpCalls++;
  const s=solve(cs,4);
  if(s.bad){let a=Array(4).fill(z),b=z;for(const [i,t] of s.bad){ok(sign(t)>=0,"negative Farkas");a=a.map((v,j)=>plus(v,mul(t,cs[i].a[j])));b=plus(b,mul(t,cs[i].b))}
   ok(a.every(v=>!sign(v))&&sign(b)<0,"invalid Farkas certificate");certificates++;windowReceipts.push({point:v,kind:'farkas',weights:[...s.bad].map(([i,t])=>[i,t.map(String)])});return false;
  }
  ok(cs.every(r=>sign(sub(dot(r.a,s.x),r.b))<=0),"invalid feasible certificate");certificates++;windowReceipts.push({point:v,kind:'feasible',coordinates:s.x.map(t=>t.map(String))});return true;
 };
 // Actual H4 lifts: paired orthogonal root reflections preserve A and G.
 const refl=r=>I.map((v,i)=>v.map((x,j)=>x-r[i]*mv(G,r)[j]));
 const small=roots.filter(r=>id(r,mv(G,mv(A,r)))===-2);
 const lifts=small.map(r=>{let t=mv(F,r);ok(id(r,mv(G,t))===0,"orthogonal root pair");return mm(refl(r),refl(t))});
 for(const h of lifts){ok(equal(mm(h,A),mm(A,h)),"H4 lift preserves projection");ok(equal(mm(h,h),I),"reflection lift involution")}
 // Select a compact generating set by orbit coverage; all 120 actors
 // remain available for the shell partition, independent of choice.
 const shell4=new Map();for(const a of roots)for(const b of roots)if(id(a,mv(G,b))===0){const v=a.map((x,i)=>x+b[i]);shell4.set(key(v),v)}
 ok(shell4.size===2160,"norm-four shell");
 let orbits=[],accepted={};for(const [n,shell] of [[2,roots],[4,[...shell4.values()]]]){
  const seen=new Set();let count=0;for(const v of shell){if(seen.has(key(v)))continue;let orbit=[v];seen.add(key(v));for(let i=0;i<orbit.length;i++)for(const h of lifts){let u=mv(h,orbit[i]),k=key(u);if(!seen.has(k)){seen.add(k);orbit.push(u)}}
   const inside=window(v);if(inside)count+=orbit.length;orbits.push({norm:n,size:orbit.length,accepted:inside,representative:v,internalNorm:qv(M,v.map(x=>q(x))).reduce((_,__,i,a)=>i===a.length-1?gdot(a,a).map(String):null,null)});
  }ok(seen.size===shell.length,"orbit shell coverage");accepted[n]=count;
 }
 ok(accepted[2]===120&&accepted[4]===120,"original Elser-Sloane shell counts");
 // Check exact closure under inflation for representative accepted points:
 // the general proof is central symmetry + convexity of projected Voronoi.
 for(const o of orbits.filter(x=>x.accepted))ok(window(mv(F,o.representative)),"inflated accepted representative");
 
 // Literal source Table I: doubled orthonormal coordinates of 1 and sigma
 // on the four quaternion axes. Multiplication by tau=1-sigma is
 // (a,b)->(a-b,-a), since sigma*tau=-1.
 const tab=I.slice(0,4).map((_,i)=>I[i].map((v,j)=>2*(v+I[i+4][j]))).concat([
 [-1,1,1,1,1,-1,-1,-1],[-1,-1,1,-1,1,1,-1,1],
 [-1,-1,-1,1,1,1,1,-1],[-1,1,-1,-1,1,-1,1,1]]);
 const transpose=m=>m[0].map((_,i)=>m.map(r=>r[i]));
 const inv=m=>{let t=m.map((r,i)=>[...r.map(x=>q(x)),...I[i].map(x=>q(x))]);for(let j=0;j<8;j++){let k=t.findIndex((r,i)=>i>=j&&sign(r[j]));ok(k>=0,"invert");[t[k],t[j]]=[t[j],t[k]];let d=t[j][j];t[j]=t[j].map(x=>div(x,d));for(let i=0;i<8;i++)if(i!==j){let a=t[i][j];t[i]=t[i].map((x,l)=>sub(x,mul(a,t[j][l])))}}return t.map(r=>r.slice(8))};
 const tabM=transpose(tab),tabAct=I.map((r,i)=>r.map((_,j)=>i<4?(j===i?1:j===i+4?-1:0):(j===i-4?-1:0)));
 const origF=qm(qm(tabM.map(r=>r.map(x=>q(x))),tabAct.map(r=>r.map(x=>q(x)))),inv(tabM));
 const orig2=origF.map(r=>r.map(x=>{const t=mul(x,q(2));ok(t[1]===0n&&t[2]===1n,"original S denominator");return Number(t[0])}));
 const origRoots=[];for(let i=0;i<8;i++)for(let j=i+1;j<8;j++)for(const a of [-2,2])for(const b of [-2,2])origRoots.push(I[i].map((_,k)=>k===i?a:k===j?b:0));
 for(let m=0;m<256;m++){const v=I.map((_,j)=>(m>>j)&1?-1:1);if(v.filter(x=>x<0).length%2===0)origRoots.push(v)}
 const origSet=new Set(origRoots.map(key)),origAct=v=>mv(orig2,v).map(x=>x/2);
 const eligible=origRoots.filter(v=>id(v,origAct(v))===0);
 ok(eligible.length===120&&eligible.every(v=>origSet.has(key(origAct(v)))),"literal source small roots");
 // Select four paired roots spanning rank eight, then reverse-solve
 // matching Gram including cross terms. Match does not depend on labels.
 const chosen=[];for(const r of small){const v=[r,mv(F,r)];if(rank([...chosen.flatMap(x=>[x,mv(F,x)]),...v].map(r=>r.map(x=>q(x))))===2*(chosen.length+1))chosen.push(r);if(chosen.length===4)break}
 ok(chosen.length===4,"paired basis");
 const target=chosen.flatMap(x=>[x,mv(F,x)]),metric=(x,y)=>id(x,mv(G,y));
 const match=[];
 function search(i){if(i===4)return true;for(const x of eligible){const y=origAct(x),a=[x,y],b=match.flatMap(x=>[x,origAct(x)]);if(a.every((v,j)=>b.every((u,k)=>id(v,u)===4*metric(target[2*i+j],target[k])))){match.push(x);if(search(i+1))return true;match.pop()}}return false}
 ok(search(0),"source H4 paired basis match");
 const sourceBasis=transpose(match.flatMap(x=>[x,origAct(x)])),targetBasis=transpose(target);
 const chart=qm(sourceBasis.map(r=>r.map(x=>q(x))),inv(targetBasis));
 const chartInt=chart.map(r=>r.map(x=>{ok(x[1]===0n&&x[2]===1n,"integral doubled chart");return Number(x[0])}));
 ok(equal(mm(transpose(chartInt),chartInt),G.map(r=>r.map(x=>4*x))),"original metric intertwiner");
 ok(equal(mm(orig2,chartInt),mm(chartInt,F).map(r=>r.map(x=>2*x))),"literal source inflation intertwiner");
 ok(new Set(roots.map(r=>key(mv(chartInt,r)))).size===240&&roots.every(r=>origSet.has(key(mv(chartInt,r)))),"literal root set bijection");
 // Table II (all permutations, specified sign parity), scale coordinates
 // by 12; exact root half-space test uses doubled roots, bound 24.
 const patterns=[[[12,0,0,0,0,0,0,0],null,16],[[6,6,6,6,0,0,0,0],null,1120],[[9,3,3,3,3,3,3,3],1,1024],[[4,4,4,4,4,4,4,4],1,128],[[8,4,4,4,4,0,0,0],null,8960],[[6,6,6,2,2,2,2,2],1,7168],[[10,2,2,2,2,2,2,2],0,1024]];
 function perms(a){let out=[];function go(v,rest){if(!rest.length){out.push(v);return}let seen=new Set();for(let i=0;i<rest.length;i++)if(!seen.has(rest[i])){seen.add(rest[i]);go([...v,rest[i]],rest.filter((_,j)=>j!==i))}}go([],a);return out}
 const vertexMap=new Map(),norms={};let inequalities=0;
 for(const [pattern,parity,count] of patterns){const start=vertexMap.size;for(const a of perms(pattern)){const nz=a.map((x,i)=>x?i:-1).filter(i=>i>=0);for(let m=0;m<2**nz.length;m++){const v=a.slice();let bits=0;for(let j=0;j<nz.length;j++)if(m>>j&1){v[nz[j]]*=-1;bits++}if(parity!==null&&bits%2!==parity)continue;
  ok(origRoots.every(r=>id(v,r)<=24),"source Table II Voronoi inequality");inequalities+=240;
  const b=v.map((x,i)=>x-mv(orig2,v)[i]); // projection (5v+sqrt5*(I-2S)v)/120
  const p=[...v,...b],k=key(p);ok(!vertexMap.has(k),"rational projection injective");vertexMap.set(k,p);
  const sq=q(5*id(v,v),id(v,b),1440); // ||Pminus(v/12)||²
  const nk=sq.map(String).join(",");norms[nk]=(norms[nk]||0)+1;
 }}ok(vertexMap.size-start===count,"source Table II count")}
 ok(vertexMap.size===19440,"literal projected Voronoi hull generators");

 
 // The four paired simple reflections give the literal H4 action.
 const ip=(x,y)=>{const h=metric(x,y),k=metric(x,mv(A,y));return [3*h+k,h+k]};
 const is=(i,j,p)=>equal(ip(small[i],small[j]),p);
 let simple;
 outer:for(let i=0;i<120;i++)for(let j=0;j<120;j++)if(is(i,j,[-1,-1]))for(let k=0;k<120;k++)if(is(j,k,[-2,0])&&is(i,k,[0,0]))for(let l=0;l<120;l++)if(is(k,l,[-2,0])&&is(i,l,[0,0])&&is(j,l,[0,0])){simple=[i,j,k,l];break outer}
 ok(simple,"H4 simple chain");
 const group=[I],gseen=new Set([key(I.flat())]);for(let i=0;i<group.length;i++)for(const j of simple){const m=mm(lifts[j],group[i]),k=key(m.flat());if(!gseen.has(k)){gseen.add(k);group.push(m)}}
 ok(group.length===14400,"actual H4 group order");
 const chartInv=inv(chartInt);
 const stdLifts=simple.map(j=>{const m=qm(mm(chartInt,lifts[j]).map(r=>r.map(x=>q(x))),chartInv);const d=m.flat().reduce((a,x)=>{ok(x[1]===0n,"rational lift");return a*x[2]/gcd(a,x[2])},1n);return {d:Number(d),m:m.map(r=>r.map(x=>Number(x[0]*d/x[2])))}});
 const byVector=new Map([...vertexMap.values()].map(p=>[key(p.slice(0,8)),p]));
 const projections=[...byVector.values()];
 const normKey=p=>q(5*id(p.slice(0,8),p.slice(0,8)),id(p.slice(0,8),p.slice(8)),1440).map(String).join(",");
 const candidate=p=>["5,2,10","20,8,45"].includes(normKey(p));
 const hull=projections.filter(candidate);ok(hull.length===720,"candidate 120+600");
 const seenV=new Set(),vorOrbits=[];
 for(const p of projections){const v=p.slice(0,8);if(seenV.has(key(v)))continue;const o=[v];seenV.add(key(v));for(let i=0;i<o.length;i++)for(const h of stdLifts){const x=mv(h.m,o[i]).map(x=>x/h.d),k=key(x);ok(byVector.has(k),"actual Table II symmetry");if(!seenV.has(k)){seenV.add(k);o.push(x)}}
  vorOrbits.push({p,size:o.length,norm:normKey(p),candidate:candidate(p)});
 }
 ok(seenV.size===19440,"Voronoi orbit coverage");
 const pDot=(p,t)=>q(5*id(p.slice(0,8),t.slice(0,8)),id(p.slice(0,8),t.slice(8)),1440);
 let exposed=0,exposureChecks=0;
 for(const o of vorOrbits.filter(o=>o.candidate)){const self=pDot(o.p,o.p);for(const t of projections){if(t===o.p)continue;ok(sign(sub(self,pDot(o.p,t)))>0,"candidate radial exposure");exposureChecks++}exposed+=o.size}
 ok(exposed===720,"720 exposed vertices");
 // Explicit convex combination certificates obtained from a Farkas
 // infeasibility certificate for a strict separating hyperplane.
 const internal=[];const pp=p=>p.slice(0,8).map((a,i)=>q(5*a,p[i+8],120));
 for(const t of hull){let v=pp(t);if(rank([...internal,v])>internal.length)internal.push(v);if(internal.length===4)break}
 const coords=p=>internal.map(v=>dot(v,pp(p)));
 const hullRows=hull.map(p=>({a:coords(p),b:one}));
 let contained=0,containmentProofs=0,maxSupport=0;const containmentReceipts=[];
 for(const o of vorOrbits.filter(o=>!o.candidate)){
  const a=coords(o.p);
  const ordered=hullRows.map((r,i)=>({r,i,s:pDot(o.p,hull[i])})).sort((a,b)=>sign(sub(b.s,a.s)));
  const cs=ordered.map(x=>x.r);cs.push({a:a.map(neg),b:q(-1000001,0,1000000)});
  const s=solve(cs,4);ok(s.bad,"candidate hull separation unexpectedly feasible");
  const t=s.bad.get(cs.length-1);ok(t&&sign(t)>0,"target coefficient");
  let total=z,vec=Array(4).fill(z),support=0;const weights=[];
  for(const [i,w] of s.bad){if(i===cs.length-1||!sign(w))continue;const c=div(w,t);ok(sign(c)>0,"convex weight");total=plus(total,c);vec=vec.map((v,j)=>plus(v,mul(c,cs[i].a[j])));support++;weights.push({vertex:hull[ordered[i].i].slice(0,8),weight:c.map(String)})}
  ok(vec.every((v,j)=>eq(v,a[j]))&&sign(sub(total,one))<=0,"exact convex containment "+o.norm);
  containmentReceipts.push({point:o.p.slice(0,8),orbit:o.size,weights,originWeight:sub(one,total).map(String)});contained+=o.size;containmentProofs++;maxSupport=Math.max(maxSupport,support);
 }
 ok(contained+exposed===19440,"exact 720 vertex hull");

 return {windowReceipts,containmentReceipts,physicalBasisVectors:basis.map(v=>v.map(t=>t.map(String))),h4SimpleRoots:simple.map(i=>small[i]),h4GroupOrder:group.length,voronoiOrbitSizes:vorOrbits.map(o=>({size:o.size,norm:o.norm,vertex:o.candidate})),exposed,contained,exposureChecks,containmentProofs,maxSupport,sourceChart:chartInt,originalInflationTwice:orig2,voronoiGenerators:vertexMap.size,voronoiInequalities:inequalities,projectedNormDistribution:norms,physicalBasis:4,pairedReflectionLifts:lifts.length,shells:{2:roots.length,4:shell4.size},accepted,orbits,lpCalls,certificates};
}
const fs=require('node:fs'),path=require('node:path');
const {audit:coxeterAudit}=require('./check_e8_coxeter_golden_phase_weld.cjs');
if(require.main===module)console.log(JSON.stringify(audit(fs.readFileSync(path.join(__dirname,'exceptional_e8_centralizer_transport.py'),'utf8'),coxeterAudit),null,2));
module.exports={audit};
