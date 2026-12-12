// JMD Vesper original finite geometry; independent DASHI verifier. No renderer or kernel claim.
import {readFileSync} from 'node:fs';
function audit(fixture){
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),key=a=>a.join(","),check=(v,msg)=>{if(!v)throw Error(msg);};
 const cases=[],graphs=[];
 for(const c of fixture.visual){
  const p=c.p;if(p<5)continue;
  const m=x=>((x%p)+p)%p;
  const pow=(a,n)=>{let r=1;while(n){if(n%2)r=m(r*a);a=m(a*a);n=Math.floor(n/2)}return r};
  let d=2;while(pow(d,(p-1)/2)!==p-1)d++;
  const Z=[0,0],I=[1,0],v=x=>[m(x),0],a=(x,y)=>[m(x[0]+y[0]),m(x[1]+y[1])],s=(x,y)=>[m(x[0]-y[0]),m(x[1]-y[1])],b=(x,y)=>[m(x[0]*y[0]+d*x[1]*y[1]),m(x[0]*y[1]+x[1]*y[0])],sq=x=>b(x,x),cube=x=>b(sq(x),x),inv=x=>{let n=m(x[0]*x[0]-d*x[1]*x[1]);check(n!==0,"zero denominator");let r=pow(n,p-2);return [m(x[0]*r),m(-x[1]*r)]},div=(x,y)=>b(x,inv(y)),fr=x=>[x[0],m(-x[1])];
  const j=t=>div(b(v(256),cube(a(s(sq(t),t),I))),b(sq(t),sq(s(I,t))));
  const n=(p-1)/2,co=[];let bin=1;
  for(let k=0;k<=n;k++){co.push(v(bin*bin));bin=m(bin*(n-k)*pow(k+1,p-2))}
  const roots=[],fib=new Map();
  for(let x=0;x<p;x++)for(let y=0;y<p;y++){let t=[x,y];if(eq(t,Z)||eq(t,I))continue;let h=Z;for(let k=n;k>=0;k--)h=a(b(h,t),co[k]);if(!eq(h,Z))continue;roots.push(t);let k=key(j(t));if(!fib.has(k))fib.set(k,[]);fib.get(k).push(t);}
  check(roots.length===n,"Hasse roots "+p);
  const edge=new Map();
  for(const [k,ts] of fib){
   let reference=null;
   for(const t of ts){
    let orb=new Set([t,s(I,t),inv(t),inv(s(I,t)),div(t,s(t,I)),div(s(t,I),t)].map(key));
    check(eq([...orb].sort(),ts.map(key).sort()),"S3 fibre "+p+" "+k);
    check(eq(j(fr(t)),fr(j(t))),"Frobenius "+p);
    const dest=[];
    for(const r of [Z,I,t]){
     let A=s(b(v(3),r),a(I,t)),B=a(s(b(v(3),sq(r)),b(b(v(2),a(I,t)),r)),t);
     let AA=b(v(-2),A),BB=s(sq(A),b(v(4),B));
     let jj=div(b(v(256),cube(s(sq(AA),b(v(3),BB)))),b(sq(BB),s(sq(AA),b(v(4),BB))));
     check(fib.has(key(jj)),"isogeny closure "+p);dest.push(key(jj));
    }
    dest.sort();if(reference===null)reference=dest;else check(eq(reference,dest),"representative-independent kernels "+p);
   }
   edge.set(k,reference);
  }
  for(const [k,ds] of edge){let f=key(fr(k.split(",").map(Number)));check(eq(edge.get(f),ds.map(z=>key(fr(z.split(",").map(Number)))).sort()),"edge Frobenius "+p)}
  const rational=[...fib.keys()].filter(k=>k.endsWith(",0")).map(k=>+k.split(",")[0]).sort((a,b)=>a-b);
  check(fib.size===c.total_j&&eq(rational,c.invariants.filter(j=>j.base_field).map(j=>j.j[0]).sort((a,b)=>a-b))&&rational.length===c.rational_j&&(rational.length===fib.size)===c.property_pass,"original visual data "+p);
  // A source extension basis is not declared: compare the conjugate pair by
  // minimal polynomial only if the basis is known; do not identify raw coefficients.
  const graph=fixture.graph.find(g=>g.p===p);
  if(graph){
   const ks=[...fib.keys()],solutions=[];
   function visit(ids){if(ids.length===ks.length){const actual=[];for(let i=0;i<ids.length;i++)for(let j=i;j<ids.length;j++){let x=edge.get(ids[i]).filter(z=>z===ids[j]).length,y=edge.get(ids[j]).filter(z=>z===ids[i]).length;let w=Math.max(x,y);if(w)actual.push([i,j,w]);}if(eq(actual,graph.edges.slice().sort((x,y)=>x[0]-y[0]||x[1]-y[1])))solutions.push(ids.slice());return;}
    let [code,ghost]=graph.nodes[ids.length];for(const k of ks){if(ids.includes(k)||ghost===k.endsWith(",0"))continue;if(code===6&&k!==key(v(1728)))continue;if(code===7&&k!==key(Z))continue;if(code<6&&(k===key(v(1728))||k===key(Z)))continue;visit([...ids,k]);}}
   visit([]);graphs.push({p,maxDirectedProjectionMatches:solutions.length,arrows:[...edge].map(([from,to])=>({from,to}))});
  }
  cases.push({p,roots:roots.length,vertices:fib.size,rational:rational.length,fibres:[...fib].map(([j,t])=>({j,t})),arrows:[...edge]});
 }
 const p=31,m=x=>((x%p)+p)%p,inv=x=>{for(let i=1;i<p;i++)if(m(x*i)===1)return i;throw Error("inverse")};
 const points=(A,B)=>{let r=[null];for(let x=0;x<p;x++)for(let y=0;y<p;y++)if(m(y*y-x*x*x-A*x-B)===0)r.push([x,y]);return r};
 const E=points(-1,0),F=points(20,17),T=[1,0];
 const add=(P,Q,A)=>{if(P===null)return Q;if(Q===null)return P;let [x,y]=P,[u,v]=Q;if(x===u&&m(y+v)===0)return null;let k=x===u?m((3*x*x+A)*inv(2*y)):m((v-y)*inv(u-x)),w=m(k*k-x-u);return [w,m(k*(x-w)-y)]};
 const phi=P=>{if(P===null||eq(P,T))return null;let [x,y]=P,z=inv(x-1);return [m(x+2*z),m(y*(1-2*z*z))]};
 const parse=s=>s==="O"?null:s.slice(1,-1).split(",").map(Number),fibre=new Map();
 for(const P of E){let image=phi(P);check(F.some(Q=>eq(Q,image)),"Velu codomain");check(eq(phi(add(P,T,-1)),image),"kernel translation");let k=JSON.stringify(image);if(!fibre.has(k))fibre.set(k,[]);fibre.get(k).push(P);}
 for(const [x,y,z] of fixture.qualia.fibers){let P=parse(x),Q=parse(y),R=parse(z);check(eq(add(P,T,-1),Q)&&eq(phi(P),R)&&eq(phi(Q),R),"original qualia row");}
 check(fibre.size===16&&[...fibre.values()].every(xs=>xs.length===2)&&fixture.qualia.fibers.length===16&&new Set(fixture.qualia.fibers.map(row=>JSON.stringify(parse(row[2])))).size===16,"complete qualia fibre");
 for(const P of E)for(const Q of E)check(eq(phi(add(P,Q,-1)),add(phi(P),phi(Q),20)),"Velu homomorphism");
 for(let k=0;k<2;k++){const cc=[];for(let x=0;x<p;x++)for(let y=0;y<p;y++)if(m((x-2*k)**2+y*y-4)===0)cc.push([x,y]);check(eq(cc,fixture.qualia[k?"circle_b":"circle_a"]),"circle "+k);}
 check(!fixture.qualia.circle_a.some(x=>fixture.qualia.circle_b.some(y=>eq(x,y))),"circle intersection");
 return {cases,graphs,qualia:{source:E.length,target:F.length,image:fibre.size,homomorphismPairs:E.length**2,circleCounts:[fixture.qualia.circle_a.length,fixture.qualia.circle_b.length]}};
}
const fixture=JSON.parse(readFileSync(new URL('./fixtures/jmd_vesper_finite_20261204.json',import.meta.url),'utf8'));
console.log(JSON.stringify(audit(fixture),null,2));
