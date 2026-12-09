// Johl Brown / DASHI: cross-chart recognition on one actual E8 root lattice.
// Classical Coxeter/tetracode/Elser-Sloane geometry retains source authorship.
// The original donor audit is reused; no new proxy E8 root set.
const fs=require('node:fs'),path=require('node:path');
const {build}=require('./check_t5_antipodal5_e8_chevalley.cjs');
const {audit:coxeterAudit}=require('./check_e8_coxeter_golden_phase_weld.cjs');
function crossAudit(tetracodeSource,coxeterSource,build,coxeterAudit,details=false){
 const {assert:ok,key,dot,mod,roots,labels,grades,index,labelIndex,S,sc,eisenstein,N,T,H,hc,epsilon,prod}=build(tetracodeSource);
 const c=coxeterAudit(coxeterSource,true);
 const perms=a=>a.length===0?[[]]:a.flatMap((v,i)=>perms(a.filter((_,j)=>i!==j)).map(p=>[v,...p]));
 const matches=perms([0,1,2,3,4,5,6,7]).filter(p=>p.every((i,a)=>p.every((j,b)=>dot(S[i],S[j])===4*c.G[a][b])));
 ok(matches.length===1,"unique labelled E8 Dynkin isometry");const p=matches[0];
 const embed=r=>Array.from({length:8},(_,j)=>r.reduce((s,v,i)=>s+v*S[p[i]][j],0));
 const croot=new Map(c.roots.map(r=>[key(embed(r)),r]));ok(croot.size===240&&roots.every(r=>croot.has(key(r))),"same E8 root set");
 const f=new Map(),b=new Map();for(const [k,r] of c.forward){const i=index.get(key(embed(r)));ok(i!==undefined,"root embedding");f.set(k,labels[i]);b.set(key(labels[i]),k.split(",").map(Number))}
 ok(f.size===240&&b.size===240,"chart isomorphism");
 let anti=0,roundtrip=0,coincidences=0;
 for(const [k,v] of f){const x=k.split(",").map(Number),n=x.map(v=>mod(-v));ok(key(b.get(key(v)))===k,"inverse");roundtrip++;
 ok(key(f.get(key(n)))===key(v.map(v=>mod(-v))),"sign intertwines");anti++;if(key(v)===k)coincidences++}
 const vec=(a,v)=>a.map(row=>dot(row,v)), maps={w:c.w,g:c.g};
 const actorReport={};let gramChecks=0;
 for(const [name,m] of Object.entries(maps)){
  const perm=roots.map(r=>index.get(key(embed(vec(m,croot.get(key(r)))))));
  ok(new Set(perm).size===240&&perm.every(i=>i!==undefined),"root actor");
  for(let i=0;i<240;i++)for(let j=i;j<240;j++){ok(dot(roots[i],roots[j])===dot(roots[perm[i]],roots[perm[j]]),"root metric");gramChecks++}
  const byGrade=new Map();let sameGrade=0;for(let i=0;i<240;i++){let s=key(grades[i]),t=key(grades[perm[i]]);if(s===t)sameGrade++;if(!byGrade.has(s))byGrade.set(s,new Set());byGrade.get(s).add(t)}
  actorReport[name]={sameGradeRoots:sameGrade,splitGradeFibres:[...byGrade.values()].filter(s=>s.size>1).length,gradeImageCounts:[...byGrade].sort((a,b)=>a[0].localeCompare(b[0])).map(([k,s])=>[k,s.size])};
 }
 // Shared root coordinates also weld the Fibonacci/golden shell partition
 // into the actual native tetracode labels, not a second E8 proxy.
 const shellByGrade={};for(let i=0;i<240;i++){const r=croot.get(key(roots[i])),m=dot(r,vec(c.G,vec(c.A,r)));ok(m===0||m===-2,"golden root shell");const k=key(grades[i]);if(!shellByGrade[k])shellByGrade[k]=[0,0];shellByGrade[k][m===-2?0:1]++}
 const total=Object.values(shellByGrade).reduce((a,b)=>a.map((x,i)=>x+b[i]),[0,0]);ok(key(total)==="120,120","shell partition");
 
 // Average the EXISTING lattice cocycle over the commuting odd-order C15
 // subgroup (standard coboundary method, already used by rotation_lift).
 // The antipode preserves every bicharacter automatically.
 const identity=roots.map((_,i)=>i),compose=(a,b)=>b.map(i=>a[i]);
 const wp=roots.map(r=>index.get(key(embed(vec(c.w,croot.get(key(r)))))));
 const gp=roots.map(r=>index.get(key(embed(vec(c.g,croot.get(key(r)))))));
 const np=roots.map(r=>index.get(key(r.map(x=>-x))));
 const power=(p,n)=>{let a=identity;while(n--)a=compose(p,a);return a};
 const group=[];for(let i=0;i<3;i++)for(let j=0;j<5;j++)group.push(compose(power(wp,i),power(gp,j)));
 ok(new Set(group.map(key)).size===15,"C15");
 ok(key(compose(wp,gp))===key(compose(gp,wp)),"C15 commute");
 const simpleIdx=S.map(r=>index.get(key(r)));
 const inv=S.map((_,i)=>S.map((_,j)=>group.reduce((e,p)=>e*epsilon(sc[p[simpleIdx[i]]],sc[p[simpleIdx[j]]]),1)));
 const diff=S.map((_,i)=>S.map((_,j)=>+(inv[i][j]!==epsilon(sc[simpleIdx[i]],sc[simpleIdx[j]]))));
 for(let i=0;i<8;i++){ok(diff[i][i]===0,"gauge diagonal");for(let j=0;j<8;j++)ok(diff[i][j]===diff[j][i],"gauge symmetry")}
 const eta=a=>{let n=0;for(let i=0;i<8;i++)for(let j=0;j<i;j++)n+=diff[i][j]*a[i]*a[j];return n%2===0?1:-1};
 const bichar=(a,b)=>{let e=1;for(let i=0;i<8;i++)for(let j=0;j<8;j++)if((a[i]*b[j])%2)e*=inv[i][j];return e};
 for(const p of [wp,gp,np])for(let i=0;i<8;i++)for(let j=0;j<8;j++)ok(bichar(sc[p[simpleIdx[i]]],sc[p[simpleIdx[j]]])===inv[i][j],"invariant cocycle");
 const norm=terms=>{const m=new Map();for(const [i,c] of terms)m.set(i,(m.get(i)||0)+c);return [...m].filter(([i,c])=>c).sort((a,b)=>a[0]-b[0])};
 const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 const act=(A,v)=>norm(v.flatMap(([i,c])=>A[i].map(([j,d])=>[j,c*d])));
 const br=(v,w)=>norm(v.flatMap(([i,c])=>w.flatMap(([j,d])=>T[i][j].map(([k,e])=>[k,c*d*e]))));
 // Store 3 times each linear action so all Cartan coefficients are integers.
 const actions=[wp,gp,np].map(p=>[
  ...roots.map((_,i)=>[[p[i],3*eta(sc[i])*eta(sc[p[i]])]]),
  ...H.map(h=>hc[p[index.get(key(h))]].flatMap((v,k)=>v?[[240+k,v]]:[]))
 ]);
 let bracketLiftChecks=0,groupLawChecks=0;
 for(const A of actions)for(let i=0;i<N;i++)for(let j=i;j<N;j++){
  ok(eq(act(A,T[i][j]).map(([k,v])=>[k,3*v]),br(A[i],A[j])),"scaled bracket lift");bracketLiftChecks++
 }
 for(let d=0;d<3;d++)for(let i=0;i<N;i++){
  let v=[[i,1]],n=[3,5,2][d];for(let k=0;k<n;k++)v=act(actions[d],v);
  ok(eq(v,[[i,3**n]]),"full lifted order");groupLawChecks++
 }
 for(let d=0;d<3;d++)for(let e=d+1;e<3;e++)for(let i=0;i<N;i++){
  ok(eq(act(actions[d],actions[e][i]),act(actions[e],actions[d][i])),"full lifted commute");groupLawChecks++
 }

 if(details)return {actions,perms:[wp,gp,np]};
 return {bracketLiftChecks,groupLawChecks,coherentCoxeterLiftOrder:30,dynkinPermutation:p,sharedRoots:240,chartRoundTrips:roundtrip,antipodalChecks:anti,coincidences,gramChecks,actorReport,goldenShellsByTetracodeGrade:shellByGrade};
}
module.exports={crossAudit};
if(require.main===module)console.log(JSON.stringify(crossAudit(fs.readFileSync(path.join(__dirname,'check_tetracode_e8_explicit_map.py'),'utf8'),fs.readFileSync(path.join(__dirname,'exceptional_e8_centralizer_transport.py'),'utf8'),build,coxeterAudit),null,2));
