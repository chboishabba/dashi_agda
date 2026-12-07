// Johl Brown / DASHI: native chart-specific C3^4 and phase-action lift.
// Classical lattice cocycle: Frenkel--Kac; E8 tetracode: Conway--Sloane;
// C3² graded E8 model: Laurent Manivel (2006), DOI 10.1016/j.jalgebra.2006.04.029.
// Odd-order multiplicative cocycle averaging and coboundary gauge are
// standard group-cohomological constructions, not claimed as new.
// This tests the actual selected DASHI chart, not a native M81 product.
const fs=require('node:fs'),path=require('node:path');
const {build}=require('./check_t5_antipodal5_e8_chevalley.cjs');
function liftAudit(source,build,details=false){
 const {assert:ok,mod,key,dot,prod,G1,G2,roots,labels,grades,eisenstein,index,labelIndex,S,sc,H,hc,epsilon,N,T}=build(source);
 const zidx=new Map(eisenstein.map((z,i)=>[key(z.flat()),i]));
 const rotate=(z,d)=>z.map(([a,b],i)=>i===d?[-b,a-b]:[a,b]);
 const perms=[0,1,2,3].map(d=>eisenstein.map(z=>zidx.get(key(rotate(z,d).flat()))));
 const compose=(p,q)=>q.map(i=>p[i]),identity=roots.map((_,i)=>i);
 for(const p of perms)ok(new Set(p).size===240&&p.every(i=>i!==undefined),"root permutation");
 const group=prod(4).map(e=>e.reduce((p,n,d)=>{for(let i=0;i<n;i++)p=compose(perms[d],p);return p},identity));
 ok(new Set(group.map(key)).size===81,"C3^4 root group");
 for(const p of perms)for(const q of perms)ok(key(compose(p,q))===key(compose(q,p)),"commuting permutations");
 const simpleIdx=S.map(r=>index.get(key(r)));ok(simpleIdx.every(i=>i!==undefined),"simple roots");
 // Multiplicatively average over the odd-order group. The commutator
 // survives 81 factors. The ratio is a symmetric alternating F2 form.
 const invariant=Array.from({length:8},(_,i)=>Array.from({length:8},(_,j)=>
   group.reduce((s,p)=>s*epsilon(sc[p[simpleIdx[i]]],sc[p[simpleIdx[j]]]),1)));
 const E=S.map((_,i)=>S.map((_,j)=>epsilon(sc[simpleIdx[i]],sc[simpleIdx[j]])));
 const D=E.map((row,i)=>row.map((v,j)=>v===invariant[i][j]?0:1));
 for(let i=0;i<8;i++){ok(D[i][i]===0,"zero diagonal");for(let j=0;j<8;j++)ok(D[i][j]===D[j][i],"symmetric ratio")}
 const bichar=(a,b)=>{let e=1;for(let i=0;i<8;i++)for(let j=0;j<8;j++)if((a[i]*b[j])%2!==0)e*=invariant[i][j];return e};
 for(const p of perms)for(let i=0;i<8;i++)for(let j=0;j<8;j++)ok(bichar(sc[p[simpleIdx[i]]],sc[p[simpleIdx[j]]])===invariant[i][j],"invariance on lattice basis");
 const eta=a=>{let n=0;for(let i=0;i<8;i++)for(let j=i+1;j<8;j++)n+=D[i][j]*a[i]*a[j];return n%2===0?1:-1};
 for(let i=0;i<240;i++)for(let j=0;j<240;j++)ok(eta(sc[i])*eta(sc[j])*eta(sc[i].map((a,k)=>a+sc[j][k]))*epsilon(sc[i],sc[j])===bichar(sc[i],sc[j]),"gauge identity");
 const normalize=terms=>{const m=new Map();for(const [i,c] of terms)m.set(i,(m.get(i)||0)+c);return [...m].filter(([i,c])=>c!==0).sort((a,b)=>a[0]-b[0])};
 const eq=(a,b)=>JSON.stringify(normalize(a))===JSON.stringify(normalize(b));
 const act=(A,v)=>normalize(v.flatMap(([i,c])=>A[i].map(([j,d])=>[j,c*d])));
 const bracket=(v,w)=>normalize(v.flatMap(([i,c])=>w.flatMap(([j,d])=>T[i][j].map(([k,e])=>[k,c*d*e]))));
 const actions=perms.map(p=>[
  ...roots.map((_,i)=>[[p[i],eta(sc[i])*eta(sc[p[i]])]]),
  ...H.map(h=>{let r=p[index.get(key(h))];return hc[r].flatMap((v,k)=>{ok(v%3===0,"integer block Cartan lift");return v?[[240+k,v/3]]:[]})})
 ]);
 const antipode=[...roots.map(r=>[[index.get(key(r.map(v=>-v))),1]]),...H.map((_,i)=>[[240+i,-1]])];
 let bracketChecks=0,orderChecks=0,commutingChecks=0;
 for(const A of [...actions,antipode])for(let i=0;i<N;i++)for(let j=i;j<N;j++){ok(eq(act(A,T[i][j]),bracket(A[i],A[j])),"full bracket intertwiner");bracketChecks++}
 for(const A of actions)for(let i=0;i<N;i++){ok(eq(act(A,act(A,A[i])),[[i,1]]),"order three on full algebra");orderChecks++}
 for(let i=0;i<N;i++)ok(eq(act(antipode,antipode[i]),[[i,1]]),"antipode involution");
 for(let d=0;d<4;d++)for(let e=d+1;e<5;e++)for(let i=0;i<N;i++){const A=actions[d],B=e===4?antipode:actions[e];ok(eq(act(A,B[i]),act(B,A[i])),"full lifted actions commute");commutingChecks++}
 const gs=[...grades,...Array.from({length:8},()=>[0,0])];let phaseChecks=0,antipodalPhaseChecks=0;
 for(const mode of prod(2))for(let i=0;i<N;i++)for(let j=i;j<N;j++)for(const [k,c] of T[i][j]){ok(mod(dot(mode,gs[k]))===mod(dot(mode,gs[i])+dot(mode,gs[j])),"character bracket");phaseChecks++}
 for(const A of actions)for(let i=0;i<N;i++)for(const [k,c] of A[i])ok(key(gs[k])===key(gs[i]),"grade-preserving lift");
 for(const m of prod(2))for(let i=0;i<N;i++)for(const [k,c] of antipode[i]){ok(mod(dot(m,gs[k]))===mod(-dot(m,gs[i])),"antipode inverts grading characters");antipodalPhaseChecks++}
 ok(new Set(prod(2).map(m=>key(gs.map(g=>mod(dot(m,g)))))).size===9,"faithful character group");
 ok(!group.some(p=>key(p)===key(antipode.slice(0,240).map(row=>row[0][0]))),"antipode outside rotations");
 let selectorChecks=0,regularFibres=0;
 for(let i=0;i<240;i++){const [u,v]=grades[i];if(!u&&!v)continue;const x=labels[i],t=x[4],a=mod(x[2]-t),b=mod(x[3]-t),c=G1.map((g,d)=>mod(u*g+v*G2[d]));let slot=0;
 for(let d=0;d<4;d++){let f=[a,b,t];if(c[d]){f[slot]=mod(f[slot]-(c[d]===1?1:-1));slot++}
 const y=[mod(u+f[2]),mod(v+f[2]),mod(f[0]+f[2]),mod(f[1]+f[2]),f[2]];
 ok(labelIndex.get(key(y))===perms[d][i],"signed selector lift");selectorChecks++}
 }
 for(const g of prod(2).slice(1)){let ids=grades.flatMap((v,i)=>key(v)===key(g)?[i]:[]),c=G1.map((v,d)=>mod(g[0]*v+g[1]*G2[d])),active=c.flatMap((v,d)=>v?[d]:[]);ok(ids.length===27&&active.length===3,"mixed fibre");
 const orbit=prod(3).map(e=>e.reduce((i,n,k)=>{for(let t=0;t<n;t++)i=perms[active[k]][i];return i},ids[0]));ok(new Set(orbit).size===27&&orbit.every(i=>ids.includes(i)),"regular selector fibre");regularFibres++}
 if(details)return {actions,antipode,perms};
 return {rootRotationGroup:81,cocycleBasisInvariance:4*64,gaugePairChecks:240*240,fullBracketChecks:bracketChecks,orderChecks,commutingChecks,phaseChecks,antipodalPhaseChecks,selectorChecks,regularMixedFibres:regularFibres,combinedC3Group:729,withAntipodeSemidirect:1458};
}
if(require.main===module)console.log(JSON.stringify(liftAudit(fs.readFileSync(path.join(__dirname,'check_tetracode_e8_explicit_map.py'),'utf8'),build),null,2));
module.exports={liftAudit};
