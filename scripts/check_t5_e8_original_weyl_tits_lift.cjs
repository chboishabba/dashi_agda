// Johl Brown / DASHI: same-object native Tits lift of original Weyl generators.
// Prior art: Tits normalizer representatives, Chevalley and Frenkel--Kac;
// existing PR #1098 full Weyl and original exceptional_e8_centralizer_transport.py.
// No new claim to classical Weyl or Tits theory. Original JMD/Griess attribution retained.
const fs=require('node:fs'),path=require('node:path');
const {build}=require('./check_t5_antipodal5_e8_chevalley.cjs');
const {groupOrder}=require('./check_t5_e8_joint_weyl_lift.cjs');
const {audit:coxeterAudit}=require('./check_e8_coxeter_golden_phase_weld.cjs');
const {liftAudit}=require('./check_t5_antipodal5_e8_rotation_lift.cjs');
const {crossAudit}=require('./check_t5_e8_tetracode_coxeter_crosschart.cjs');
function weylAudit(tSource,owner,normalizer,build,groupOrder,coxeterAudit,liftAudit,crossAudit,details=false,centralizerSource=null){
 const t=build(tSource),{assert:ok,key,dot,roots,S,H,hc,T,N,index,sc}=t;
 const edges=[...owner.match(/edges = \((.*)\)/)[1].matchAll(/\((\d+),(\d+)\)/g)].map(m=>[+m[1],+m[2]]);
 const degrees=owner.match(/E8_DEGREES = \(([^)]+)\)/)[1].split(",").map(Number);
 const G=Array.from({length:8},(_,i)=>Array.from({length:8},(_,j)=>i===j?2:edges.some(([a,b])=>a===i&&b===j||a===j&&b===i)?-1:0));
 const perm=a=>a.length===0?[[]]:a.flatMap((v,i)=>perm(a.filter((_,j)=>j!==i)).map(p=>[v,...p]));
 const matches=perm([0,1,2,3,4,5,6,7]).filter(p=>p.every((i,a)=>p.every((j,b)=>dot(S[i],S[j])===4*G[a][b])));
 ok(matches.length===1,"same Dynkin owner");const p=matches[0],simple=p.map(i=>S[i]),si=simple.map(r=>index.get(key(r)));
 const norm=xs=>{const m=new Map();for(const [i,c] of xs)m.set(i,(m.get(i)||0)+c);return [...m].filter(([,c])=>c).sort((a,b)=>a[0]-b[0])};
 const equal=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b)),scale=(v,s)=>v.map(([i,c])=>[i,c*s]),divide=(v,s)=>v.map(([i,c])=>{ok(c%s===0,"exact division");return [i,c/s]});
 const br=(v,w)=>norm(v.flatMap(([i,c])=>w.flatMap(([j,d])=>T[i][j].map(([k,e])=>[k,c*d*e]))));
 const act=(A,v)=>norm(v.flatMap(([i,c])=>scale(A[i],c)));
 const ad=(i,v)=>br([[i,1]],v);
 const exp18=(i,v)=>{const a=ad(i,v),b=ad(i,a);ok(ad(i,b).length===0,"ad cube zero");return norm([...scale(v,18),...scale(a,6),...b])};
 // Original bracket is 3[ , ]; exp(ad e) = I + ad_T e/3 + ad_T^2 e/18.
 // For this cocycle epsilon(a,-a)=-1, so f=-e_-a and exp(-ad f)=exp(ad e_-a).
 const actions=si.map((i,d)=>{const n=index.get(key(roots[i].map(x=>-x)));ok(t.epsilon(sc[i],sc[n])===-1,"sl2 sign");
 return Array.from({length:N},(_,j)=>divide(exp18(i,exp18(n,exp18(i,[[j,1]]))),18**3/3));});
 const reflect=(a,r)=>r.map((x,j)=>x-dot(a,r)/4*a[j]);
 const perms=simple.map(a=>roots.map(r=>index.get(key(reflect(a,r)))));
 let bracketChecks=0,squareChecks=0,braidChecks=0,rootChecks=0;
 for(let d=0;d<8;d++){const A=actions[d];for(let i=0;i<240;i++){ok(A[i].length===1&&A[i][0][0]===perms[d][i]&&Math.abs(A[i][0][1])===3,"reflection lift");rootChecks++}
 for(let i=0;i<N;i++){for(let j=i;j<N;j++){ok(equal(scale(act(A,T[i][j]),3),br(A[i],A[j])),"Tits bracket");bracketChecks++}
 const expected=i<240&&Math.abs(dot(simple[d],roots[i])/4)%2===1?-9:9;
 ok(equal(act(A,A[i]),[[i,expected]]),"Tits square");squareChecks++}}
 for(let d=0;d<8;d++)for(let e=d+1;e<8;e++)for(let i=0;i<N;i++){
 const A=actions[d],B=actions[e];const adjacent=G[d][e]===-1;
 ok(equal(adjacent?act(A,act(B,A[i])):act(A,B[i]),adjacent?act(B,act(A,B[i])):act(B,A[i])),"Tits braid");braidChecks++;
 }
 const rootGroup=groupOrder(perms);ok(BigInt(rootGroup.order)===degrees.reduce((s,v)=>s*BigInt(v),1n),"original Weyl order");
 const signed=actions.map(A=>Array.from({length:480},(_,i)=>{const [[j,v]]=A[i%240];return j+240*((Math.floor(i/240)+(v<0?1:0))%2)}));
 const signedGroup=groupOrder(signed);ok(BigInt(signedGroup.order)===BigInt(rootGroup.order)*256n,"Tits group");
 const phases=actions.map(A=>Array.from({length:1440},(_,i)=>{const [[j,v]]=A[i%240];return j+240*((Math.floor(i/240)+(v<0?3:0))%6)}));
 for(const mode of [[1,0],[0,1]])phases.push(Array.from({length:1440},(_,i)=>i%240+240*((Math.floor(i/240)+2*t.mod(dot(mode,t.grades[i%240])))%6)));
 const phaseGroup=groupOrder(phases);ok(BigInt(phaseGroup.order)===BigInt(rootGroup.order)*6n**8n,"full finite torus lift");
 const I=roots.map((_,i)=>i),compose=(a,b)=>b.map(x=>a[x]),inv=a=>{let b=[];a.forEach((x,i)=>b[x]=i);return b},word=xs=>xs.reduce((v,i)=>compose(perms[i],v),I);
 const w=word(Array.from({length:10},()=>[0,1,2,3,4,5,6,7]).flat());
 const g=word(Array.from({length:6},()=>[0,1,2,3,4,5,6,7]).flat());
 const A=word(owner.match(/WORD_A = \(([^)]+)\)/)[1].split(",").map(Number)),B=word(owner.match(/WORD_B = \(([^)]+)\)/)[1].split(",").map(Number));
 const n=word(normalizer.match(/normalizerWord = "([^"]+)"/)[1].split(" ").map(s=>+s.slice(1)));
 ok(key(compose(A,w))===key(compose(w,A))&&key(compose(B,w))===key(compose(w,B)),"original centralizer words");
 ok(key(compose(n,compose(w,inv(n))))===key(compose(w,w)),"original normalizer word");
 const centralizer=groupOrder([A,B,w]),normalizerGroup=groupOrder([A,B,w,n]);ok(centralizer.order==="155520"&&normalizerGroup.order==="311040","original normalizer/centralizer orders");
 const c=crossAudit(tSource,owner,build,coxeterAudit,true),r=liftAudit(tSource,build,true);
 ok(key(w)===key(c.perms[0])&&key(g)===key(c.perms[1]),"same original Coxeter words");
 // Replay literal U quotient on these SAME root permutations, including refusal of full Weyl descent.
 const U=JSON.parse(owner.match(/U = np.array\((\[[\s\S]*?\])\s*,\s*dtype=int\)/)[1].replace(/,\s*\]/g,"]"));
 const u=roots.map((_,i)=>U.map(row=>t.mod(row.reduce((s,v,j)=>s+v*sc[i][p[j]],0))));
 const descent=a=>{const m=new Map();for(let i=0;i<240;i++){const x=key(u[i]),y=key(u[a[i]]);if(m.has(x)&&m.get(x)!==y)return false;m.set(x,y)}return m.size===80};
 ok([A,B,w,n].every(descent),"original subgroup descends");const simpleDescent=perms.map(descent);
 const mod3=t.mod;
 const transport=(P,Q)=>{let count=0;for(let i=0;i<240;i++){ok(key(u[P[i]])===key(Q.map(row=>mod3(dot(row,u[i])))),"literal original quotient actor");count++}return count};
 // Parse the literal Agda matrices; reject missing or changed donors.
 const parseQ=(source,name)=>{const start=source.indexOf(name+" = ");ok(start>=0,"original matrix name");const fragment=source.slice(start).split("\n\n")[0];
 const entries=[...fragment.matchAll(/\b(?:P|Plucker)\.(pos|neg|zer)\b/g)].map(m=>({pos:1,neg:2,zer:0})[m[1]]);
 ok(entries.length===16,"original matrix entries");
 return Array.from({length:4},(_,i)=>entries.slice(4*i,4*i+4))};
 ok(centralizerSource!==null,"original centralizer source required");
 const qA=parseQ(centralizerSource,"centralizerTransportA"),qB=parseQ(centralizerSource,"centralizerTransportB"),qN=parseQ(normalizer,"normalizerTransport");
 const qI=Array.from({length:4},(_,i)=>Array.from({length:4},(_,j)=>+(i===j)));
 const quotientIntertwiningChecks=transport(A,qA)+transport(B,qB)+transport(n,qN)+transport(w,qI);
 const simpleRefusals=perms.map((P,d)=>{const map=new Map();for(let i=0;i<240;i++){
  const x=key(u[i]),y=key(u[P[i]]);
  if(map.has(x)&&key(u[P[map.get(x)]])!==y){const j=map.get(x);return {generator:d,sourceRoots:[roots[j],roots[i]],sharedQuotient:u[i],imageQuotients:[u[P[j]],u[P[i]]]}}
  map.set(x,i)
 }throw Error("simple reflection descended unexpectedly")});

 const joint=[...r.perms,...c.perms.slice(0,2)];
 const plus=groupOrder([...joint,perms[0]]);ok(plus.order===rootGroup.order,"one odd reflection completes group");
 const receipt={dynkinPermutation:p,rootGroup,signedGroup,phaseGroup,centralizer,normalizer:normalizerGroup,rootChecks,bracketChecks,squareChecks,braidChecks,simpleDescent,quotientIntertwiningChecks,simpleRefusals,oneReflectionCompletion:plus.order};
 return details?{receipt,actions,perms,si,p}:receipt;
}
module.exports={weylAudit};
if(require.main===module)console.log(JSON.stringify(weylAudit(fs.readFileSync(path.join(__dirname,'check_tetracode_e8_explicit_map.py'),'utf8'),fs.readFileSync(path.join(__dirname,'exceptional_e8_centralizer_transport.py'),'utf8'),fs.readFileSync(path.join(__dirname,'../DASHI/Cognition/Teleodynamics/ExceptionalE8NormalizerE6ProjectiveActionExact.agda'),'utf8'),build,groupOrder,coxeterAudit,liftAudit,crossAudit,false,fs.readFileSync(path.join(__dirname,'../DASHI/Cognition/Teleodynamics/ExceptionalE8Order3CentralizerTransportExact.agda'),'utf8')),null,2));
