// Johl Brown / DASHI: joint actor recognition on the selected E8 chart.
// Classical Weyl theory and Schreier stabilizer-chain algorithm retain prior art.
// Consume actual prior tested actions, not group orders inferred from cardinality.
const fs=require('node:fs'),path=require('node:path');
const {build}=require('./check_t5_antipodal5_e8_chevalley.cjs');
const {audit:coxeterAudit}=require('./check_e8_coxeter_golden_phase_weld.cjs');
const {liftAudit}=require('./check_t5_antipodal5_e8_rotation_lift.cjs');
const {crossAudit}=require('./check_t5_e8_tetracode_coxeter_crosschart.cjs');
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
function jointAudit(tSource,cSource,build,coxeterAudit,liftAudit,crossAudit,groupOrder){
 const t=build(tSource),r=liftAudit(tSource,build,true),c=crossAudit(tSource,cSource,build,coxeterAudit,true);
 const ok=t.assert,rootGens=[...r.perms,...c.perms.slice(0,2)],all=[...rootGens,c.perms[2]];
 // Odd-order Weyl actors have determinant +1; -I in rank eight too.
 for(let i=0;i<all.length;i++){let n=[3,3,3,3,3,5,2][i],p=all[i];ok(p.every((_,j)=>{let x=j;for(let k=0;k<n;k++)x=p[x];return x===j}),"actor order bound")}
 const root=groupOrder(rootGens),rootWithAntipode=groupOrder(all);
 ok(root.order==="348364800"&&rootWithAntipode.order===root.order,"even Weyl order");
 // A diagonal kernel element is determined by its eight simple-root phases:
 // all positive roots have a descending simple-root bracket witness, and
 // negatives are fixed by opposite-root brackets (Cartan action is identity).
 const simple=t.S.map(a=>t.index.get(t.key(a))),positive=t.sc.flatMap((a,i)=>a.every(v=>v>=0)?[i]:[]);
 ok(positive.length===120&&simple.every(i=>i!==undefined),"positive simple root system");
 let loweringWitnesses=0;
 for(const i of positive){const a=t.sc[i];if(a.reduce((x,y)=>x+y,0)===1){ok(simple.includes(i),"height-one simple");continue}
  let found=false;for(let j=0;j<8;j++){if(!a[j])continue;const lower=t.roots[i].map((v,k)=>v-t.S[j][k]),r=t.index.get(t.key(lower));if(r!==undefined&&t.sc[r].every(x=>x>=0)&&t.T[simple[j]][r].some(([k,v])=>k===i&&v!==0)){found=true;break}}
  ok(found,"positive-root lowering witness");loweringWitnesses++;
 }
 for(let i=0;i<240;i++){const j=t.index.get(t.key(t.roots[i].map(v=>-v)));ok(t.T[i][j].some(([k,v])=>k>=240&&v!==0),"opposite Cartan witness")}
 ok(loweringWitnesses===112,"all nonsimple positives");
 const actions=[...r.actions,...c.actions.slice(0,2),r.antipode],scales=[1,1,1,1,3,3,1];
 // Faithful action on signed root vectors: Cartan determined by opposite brackets.
 const signed=actions.map((A,d)=>Array.from({length:480},(_,i)=>{let root=i%240,s=Math.floor(i/240),[[j,a]]=A[root];ok(Math.abs(a)===scales[d],"root sign");return j+240*(s^(a<0?1:0))}));
 const signGroup=groupOrder(signed);
 // six phases ±omega^k represented as powers of a primitive sixth root;
 // -1 = exponent 3, omega = exponent 2.
 const phasePerms=actions.map((A,d)=>Array.from({length:1440},(_,i)=>{let root=i%240,s=Math.floor(i/240),[[j,a]]=A[root];return j+240*((s+(a<0?3:0))%6)}));
 for(const mode of [[1,0],[0,1]])phasePerms.push(Array.from({length:1440},(_,i)=>{let root=i%240,s=Math.floor(i/240);return root+240*((s+2*t.mod(t.dot(mode,t.grades[root])))%6)}));
 const full=groupOrder(phasePerms);
 const kernel=(a,b)=>(BigInt(a.order)/BigInt(b.order)).toString();
 return {loweringWitnesses,oppositeCartanWitnesses:240,root,rootWithAntipode,signGroup,full,signKernel:kernel(signGroup,root),combinedDiagonalKernel:kernel(full,root),threePhaseKernel:kernel(full,signGroup)};
}
module.exports={groupOrder,jointAudit};
if(require.main===module)console.log(JSON.stringify(jointAudit(fs.readFileSync(path.join(__dirname,'check_tetracode_e8_explicit_map.py'),'utf8'),fs.readFileSync(path.join(__dirname,'exceptional_e8_centralizer_transport.py'),'utf8'),build,coxeterAudit,liftAudit,crossAudit,groupOrder),null,2));
