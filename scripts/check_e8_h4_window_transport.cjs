// Johl Brown / DASHI. Transport actual window receipts under original H4 lifts.
const fs=require('node:fs'),path=require('node:path');
const {audit:coxeter}=require('./check_e8_coxeter_golden_phase_weld.cjs');
const {receiver}=require('./e8_literal_window_receiver.cjs');
const audit=function audit(source,coxeter,data,receipt,receiver){
 const {G,F,roots}=coxeter(source,true),a=receiver(data),{q,mv,eq,verify,deserializePoint,deserialize}=a,I=Array.from({length:8},(_,i)=>i),eye=I.map(i=>I.map(j=>+(i===j))),mm=(a,b)=>a.map(row=>I.map(j=>row.reduce((s,x,k)=>s+x*b[k][j],0))),iv=(a,b)=>a.map(row=>row.reduce((s,x,k)=>s+x*b[k],0)),tr=a=>I.map(i=>I.map(j=>a[j][i])),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ok=(b,m)=>{if(!b)throw Error(m)},scale=(a,k)=>a.map(row=>row.map(x=>x*k));
 const S=data.sourceChart,K=data.originalInflationTwice.map((row,i)=>row.map((v,j)=>v-eye[i][j])),H=[[4,7,10,8,6,4,2,5],[7,14,20,16,12,8,4,10],[10,20,30,24,18,12,6,15],[8,16,24,20,15,10,5,12],[6,12,18,15,12,8,4,9],[4,8,12,10,8,6,3,6],[2,4,6,5,4,3,2,3],[5,10,15,12,9,6,3,8]],back4=mm(H,tr(S));ok(same(mm(back4,S),scale(eye,4)),"back");
 const refl=v=>eye.map((row,i)=>row.map((x,j)=>x-v[i]*iv(G,v)[j]));
 let rootChecks=0,certificateChecks=0;
 for(const r of data.h4SimpleRoots){
  const A=mm(refl(r),refl(iv(F,r))),T=mm(mm(S,A),back4);
  ok(same(mm(A,A),eye)&&same(mm(T,T),scale(eye,16))&&same(mm(tr(T),T),scale(eye,16))&&same(mm(T,K),mm(K,T))&&same(mm(T,S),scale(mm(S,A),4)),"actual H4 identities");
  ok(roots.every(v=>roots.some(w=>same(w,iv(A,v)))),"original root action");
  const m=T.map(row=>row.map(v=>q(v,0,4))),act=x=>mv(m,x);
  const perm=a.roots.map(r=>{let t=act(r),i=a.roots.findIndex(v=>v.every((x,j)=>eq(x,t[j])));ok(i>=0,"source root permutation");rootChecks++;return i});ok(new Set(perm).size===240,"bijection");
  for(const {label,y,...c} of receipt.receipts){let p=act(deserializePoint(y)),w=deserialize(c);if(w.lift)w.lift=act(w.lift);if(w.weights)w.weights=new Map([...w.weights].map(([i,t])=>[perm[i],t]));ok(verify(p,w),label);certificateChecks++}
 }
 return {generators:4,rootPermutationChecks:rootChecks,transportedCertificates:certificateChecks,scope:"exact original paired reflections; transport without re-solving; no kernel run"};
};
const read=p=>fs.readFileSync(path.join(__dirname,p),'utf8');
if(require.main===module)console.log(JSON.stringify(audit(read('exceptional_e8_centralizer_transport.py'),coxeter,JSON.parse(read('../outputs/e8_elser_sloane_window_exact_receipt.json')),JSON.parse(read('../Docs/receipts/E8LiteralWindowThreeWay20261207.json')),receiver),null,2));
module.exports={audit};
