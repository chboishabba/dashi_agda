'use strict';
// Johl Brown / DASHI — Portfolio73 matching-block bound on actual original column IDs.
function pull(S,L,R,join,cap=30000,externalPay=()=>{},maxExtra=2){
 const stop=Symbol();let work=0,queries=0,prunes=0,scans=0,complete=false,base=0,best=null;
 const pay=(v=1)=>{if(work+v>cap)throw stop;externalPay(v);work+=v};
 const finish=()=>({X:best,base,work,queries,prunes,scans,complete});
 try{
  let z=join(S,L,R,pay,true);base=z.X.length;best=z.X;
  let U=[...new Set([...L,...R])],index=new Map(U.map((id,j)=>[id,j])),group=Array(U.length).fill(-1),ng=0;
  pay(U.length+L.length+R.length);
  for(let i=0;i<z.phase.A.length;i++){pay();let j=z.phase.matched[i];if(j>=0){group[index.get(z.phase.A[i])]=ng;group[index.get(z.phase.B[j])]=ng++;}}
  for(let i=0;i<U.length;i++){pay();if(group[i]<0)group[i]=ng++;}
  if(ng!==base)throw Error("matching block partition");
  let sizes=Array(ng).fill(0);for(let g of group){pay();sizes[g]++}
  let postings=Array.from({length:S.n},()=>[]);pay(S.n);
  for(let i=0;i<U.length;i++)for(let row of S.C[U[i]]){pay();postings[row].push(i)}
  let cand=[];
  for(let id=0;id<S.C.length;id++){pay();if(index.has(id))continue;let del=new Set();for(let row of S.C[id])for(let j of postings[row]){pay();del.add(j)}let counts=new Map();for(let j of del){pay();let g=group[j];counts.set(g,(counts.get(g)||0)+1)}let loss=0;for(let [g,n] of counts){pay();if(n===sizes[g])loss++}cand.push({id,del,loss});}
  cand.sort((a,b)=>{pay();return a.loss-b.loss||a.del.size-b.del.size||a.id-b.id});
  function visit(Q,del){
   scans++;pay();let counts=new Map();for(let j of del){pay();let g=group[j];counts.set(g,(counts.get(g)||0)+1)}
   let loss=0;for(let [g,n] of counts){pay();if(n===sizes[g])loss++}
   if(base+Q.length-loss<=best.length){prunes++;return}
   let ids=new Set();for(let j of del){pay();ids.add(U[j])}
   pay(L.length+R.length);let h=join(S,L.filter(x=>!ids.has(x)),R.filter(x=>!ids.has(x)),pay).X.concat(Q);queries++;
   let rows=new Set();for(let i of h)for(let row of S.C[i]){pay();if(rows.has(row))throw Error("original replay");rows.add(row)}
   if(h.length>best.length)best=h;
  }
  for(let c of cand){visit([c.id],c.del);if(best.length===S.n/3){complete=true;return finish()}}
  if(maxExtra>=2)for(let i=0;i<cand.length;i++)for(let j=i+1;j<cand.length;j++){
   pay();let a=cand[i],b=cand[j];if(base+2-Math.max(a.loss,b.loss)<=best.length){prunes++;continue}pay(9);if(S.C[a.id].some(row=>S.C[b.id].includes(row)))continue;pay(a.del.size+b.del.size);visit([a.id,b.id],new Set([...a.del,...b.del]));if(best.length===S.n/3){complete=true;return finish()}
  }
  complete=true;return finish()
 }catch(e){if(e===stop)return finish();throw e}
}
module.exports={pull};
