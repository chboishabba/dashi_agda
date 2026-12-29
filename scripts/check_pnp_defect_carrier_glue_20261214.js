'use strict';
// Johl Brown / DASHI, agent-assisted. Original-address parity gluing; elementary parity DSU and exact-one constraints.
// No universal acquisition bound. Logical work is not a bit clock.
function defectGlue(n,C,carriers,extra=[],cap=10000000){
  let work=0,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;work+=v},ck=(x,m)=>{if(!x)throw Error(m)};
  let branches=0,high=0,components=0,bankSize=0,defects=[],choicesBound=1;
  try{
    ck(Number.isSafeInteger(cap)&&cap>=0&&n%3===0&&carriers.length===2,"parameters");
    const bank=new Set(),cnts=[];
    for(const Z of carriers){
      ck(Z.length===n/3,"target cardinality");const seen=new Set(),cnt=new Int32Array(n);pay(n);
      for(const j of Z){pay();ck(Number.isInteger(j)&&j>=0&&j<C.length&&!seen.has(j),"original ID");seen.add(j);bank.add(j);const a=C[j];ck(a.length===3&&new Set(a).size===3,"triple");for(const r of a){pay();ck(Number.isInteger(r)&&r>=0&&r<n,"row");cnt[r]++}}
      let E=0;for(const v of cnt){pay();E+=Math.max(0,v-1)}defects.push(E);cnts.push(cnt);
    }
    for(const j of extra){pay();ck(Number.isInteger(j)&&j>=0&&j<C.length,"extra ID");bank.add(j)}
    const ids=[...bank].sort((a,b)=>a-b),m=ids.length,post=Array.from({length:n},()=>[]);bankSize=m;pay(n+m);
    for(let i=0;i<m;i++){const a=C[ids[i]];ck(a.length===3&&new Set(a).size===3,"triple");for(const r of a){pay();ck(Number.isInteger(r)&&r>=0&&r<n,"row");post[r].push(i)}}
    const p=Int32Array.from({length:m+1},(_,i)=>i),sz=new Int32Array(m+1).fill(1),par=new Uint8Array(m+1);pay(m+1);
    function find(i){let v=0;while(p[i]!==i){pay();v^=par[i];i=p[i]}pay();return [i,v]}
    function link(a,b,v){let [ra,pa]=find(a),[rb,pb]=find(b);pay();if(ra===rb)return (pa^pb)===v;if(sz[ra]<sz[rb])[ra,rb]=[rb,ra];p[rb]=ra;par[rb]=pa^pb^v;sz[ra]+=sz[rb];return true}
    function result(status,more={}){return {status,work,branches,high,components,bankSize,defects,choicesBound,...more}}
    const hs=[];for(let r=0;r<n;r++){pay();let a=post[r];if(a.length===0)return result("REFUSED",{reason:"uncovered original row"});if(a.length>=3){hs.push(a);choicesBound*=a.length}}
    high=hs.length;
    for(const a of post){pay();if(a.length===1&&!link(a[0],m,1))return result("REFUSED",{reason:"unary parity"});if(a.length===2&&!link(a[0],a[1],1))return result("REFUSED",{reason:"binary parity"})}
    const root=[],offset=[],rs=new Set();for(let i=0;i<=m;i++){let [r,v]=find(i);root.push(r);offset.push(v);rs.add(r)}components=rs.size-1;
    const pins=new Int8Array(m+1).fill(-1);pay(m+1);pins[root[m]]=offset[m];
    function go(t){
      pay();if(t===hs.length)return true;
      const a=hs[t];for(const keep of a){pay();branches++;let trail=[],ok=true;
        for(const j of a){pay();let r=root[j],v=Number(j===keep)^offset[j];if(pins[r]===-1){pins[r]=v;trail.push(r)}else if(pins[r]!==v){ok=false;break}}
        if(ok&&go(t+1))return true;for(const r of trail){pay();pins[r]=-1}
      }return false
    }
    if(!go(0))return result("REFUSED",{reason:"exceptional parity"});
    const chosen=[],rows=new Int32Array(n);pay(n);
    for(let i=0;i<m;i++){pay();let v=pins[root[i]];if((Math.max(0,v)^offset[i])===1){chosen.push(ids[i]);for(const r of C[ids[i]]){pay();rows[r]++}}}
    ck(chosen.length===n/3&&rows.every(v=>v===1),"original replay");pay(n);
    return result("WITNESS",{chosen})
  }catch(e){if(e===stop)return {status:"UNKNOWN",work,branches,high,components,bankSize,defects,choicesBound};throw e}
}
function campaign(){
 let s=369993,rnd=n=>{s=(Math.imul(s,1664525)+1013904223)>>>0;return(s>>>8)%n};
 let out={fixtures:0,queries:0,subsets:0,witnesses:0,refusals:0,capChecks:0,unitPairs:0,unitWitnesses:0,exceptionalBranches:0,maxUnitProduct:0};
 for(let t=0;t<600;t++){
   let n=3*(2+rnd(3)),k=n/3,C=[],Zs=[];
   for(let a=0;a<2;a++){
     let perm=Array.from({length:n},(_,i)=>i);for(let i=n-1;i>0;i--){let j=rnd(i+1);[perm[i],perm[j]]=[perm[j],perm[i]]}
     let Z=[];for(let j=0;j<k;j++){Z.push(C.length);C.push(perm.slice(3*j,3*j+3))}
     if(t%4!==0){let row=C[Z[0]][0];C[Z[0]][0]=C[Z[1]][0];if(row===C[Z[0]][0])throw Error("fixture")}
     Zs.push(Z)
   }
   for(let a=0;a<3;a++){let q=new Set();while(q.size<3)q.add(rnd(n));C.push([...q])}
   for(let e=0;e<=2;e++){
     let extra=Array.from({length:e},(_,i)=>2*k+i),bank=[...new Set(Zs.flat().concat(extra))],yes=false;
     for(let mask=0;mask<2**bank.length;mask++){out.subsets++;let sel=bank.filter((_,i)=>mask>>i&1);if(sel.length===k&&new Set(sel.flatMap(j=>C[j])).size===n){yes=true;break}}
     let z=defectGlue(n,C,Zs,extra,1e7);
     if(z.status==="UNKNOWN"||((z.status==="WITNESS")!==yes))throw Error("oracle discrepancy "+JSON.stringify({n,C,Zs,extra,z,yes}));
     if(defectGlue(n,C,Zs,extra,z.work-1).status!=="UNKNOWN")throw Error("cap discrepancy");
     out.queries++;out.capChecks++;out.witnesses+=Number(yes);out.refusals+=Number(!yes);out.exceptionalBranches+=z.branches;
     if(e===0&&t%4!==0){out.unitPairs++;out.unitWitnesses+=Number(yes);out.maxUnitProduct=Math.max(out.maxUnitProduct,z.choicesBound);if(z.high>2||z.choicesBound>9)throw Error("unit theorem")}
   }out.fixtures++;
 }
 // Explicit productive gluing: two defective carriers, neither a full cover.
 const C=[[0,1,3],[3,4,5],[0,1,2],[2,4,5]], z=defectGlue(6,C,[[0,1],[2,3]],[],10000);
 if(z.status!=="WITNESS"||z.chosen.join(",")!=="1,2")throw Error("explicit productive glue");
 out.explicitWitness=z.chosen;return out
}
module.exports={defectGlue,campaign};
if(require.main===module)console.log(JSON.stringify(campaign()));
