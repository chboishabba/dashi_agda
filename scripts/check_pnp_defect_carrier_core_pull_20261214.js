'use strict';
// Johl Brown / DASHI, agent-assisted. Original row-labelled parity contradictions and backward demand.
const {defectGlue:glue}=require('./check_pnp_defect_carrier_glue_20261214.js');
function rowCores(n,C,bank,pay=()=>{},limit=7){
 const ids=[...new Set(bank)],post=Array.from({length:n},()=>[]),adj=Array.from({length:ids.length+1},()=>[]),m=ids.length;
 pay(n+2*m+1);for(let i=0;i<m;i++)for(let r of C[ids[i]]){pay();post[r].push(i)}
 const cores=[],removed=new Uint8Array(n);pay(n);
 for(let r=0;r<n;r++){pay();if(!post[r].length){cores.push([r]);removed[r]=1;if(cores.length>=limit)return cores}
 else if(post[r].length<=2){let [a,b=m]=post[r];adj[a].push([b,r]);adj[b].push([a,r]);pay(2)}}
 while(cores.length<limit){
   let val=new Int8Array(m+1).fill(-1),par=new Int32Array(m+1).fill(-1),edge=new Int32Array(m+1).fill(-1),core=null;pay(3*(m+1));
   for(let i=0;i<=m&&!core;i++){pay();if(val[i]>=0)continue;let q=[i];val[i]=0;
     for(let a=0;a<q.length&&!core;a++){let u=q[a];pay();for(let [v,r] of adj[u]){pay();if(removed[r])continue;
       if(val[v]<0){val[v]=val[u]^1;par[v]=u;edge[v]=r;q.push(v)}
       else if(val[v]===val[u]){let rs=new Set([r]);for(let x of [u,v])while(par[x]>=0){pay();rs.add(edge[x]);x=par[x]}core=[...rs].sort((a,b)=>a-b);break}
     }}
   }
   if(!core)break;
   for(let r of core){pay();removed[r]=1}cores.push(core);
 }
 return cores
}
function backwardPull(n,C,Zs,maxExtra=2,cap=10000000){
 if(!Number.isInteger(maxExtra)||maxExtra<0||maxExtra>2||!Number.isSafeInteger(cap)||cap<0)throw Error('supported exterior cap 0..2 and nonnegative safe work allowance required');
 let work=0,queries=0,branches=0,coreCount=0,maxCoreCount=0,corePrunes=0,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;work+=v},seen=new Set();
 try{
   const base=[...new Set(Zs.flat())],post=Array.from({length:n},()=>[]);pay(n+C.length);
   for(let j=0;j<C.length;j++)for(let r of C[j]){pay();post[r].push(j)}
   function go(D){
     pay(D.length+1);let key=D.slice().sort((a,b)=>a-b).join(",");if(seen.has(key))return null;seen.add(key);
     let z=glue(n,C,Zs,D,cap-work);pay(z.work);queries++;
     if(z.status==="UNKNOWN")throw stop;if(z.status==="WITNESS")return {chosen:z.chosen,extra:D.slice()};
     let left=maxExtra-D.length;if(!left)return null;
     const bank=new Set(base.concat(D)),cores=rowCores(n,C,[...bank],pay,3*left+1);coreCount+=cores.length;maxCoreCount=Math.max(maxCoreCount,cores.length);
     if(cores.length>3*left){corePrunes++;return null}
     let masks=new Map();for(let i=0;i<cores.length;i++)for(let r of cores[i])for(let j of post[r]){pay();if(!bank.has(j))masks.set(j,(masks.get(j)??0)|(1<<i))}
     let candidates=[];
     if(!cores.length){for(let j=0;j<C.length;j++){pay();if(!bank.has(j))candidates.push(j)}}
     else if(left===1){let all=(1<<cores.length)-1;for(let [j,m] of masks){pay();if(m===all)candidates.push(j)}}
     else {
       let hit=cores.map((_,i)=>{let c=0;for(let m of masks.values()){pay();if(m>>i&1)c++}return c}),i=hit.indexOf(Math.min(...hit));if(!hit[i]){corePrunes++;return null}
       for(let [j,m] of masks){pay();if(m>>i&1)candidates.push(j)}
     }
     candidates.sort((a,b)=>a-b);
     for(let j of candidates){pay();branches++;let q=go(D.concat(j));if(q)return q}
     return null
   }
   let q=go([]);return {status:q?"WITNESS":"REFUSED",work,queries,branches,coreCount,maxCoreCount,corePrunes,...q};
 }catch(e){if(e===stop)return {status:"UNKNOWN",work,queries,branches,coreCount,maxCoreCount,corePrunes};throw e}
}
function coreCampaign(){
 let seed=369109,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},out={fixtures:0,queries:0,subsets:0,coreChecks:0,capChecks:0,witnesses:0,refusals:0,branches:0,corePrunes:0};
 for(let t=0;t<400;t++){
   let n=3*(2+rnd(2)),k=n/3,C=[],Zs=[];
   for(let a=0;a<2;a++){let p=Array.from({length:n},(_,i)=>i);for(let i=n-1;i>0;i--){let j=rnd(i+1);[p[i],p[j]]=[p[j],p[i]]}let Z=[];for(let j=0;j<k;j++){Z.push(C.length);C.push(p.slice(3*j,3*j+3))}C[Z[0]][0]=C[Z[1]][0];Zs.push(Z)}
   for(let i=0;i<4;i++){let s=new Set();while(s.size<3)s.add(rnd(n));C.push([...s])}
   const bank=Zs.flat(),S=new Set(bank),cores=rowCores(n,C,bank),valid=[];
   for(let mask=0;mask<2**C.length;mask++){out.subsets++;let ids=C.flatMap((_,j)=>mask>>j&1?[j]:[]);let rows=new Int32Array(n);for(let j of ids)for(let r of C[j])rows[r]++;if(ids.length===k&&rows.every(v=>v===1))valid.push(ids.filter(j=>!S.has(j)).length)}
   for(let core of cores){for(let mask=0;mask<2**bank.length;mask++){let rows=new Int32Array(n);for(let i=0;i<bank.length;i++)if(mask>>i&1)for(let r of C[bank[i]])rows[r]++;if(core.every(r=>rows[r]===1))throw Error("unsound core")};out.coreChecks++}
   for(let K=0;K<=2;K++){let z=backwardPull(n,C,Zs,K,1e7),yes=valid.some(v=>v<=K);if(z.status==="UNKNOWN"||(z.status==="WITNESS")!==yes)throw Error("oracle mismatch");if(backwardPull(n,C,Zs,K,z.work-1).status!=="UNKNOWN")throw Error("cap mismatch");out.queries++;out.capChecks++;out.witnesses+=Number(yes);out.refusals+=Number(!yes);out.branches+=z.branches;out.corePrunes+=z.corePrunes}
   out.fixtures++
 }
 return out
}
module.exports={rowCores,backwardPull,coreCampaign};if(require.main===module)console.log(JSON.stringify(coreCampaign()));
