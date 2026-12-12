// Section103: finite recursive finder with separate caller and inner clocks.
function clockedCampaign(){
 const ck=(x,m)=>{if(!x)throw Error(m||"bounded fixed point")},clauses=[[-1],[1],[-2],[2],[-1,-2],[-1,2],[1,-2],[1,2]];
 function valid(F,x){return F.every(c=>c.some(l=>Number((x>>(Math.abs(l)-1))&1)===Number(l>0)))}
 const key=F=>JSON.stringify(F),refine=(F,l)=>F.concat([[l]]);
 function fallback(F){let p=[null,null];for(let c of F)if(c.length===1){let i=Math.abs(c[0])-1,b=Number(c[0]>0);if(p[i]!==null&&p[i]!==b)return null;p[i]=b}
  if(p.every(x=>x!==null)){let x=p[0]+2*p[1];if(valid(F,x))return x}return valid(F,0)?0:null}
 // No semantic quotient: enumerate ordered clause strings up to length2;
 // append original unit syntax for the genuine gain check.
 let sources=[[]];for(let c of clauses){sources.push([c]);for(let d of clauses)sources.push([c,d])}
 const lits=[-1,1,-2,2];
 function context(limit){let frames=[{left:limit,tag:"outer"}],calls=0,maxDepth=0,time=0;
  function tick(){let b=frames.find(f=>f.left===0);if(b)throw b;for(let f of frames)f.left--;time++}
  function find(e){
   for(let F of sources){tick();if(run(e,F)!==null)continue;for(let l of lits){tick();let y=run(e,refine(F,l));if(y!==null)return {F,l,y}}}return null
  }
  function run(e,F){
   tick();calls++;let a=fallback(F);if(a!==null)return a;
   if(!e.cap)return null;
   let local={left:e.cap,tag:"inner"};frames.push(local);maxDepth=Math.max(maxDepth,frames.length-1);let z;
   try{z=find(e)}catch(error){if(error!==local)throw error;z=null}finally{frames.pop()}
   // The child is syntactically distinct from its parent. A self-patch
   // may use the unchanged fallback's child witness without calling
   // itself recursively; independent verification remains necessary.
   if(z&&key(z.F)===key(F)){let y=fallback(refine(z.F,z.l));if(y!==null&&valid(F,y))return y}
   return null
  }
  return {find,run,stats:()=>({calls,maxDepth,time})}
 }
 let rows=[],patchChecks=0;
 // Exhaustive finite receiver, independent of any fast-finder assumption.
 for(let F of sources)for(let l of lits){let y=fallback(refine(F,l));if(fallback(F)!==null||y===null)continue;let patch=G=>key(G)===key(F)&&valid(F,y)?y:fallback(G);ck(patch(F)!==null&&patch(refine(F,l))!==null);patchChecks++;
  // Two distinct original missed formulas remain outside every single patch.
  let bad=sources.filter(G=>key(G)!==key(F)&&fallback(G)===null&&[0,1,2,3].some(x=>valid(G,x)));ck(bad.length>1)
 }
 for(let cap of [0,4,8,16,32,64,128]){
  let e={cap,template:"bounded-self-gain-patch-v1"},B=context(2000000),z=B.find(e);ck(z&&valid(z.F,z.y)&&valid(refine(z.F,z.l),z.y),"actual gain");
  let Q=context(2000000);ck(Q.run(e,z.F)===null&&Q.run(e,refine(z.F,z.l))===z.y,"same candidate replay");
  let S=B.stats();ck(S.time>cap,"finder fast despite self-patch");rows.push({cap,findSteps:S.time,calls:S.calls,maxDepth:S.maxDepth,parent:z.F,literal:z.l,witness:z.y})
 }
 return {sources:sources.length,patchChecks,rows}
}
module.exports=clockedCampaign;
if(require.main===module)console.log(JSON.stringify(clockedCampaign(),null,2))
