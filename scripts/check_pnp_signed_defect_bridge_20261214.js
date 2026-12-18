'use strict';
// Johl Brown / DASHI, agent-assisted. Reuses original rooted BIDI and source postings.
// Scoped exact one-defect bridge; logical work is not a native bit clock.
function signedDefectBridge(n,C,Z,maxRemoved,cap){
 let work=0,nodes=0,branches=0,memoHits=0,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;work+=v};
 const ck=(x,m)=>{if(!x)throw Error(m)},bit=r=>1n<<BigInt(r);
 try{
  ck(n%3===0&&Z.length===n/3&&new Set(Z).size===Z.length,"target Boolean cardinality");
  ck(Number.isSafeInteger(cap)&&cap>=0&&Number.isSafeInteger(maxRemoved)&&maxRemoved>=1&&maxRemoved<=Z.length,"budget");
  let masks=[],post=Array.from({length:n},()=>[]),owners=Array.from({length:n},()=>[]),inZ=new Set(Z),all=(1n<<BigInt(n))-1n;
  pay(n+C.length+Z.length);
  for(let j=0;j<C.length;j++){let c=C[j];ck(c.length===3&&new Set(c).size===3,"original triple");let mask=0n;for(let r of c){pay();ck(Number.isInteger(r)&&r>=0&&r<n,"original row");mask|=bit(r);if(!inZ.has(j))post[r].push(j)}masks.push(mask)}
  for(let p=0;p<Z.length;p++){let j=Z[p];ck(Number.isInteger(j)&&j>=0&&j<C.length,"original selected ID");for(let r of C[j]){pay();owners[r].push(p)}}
  let hole=-1,doubled=-1;
  for(let r=0;r<n;r++){pay();let q=owners[r].length;if(q===0){ck(hole<0,"one hole");hole=r}else if(q===2){ck(doubled<0,"one double");doubled=r}else ck(q===1,"unit defect")}
  ck(hole>=0&&doubled>=0,"unit defect");
  let blockers=C.map(c=>{let z=0n;for(let r of c)for(let p of owners[r]){pay();z|=bit(p)}return z});
  let index=new Map(Z.map((_,p)=>[bit(p),p])),rowIndex=new Map(Array.from({length:n},(_,r)=>[bit(r),r]));pay(Z.length+n);
  let bestDepth=0;
  function pop(x){let c=0;while(x){pay();x&=x-1n;c++}return c}
  for(let root of owners[doubled]){
   let R=bit(root),live=0n;for(let p=0;p<Z.length;p++){pay();if(p!==root)live|=masks[Z[p]]}
   let failed=new Set(),path=[];
   function dfs(R,live,I,rc){
    pay();nodes++;bestDepth=Math.max(bestDepth,path.length);
    let missing=all^(live|I);
    if(!missing){
     let chosen=Z.filter((_,p)=>(R&bit(p))===0n).concat(path);
     pay(n+chosen.length);ck(chosen.length===Z.length&&new Set(chosen).size===chosen.length,"replay cardinality");
     let rows=0n;for(let j of chosen){pay();ck(!(rows&masks[j]),"replay original disjoint");rows|=masks[j]}ck(rows===all,"replay all rows");
     return {chosen,removed:Z.filter((_,p)=>R&bit(p)),introduced:path.slice()};
    }
    if(path.length>=maxRemoved)return null;
    if(failed.has(I)){memoHits++;return null}
    let candidates=null;
    for(let bits=missing;bits;bits&=bits-1n){pay();let r=rowIndex.get(bits&-bits),a=[];
     for(let j of post[r]){pay();if(I&masks[j])continue;let extra=blockers[j]&~R,c=pop(extra);if(rc+c<=maxRemoved)a.push([j,extra,c])}
     if(candidates===null||a.length<candidates.length)candidates=a;
     if(a.length<=1)break;
    }
    for(let [j,extra,c] of candidates){pay();branches++;let next=live;for(let b=extra;b;b&=b-1n){pay();next^=masks[Z[index.get(b&-b)]]}
     path.push(j);let q=dfs(R|extra,next,I|masks[j],rc+c);path.pop();if(q)return q}
    failed.add(I);return null;
   }
   let q=dfs(R,live,0n,1);if(q)return {status:"WITNESS",work,nodes,branches,memoHits,hole,doubled,bestDepth,...q};
  }
  return {status:"REFUSED",work,nodes,branches,memoHits,hole,doubled,bestDepth};
 }catch(e){if(e===stop)return {status:"UNKNOWN",work,nodes,branches,memoHits};throw e}
}
function campaign(){
 let s=36917,rnd=n=>{s=(Math.imul(s,1664525)+1013904223)>>>0;return(s>>>8)%n},out={sources:0,queries:0,subsets:0,witnesses:0,refusals:0,capChecks:0};
 for(let trial=0;trial<400;trial++){let n=3*(2+rnd(3)),k=n/3,C=Array.from({length:k},(_,i)=>[3*i,3*i+1,3*i+2]);C[0]=[0,1,3];for(let j=0;j<2+rnd(8);j++){let a=new Set;while(a.size<3)a.add(rnd(n));C.push([...a])}if(trial%3===0)C.push([0,1,2]);let Z=Array.from({length:k},(_,i)=>i),S=new Set(Z),valid=[];
  for(let mask=0;mask<2**C.length;mask++){out.subsets++;let ids=[];for(let j=0;j<C.length;j++)if(mask>>j&1)ids.push(j);if(ids.length===k&&new Set(ids.flatMap(j=>C[j])).size===n)valid.push(ids.filter(j=>!S.has(j)).length)}
  for(let t=1;t<=k;t++){let z=signedDefectBridge(n,C,Z,t,1e7),yes=valid.some(x=>x<=t);if((z.status==="WITNESS")!==yes||z.status==="UNKNOWN")throw Error("oracle discrepancy");if(signedDefectBridge(n,C,Z,t,z.work-1).status!=="UNKNOWN")throw Error("cap discrepancy");out.queries++;out.capChecks++;out.witnesses+=Number(yes);out.refusals+=Number(!yes)}out.sources++
 }return out
}
function actual(){
 let s=3102084036,rnd=n=>{s=(Math.imul(s,1664525)+1013904223)>>>0;return(s>>>8)%n},out=[];
 const Zs=[[414,44,330,359,385,91,482,516,348,161,151,33,130,335,41,337,264,118,520,77,503,149,250,528,326,366,426,343,159,413,298,560,489,507,67,291,139,465,572,504,146,17,338,448,546,545,52,203,60,157,347,525,3,532,177,235,276,460,40,485,514,163,551,450],[2,18,20,30,41,49,56,68,74,90,93,96,112,143,146,148,159,199,209,219,221,228,232,235,239,240,249,254,255,264,268,270,290,316,341,358,360,368,374,384,387,402,406,423,443,455,459,460,467,470,473,496,497,522,530,543,546,549,556,557,563,568,571,486]];
 function shuffle(a){for(let i=a.length-1;i>0;i--){let j=rnd(i+1);[a[i],a[j]]=[a[j],a[i]]}return a}
 for(let n of [24,48,96,192])for(let d of [6,9])for(let t=0;t<4;t++){let C=[],keys=new Set;for(let phase=0;phase<d;phase++){let block=null;for(let trial=0;trial<1000&&!block;trial++){let a=shuffle(Array.from({length:n},(_,i)=>i)),b=[];for(let i=0;i<n;i+=3)b.push(a.slice(i,i+3).sort((u,v)=>u-v));if(b.every(x=>!keys.has(x.join(","))))block=b}if(!block)throw Error("regular generator");for(let c of block){keys.add(c.join(","));C.push(c)}}shuffle(C);
 if(n===192&&d===9&&t<2){let Z=Zs[t],results=[];for(let K of [4,6,8,12,64]){let z=signedDefectBridge(n,C,Z,K,2000000);results.push({K,...z});if(z.status==="WITNESS")break}out.push({seed:369+t,Z,results})}
 }return out
}
module.exports={signedDefectBridge,campaign,actual};
if(require.main===module)console.log(JSON.stringify({tests:campaign(),actual:actual()}));
