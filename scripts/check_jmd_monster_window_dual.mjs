import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
const bytes=readFileSync(process.argv[2]??new URL('./fixtures/jmd_monster_prime_exponents.txt',import.meta.url));
const hash=createHash('sha1').update('blob '+bytes.length+'\0').update(bytes).digest('hex');
if(hash!=='d20fe421f66f2d6feea606619971d73181ba35c0')throw Error('fixture identity');
const enc=bytes.toString().trim();
const rows=Array.from({length:194},(_,i)=>Array.from({length:15},(_,j)=>+enc.slice(i*30+j*2,i*30+j*2+2)));
const U=[...new Map(rows.map(v=>[v.join(','),v])).values()];
const rank=v=>v.reduce((a,b)=>a+b,0),meet=(a,b)=>a.map((x,i)=>Math.min(x,b[i]));
const cert=JSON.parse(readFileSync(process.argv[3]??new URL('./fixtures/jmd_monster_window_dual.json',import.meta.url),'utf8'));
const sum=a=>a.reduce((s,x)=>s+x,0),check=(x,msg)=>{if(!x)throw Error(msg)};
function verify(lo,records){
 const clip=r=>Math.max(0,r-lo+1),R=U.map(rank);
 const owner=new Map,seen=new Set;let lower=0,upper=0,subsets=0,splits=0,cuts=0;
 for(const [ids,scale,p,cliques,selected] of records){
  check(ids.length>1&&ids.length===p.length&&Number.isSafeInteger(scale)&&scale>0,'price domain');
  check(p.every(x=>Number.isSafeInteger(x)&&x>=0),'negative or noninteger price');
  for(const i of ids){check(Number.isInteger(i)&&R[i]>=lo&&!seen.has(i),'component membership');seen.add(i);owner.set(i,ids)}
  const n=ids.length,bits=ids.map((_,j)=>1n<<BigInt(j)),F=new Map,member=new Map;
  function gen(j,mask,m,indices){for(let k=j;k<n;k++){let q=m?meet(m,U[ids[k]]):U[ids[k]];if(rank(q)<lo)continue;let g=mask|bits[k],is=indices.concat(k);F.set(g,{reward:0,clip:clip(rank(q)),ids:is});gen(k+1,g,q,is)}}
  gen(0,0n,null,[]);subsets+=F.size;
  for(const [g,x] of [...F].sort((a,b)=>a[1].ids.length-b[1].ids.length))if(x.ids.length>1){let z=0,b=g&-g;for(let a=(g-1n)&g;a;a=(a-1n)&g)if(a&b){splits++;z=Math.max(z,F.get(a).reward+F.get(g^a).reward)}x.reward=x.clip+z}
  let total=sum(p);for(const [w,raw] of cliques){check(Number.isSafeInteger(w)&&w>=0,'clique price');const q=raw.map(BigInt);check(q.length>1&&new Set(q).size===q.length&&q.every(g=>F.has(g)&&F.get(g).ids.length>1),'clique group');for(let i=0;i<q.length;i++)for(let j=0;j<i;j++)check((q[i]&q[j])!==0n,'nonconflicting clique');for(const g of q)member.set(g,(member.get(g)??0)+w);total+=w;cuts++}
  check(Number.isSafeInteger(total),'unsafe price total');
  for(const [g,x] of F)if(x.ids.length>1){let cost=sum(x.ids.map(i=>p[i]))+(member.get(g)??0);check(Number.isSafeInteger(scale*x.reward)&&cost>=scale*x.reward,'uncovered reward')}
  let used=0n,saving=0;for(const raw of selected){let g=BigInt(raw);check(F.has(g)&&F.get(g).ids.length>1&&(used&g)===0n,'invalid partition');used|=g;saving+=F.get(g).reward}
  const base=sum(ids.map(i=>clip(R[i])));lower+=base-Number(BigInt(total)/BigInt(scale));upper+=base-saving;
 }
 // Missing terminals are singleton components; verify all cross-component pairs.
 for(let i=0;i<U.length;i++)if(R[i]>=lo){if(!seen.has(i)){owner.set(i,[i]);lower+=clip(R[i]);upper+=clip(R[i]);subsets++}for(let j=0;j<i;j++)if(R[j]>=lo&&owner.get(i)!==owner.get(j))check(rank(meet(U[i],U[j]))<lo,'unsound component split')}
 check(lower<=upper,'inverted interval');return {lo,lower,upper,subsets,splits,cuts};
}
const results=Object.entries(cert).map(([r,c])=>verify(+r,c));
const expected=[[22,670,694],[23,613,613],[24,558,558],[25,506,506],[26,451,451],[27,402,402]];
check(JSON.stringify(results.map(q=>[q.lo,q.lower,q.upper]))===JSON.stringify(expected),'window regression');
const bad=structuredClone(cert['23']);for(const r of bad){r[2].fill(0);r[3]=[]}let refused=false;try{verify(23,bad)}catch{refused=true}check(refused,'forged dual accepted');
console.log(JSON.stringify({fixture:hash,records:rows.length,distinct:U.length,results,refused}));


// A separate fixture retains the earlier interval certificates unchanged.
if(process.argv.includes('--tight')){
const tight=JSON.parse(readFileSync(new URL('./fixtures/jmd_monster_window_dual_tight.json',import.meta.url),'utf8'));
const tightened=Object.entries(tight).map(([r,c])=>verify(+r,c));
check(JSON.stringify(tightened.map(q=>[q.lo,q.lower,q.upper]))===JSON.stringify([[21,722,722],[22,670,670]]),'tight window regression');
console.log(JSON.stringify({tightened}));
}
