// Exact finite cross-pollination. No normality or topology promotion.
// Monster walk: Meta-Introspector Research Group, monster commit
// b82b09439139155dd031b5b8e0f8fa777b917a52,
// experiments/bott_periodicity/monster_walk.tex, MonsterLean/MonsterWalk.lean.
// Canonical path policy: chboishabba/FRACDASH MONSTER10WALK_CANONICAL.md.
// M12 generators: John Leech (1969), doi:10.4153/CMB-1969-005-8,
// transported in DASHI/Foundations/TernaryGolay/MathieuPresentationAction.agda.
// CRT stream: original CRTPeriod.agda. OEIS A394826: Keith J. Bauer.
function run() {
 const assert=(v,m)=>{if(!v)throw Error(m)};
 const primes=[2,3,5,7,11,13,17,19,23,29,31,41,47,59,71];
 const ex=[46,20,9,6,2,3,1,1,1,1,1,1,1,1,1];
 const f=primes.map((p,i)=>BigInt(p)**BigInt(ex[i]));
 const M=f.reduce((a,b)=>a*b,1n),s=M.toString();
 const labels=["8080","1742","479","451","2875","8864","5990","496","1710","7570"];
 const expected=[2,11,32,27,7,2,3,20,7,2], masks=labels.map(()=>[]);
 let pos=0;const targets=labels.map(x=>{let t=s.slice(pos,pos+x.length+1);pos+=x.length;return t});
 const extensions=labels.map(()=>[]);
 for(let mask=0;mask<32768;mask++){
   let divisor=1n;for(let i=0;i<15;i++)if(mask>>i&1)divisor*=f[i];
   const a=(M/divisor).toString();
   for(let i=0;i<10;i++){
     if(a.startsWith(labels[i]))masks[i].push(mask);
     if(mask&&a.startsWith(targets[i]))extensions[i].push(mask);
   }
 }
 const counts=masks.map(x=>x.length),total=counts.reduce((a,b)=>a+b);
 assert(counts.every((x,i)=>x===expected[i])&&total===113,"basin counts");
 assert(masks[0].join(",")==="0,11992","identity mask retained");
 assert(8080===71*total+57&&355===5*71,"arithmetic coincidence");
 const base71=[Math.floor(8080/71**2),Math.floor(8080/71)%71,8080%71];
 assert(base71.join(",")==="1,42,57","radix normalization");
 let best=1,run=1,lds=counts.map(()=>1);
 for(let i=1;i<10;i++){
   run=counts[i]<counts[i-1]?run+1:1;best=Math.max(best,run);
   for(let j=0;j<i;j++)if(counts[j]>counts[i])lds[i]=Math.max(lds[i],lds[j]+1);
 }
 assert(best===4&&Math.max(...lds)===5&&new Set(counts).size===7,"graph-policy controls");
 assert(extensions[3].length===2&&extensions[7].length===1,"maximality controls");
 const period=71*59*47,d=n=>(n%71+n%59+n%47)%10;
 const freq=Array(10).fill(0),pairs=Array(100).fill(0),steps=new Set();
 for(let i=0;i<period;i++){let a=d(i),b=d(i+1);freq[a]++;pairs[10*a+b]++;steps.add((b-a+10)%10)}
 assert(freq.join(",")==="19688,19688,19688,19688,19688,19688,19689,19689,19689,19688","CRT occupancy");
 assert(pairs.filter(x=>x>0).length===60&&pairs[0]===0,"CRT joint obstruction");
 const S=[0,5,10,1,9,7,4,2,11,3,8,6],T=[9,5,10,4,3,1,7,6,11,0,2,8];
 const id=Array.from({length:12},(_,i)=>i),key=p=>String.fromCharCode(...p);
 const G=[id],seen=new Set([key(id)]);
 for(let i=0;i<G.length;i++)for(const gen of [S,T]){
   const p=G[i].map(x=>gen[x]),k=key(p);
   if(!seen.has(k)){seen.add(k);G.push(p);assert(G.length<=95040,"group size")}
 }
 const tuple5=new Set(G.map(p=>key(p.slice(0,5))));
 const H=G.filter(p=>p[0]===0&&p[1]===1);
 const distinctTriples=new Set(H.map(p=>key(p.slice(2,5))));
 assert(G.length===95040&&tuple5.size===95040&&H.length===720&&distinctTriples.size===720,"sharp action");
 const patterns={};for(let a=0;a<10;a++)for(let b=0;b<10;b++)for(let c=0;c<10;c++){
   const k=a===b?(b===c?"aaa":"aab"):a===c?"aba":b===c?"abb":"abc";
   patterns[k]=(patterns[k]||0)+1;
 }
 assert(patterns.aaa===10&&patterns.aab===90&&patterns.aba===90&&patterns.abb===90&&patterns.abc===720,"equality strata");
 let rem=355%113,initial=rem,cycle=0;do{rem=10*rem%113;cycle++;assert(cycle<=112,"rational period")}while(rem!==initial);
 const a=n=>(n+2)*(4*n*n-5*n+3)/6;
 assert([1,2,3,4,5,6].map(a).join(",")==="1,6,20,47,91,156","OEIS polynomial");
 return {counts,total,properTotal:total-1,identityMasks:masks[0],extensions,targets,base71,strictPathVertices:best,subsequenceVertices:Math.max(...lds),arbitraryStrictVertices:new Set(counts).size,crtPeriod:period,freq,pairSupport:pairs.filter(x=>x>0).length,pairSteps:[...steps].sort((a,b)=>a-b),m12:G.length,fiveTupleImages:tuple5.size,orderedTwoStabilizer:H.length,distinctTripleImages:distinctTriples.size,patterns,rational355Over113Period:cycle,normalityProved:false};
}
if(typeof console!=="undefined")console.log(JSON.stringify(run()));
