// Reproduce adaptive gate acceptance against the exact Section89 campaign.
const {selective,campaign}=require("./check_pnp_section89_selective_support_20261201.js");
const {factorSupport}=require("./check_pnp_section90_factor_support_20261201.js");
let routes={};
const adaptive=(n,E,P,c)=>{let z=factorSupport(selective,n,E,P,c,true);routes[z.route??"coface-empty"]=(routes[z.route??"coface-empty"]??0)+1;return z};
let old=campaign(selective),next=campaign(adaptive);
const matched=old.dense.map((a,i)=>({n:a.n,old:a.status,adaptive:next.dense[i].status,oldExpanded:a.stats.expanded,newExpanded:next.dense[i].stats.expanded,oldLo:a.lo,newLo:next.dense[i].lo,oldHi:a.hi,newHi:next.dense[i].hi,preprocessRankCalls:next.dense[i].stats.rankCalls,preprocessNormalReads:next.dense[i].stats.normalReads}));
const dense=[];for(let n of [8,16,32,64,128]){let bit=i=>1n<<BigInt(i),mask=bit(n)-1n,N=Array.from({length:n},(_,i)=>mask^bit(i)),E=[];for(let i=0;i<n;i+=2)E.push([[N[i],0],[N[i+1],0]]);let z=adaptive(n,E,[],128),truth=3n**BigInt(n/2);if(z.lo!==truth||z.hi!==truth||z.route!=="factor")throw Error("dense control");dense.push({n,route:z.route,expanded:z.stats.expanded,cacheHits:z.stats.cacheHits,lo:String(z.lo),hi:String(z.hi)})}
if(matched.some(x=>x.old!==x.adaptive))throw Error("matched status regression");
console.log(JSON.stringify({status:"PASS",routes,small:{trials:next.trials,points:next.points,exact:next.exact,interval:next.interval,witnesses:next.witnesses,empty:next.empty},matched,dense},null,2));
