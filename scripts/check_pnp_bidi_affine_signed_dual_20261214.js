'use strict';
// Johl Brown / DASHI, ChatGPT-assisted. Classical GF(3) elimination, original row provenance; extension of check_pnp_source_affine_faces_20261214.js and check_pnp_bidi_signed_original_core_20261214.js at 3e5ae7e51ea1e9f509594683b93d16fcaa3e1df5. No unconditional acquisition or clock bound.
function dual(n,C,pins,support,limit=10000000,target=Array(n).fill(1)){
 const m=C.length,W=1+Math.ceil((n+m+1)/32),stop=Symbol(),bit=i=>1n<<BigInt(i),idx=b=>b.toString(2).length-1,mod=x=>(x%3+3)%3;let work=0,rank=0;
 const pay=(k=1)=>{if(k>limit-work)throw stop;work+=k},ck=(v,s)=>{if(!v)throw Error(s)},out=(status,extra={})=>({status,work,rank,...extra});
 function add(p,q,r,s){pay(W);let a=~(p|q),b=~(r|s);return [(p&b)|(a&r)|(q&s),(q&b)|(a&s)|(p&r)]}
 function subtract(a,b,sign){let [p,q]=add(a.p,a.q,sign===1?b.q:b.p,sign===1?b.p:b.q),[u,v]=add(a.u,a.v,sign===1?b.v:b.u,sign===1?b.u:b.v);return {p,q,u,v}}
 function normalize(a,k){pay(W);return a.p&k?a:{p:a.q,q:a.p,u:a.v,v:a.u}}
 try{
  ck(Number.isSafeInteger(limit)&&limit>=0&&Number.isSafeInteger(n)&&n>=0&&target.length===n&&target.every(v=>Number.isSafeInteger(v)&&v>=0),"input");pay(n+m+pins.length+support.length);
  let P=new Set(pins),B=new Set(support),F=new Set(),fmask=0n,rows=Array(n).fill(0n),rhs=target.map(mod),R=bit(m);
  ck(P.size===pins.length&&B.size===support.length&&support.every(j=>Number.isInteger(j)&&j>=0&&j<m)&&pins.every(j=>B.has(j)),"assumptions");
  for(let j of B){pay(W);if(!P.has(j)){F.add(j);fmask|=bit(j)}}
  for(let j=0;j<m;j++){pay();let seen=new Set();for(let r of C[j]){pay(W);ck(Number.isInteger(r)&&r>=0&&r<n&&!seen.has(r),"incidence");seen.add(r);if(P.has(j))rhs[r]=mod(rhs[r]-1);else if(F.has(j))rows[r]|=bit(j)}}
  function certificate(a,forced){
   let lambda=Array(n),plus=[],minus=[];for(let r=0;r<n;r++){pay(W);let k=bit(r);lambda[r]=a.u&k?1:a.v&k?2:0}
   for(let j=0;j<m;j++){pay();if(F.has(j))continue;let s=0;for(let r of C[j]){pay();s+=lambda[r]}if(s%3){if(P.has(j))plus.push(j);else minus.push(j)}}
   return out("CORE",{kind:forced===null?"affine":"boolean",lambda,forced,plus,minus});
  }
  const base=new Map();
  for(let r=0;r<n;r++){
   pay(W);let a={p:rows[r]|(rhs[r]===1?R:0n),q:rhs[r]===2?R:0n,u:bit(r),v:0n};
   for(;;){pay(W);let z=(a.p|a.q)&fmask,k=z&-z;if(!k){if((a.p|a.q)&R)return certificate(a,null);break}
    let b=base.get(k);if(!b){base.set(k,normalize(a,k));rank++;break}a=subtract(a,b,a.p&k?1:2)}
  }
  // Reverse eliminate the original affine boundary. No Boolean enumeration.
  let keys=[...base.keys()].sort((a,b)=>{pay(W);return a>b?-1:a<b?1:0}),done=[];
  for(let k of keys){let a=base.get(k);for(let [l,b] of done){pay(W);if((a.p|a.q)&l)a=subtract(a,b,a.p&l?1:2)}
   pay(W);if(((a.p|a.q)&fmask)===k&&(a.q&R))return certificate(a,idx(k));
   done.push([k,a]);
  }
  // Canonical affine section (nonpivots=0); accept only full integer replay.
  let Y=pins.slice(),boolean=true;for(let [k,a] of done){pay(W);if(a.q&R){boolean=false;break}if(a.p&R)Y.push(idx(k))}
  if(boolean){let count=Array(n).fill(0);pay(n+Y.length);for(let j of Y)for(let r of C[j]){pay();count[r]++}if(count.every((v,r)=>v===target[r]))return out("WITNESS",{chosen:Y})}
  return out("OPEN");
 }catch(e){if(e===stop)return out("UNKNOWN");throw e}
}

function verify(n,C,pins,support,z,target=Array(n).fill(1)){
 const P=new Set(pins),B=new Set(support),mod=x=>(x%3+3)%3;
 if(z.status==="WITNESS"){let Y=new Set(z.chosen),count=Array(n).fill(0);if(Y.size!==z.chosen.length||pins.some(j=>!Y.has(j))||z.chosen.some(j=>!B.has(j)))return false;for(let j of Y)for(let r of C[j])count[r]++;return count.every((v,r)=>v===target[r])}
 if(z.status!=="CORE")return z.status==="OPEN"||z.status==="UNKNOWN";
 if(z.lambda.length!==n||!z.lambda.every(v=>v===0||v===1||v===2))return false;
 let a=C.map(c=>mod(c.reduce((s,r)=>s+z.lambda[r],0))),b=mod(z.lambda.reduce((s,v,r)=>s+v*target[r],0)-pins.reduce((s,j)=>s+a[j],0)),plus=[],minus=[];
 for(let j=0;j<C.length;j++){if(P.has(j)){if(a[j])plus.push(j)}else if(!B.has(j)){if(a[j])minus.push(j)}else if(a[j]!==Number(j===z.forced))return false}
 if(JSON.stringify(plus)!==JSON.stringify(z.plus)||JSON.stringify(minus)!==JSON.stringify(z.minus))return false;
 return z.kind==="affine"?z.forced===null&&b!==0:z.kind==="boolean"&&B.has(z.forced)&&!P.has(z.forced)&&b===2;
}

function campaign(){
 let seed=369142,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,assignments:0,queries:0,affine:0,boolean:0,witness:0,open:0,openUnsat:0,globalChecks:0,caps:0},ck=(v,s)=>{if(!v)throw Error(s)};
 for(let t=0;t<500;t++){let n=1+rnd(7),m=1+rnd(10),C=Array.from({length:m},()=>{let b=1+rnd((1<<n)-1);return Array.from({length:n},(_,i)=>i).filter(i=>b>>i&1)}),Y=[];
  if(t%4===0){C.push(...Array.from({length:n},(_,r)=>[r]));m=C.length}
  for(let x=0;x<2**m;x++){T.assignments++;let q=[],a=Array(n).fill(0);for(let j=0;j<m;j++)if(x>>j&1){q.push(j);for(let r of C[j])a[r]++}if(a.every(v=>v===1))Y.push(q)}
  for(let k=0;k<4;k++){let B=C.map((_,j)=>j).filter(()=>rnd(4)!==0),P=B.filter(()=>rnd(5)===0),z=dual(n,C,P,B),yes=Y.some(y=>P.every(j=>y.includes(j))&&y.every(j=>B.includes(j)));
   ck(z.status!=="UNKNOWN"&&verify(n,C,P,B,z),"certificate replay");T.queries++;
   if(z.status==="CORE"){ck(!yes,"conditioned soundness");T[z.kind]++;for(let y of Y){T.globalChecks++;ck(!z.plus.every(j=>y.includes(j))||z.minus.some(j=>y.includes(j)),"global signed soundness")}}
   else if(z.status==="WITNESS"){T.witness++;ck(yes,"witness oracle")}else{T.open++;if(!yes)T.openUnsat++}
   ck(dual(n,C,P,B,z.work-1).status==="UNKNOWN","exact logical cap");T.caps++;
  }T.sources++;
 }
 // Explicit affine-consistent, Boolean-inconsistent triangle.
 let C=[[0,1],[1,2],[0,2]],z=dual(3,C,[],[0,1,2]);ck(z.kind==="boolean"&&verify(3,C,[],[0,1,2],z),"triangle Boolean guard");
 return T;
}

function replay(sources,ret,prior){
 const ck=(v,s)=>{if(!v)throw Error(s)},out=[];
 for(let {seed,n,C} of sources){let carriers=ret.find(x=>x.seed===seed).closure.queue.map(x=>x.P),initial=[...new Set(carriers.flat())],p=prior.find(x=>x.seed===seed),T={seed,queries:0,oldCore:0,oldUnknown:0,affine:0,boolean:0,witness:0,open:0,capped:0,oldCoreDirect:0,oldUnknownDirect:0,oldUnknownWitness:0,oldCoreWidth:0,directWidth:0,work:0,matchedBranchWork:0,matchedDualWork:0,smaller:0,equal:0,larger:0};
  for(let attempt of p.attempts){let P=carriers[attempt.i].slice(),B=new Set(initial);
   for(let h of attempt.trail){ck(P.length===h.pins&&B.size===h.bank,"prior replay counts");let bank=[...B],z=dual(n,C,P,bank),ok=verify(n,C,P,bank,z);ck(ok,"actual original certificate");T.queries++;T.work+=z.work;if(h.status==="CORE")T.oldCore++;else if(h.status==="UNKNOWN")T.oldUnknown++;
    if(z.status==="CORE"){T[z.kind]++;if(h.status==="CORE"){T.oldCoreDirect++;let a=h.plus.length+h.minus.length,b=z.plus.length+z.minus.length;T.oldCoreWidth+=a;T.directWidth+=b;T.matchedBranchWork+=h.work;T.matchedDualWork+=z.work;T[b<a?"smaller":b===a?"equal":"larger"]++}else if(h.status==="UNKNOWN")T.oldUnknownDirect++}
    else if(z.status==="WITNESS"){T.witness++;ck(h.status!=="CORE","contradiction with original core");if(h.status==="UNKNOWN")T.oldUnknownWitness++}
    else if(z.status==="OPEN")T.open++;else T.capped++;
    for(let x of h.actions){if(x.kind==="release"){ck(P.includes(x.j),"release");P=P.filter(j=>j!==x.j)}else{ck(!B.has(x.j),"admit");B.add(x.j)}}
   }ck(JSON.stringify(P)===JSON.stringify(attempt.pins)&&JSON.stringify([...B])===JSON.stringify(attempt.support),"final assumption replay");
  }out.push(T)
 }return out;
}
function actual(){const G=require('./check_pnp_bidi_partition_synthesis_20261214.js'),ret=require('./receipts/pnp_collective_retained_escape_20261214.json').results,prior=require('./receipts/pnp_bidi_signed_original_core_20261214.json').results,sources=[];G.wideCampaign({},0,(n,C,_,o)=>{if(n===192&&C.length===576&&o.seed<=370)sources.push({n,C,seed:o.seed});return {}});return replay(sources,ret,prior)}
module.exports={dual,verify,campaign,replay,actual};if(require.main===module)console.log(JSON.stringify({tests:campaign(),results:actual()}));
