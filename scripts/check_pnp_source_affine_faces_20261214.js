'use strict';
// Johl Brown / DASHI; agent-assisted extension. Source-owned affine
// boundary projection, not a new exact-cover solver. Donors: recursive
// payment boundary 20261213, cube face join 20261214, PNPF3AffineBoundary20261209.
// Classical Gaussian elimination and projection; Boolean boundary guards
// do not assert Boolean predecessor existence. Caller owns resource cap.
function boundaryCandidates(rows,cols,vs,B,pay=()=>{}){
 const ck=(x,m)=>{if(!x)throw Error(m)},bit=i=>1n<<BigInt(i),W=1+Math.ceil((rows+cols.length+B.length)/32);
 pay(W*(1+rows+cols.length+B.length+vs.length));
 ck(Number.isSafeInteger(rows)&&rows>=0,"row count");
 const all=bit(rows)-1n,local=new Set(vs),boundary=new Set(B);
 ck(local.size===vs.length&&boundary.size===B.length&&vs.every(i=>Number.isInteger(i)&&i>=0&&i<cols.length)&&B.every(i=>Number.isInteger(i)&&i>=0&&i<rows),"original owners");
 let bm=0n;for(const r of B){pay(W);bm|=bit(r)}
 const Z=[0n,0n],neg=a=>[a[1],a[0]];
 function add(a,b){pay(W);let [p,n]=a,[q,s]=b,u=~(p|n),v=~(q|s);return [(p&v)|(u&q)|(n&s),(n&v)|(u&s)|(p&q)]}
 function reduce(a,base){let rem=Z;for(;;){pay(W);let k=(a[0]|a[1])&-(a[0]|a[1]);if(!k)return rem;let q=base.get(k);if(q){a=add(a,a[0]&k?neg(q):q)}else if(a[0]&k){rem=[rem[0]|k,rem[1]];a=[a[0]^k,a[1]]}else{rem=[rem[0],rem[1]|k];a=[a[0],a[1]^k]}}}
 const bases=[new Map(),new Map()],support=[0n,0n];
 for(let i=0;i<cols.length;i++){pay(W);let c=cols[i];ck(typeof c==="bigint"&&c>0n&&!(c&~all),"source column");let j=local.has(i)?0:1,base=bases[j];support[j]|=c;
  let a=reduce([c,0n],base),k=(a[0]|a[1])&-(a[0]|a[1]);if(k)base.set(k,a[0]&k?a:neg(a))}
 ck(!(support[0]&support[1]&~bm),"unretained shared row");
 const left= support[0]&~bm, right=all&~left;
 let equations=new Map(),mod=x=>(x%3+3)%3;
 function insert(a,rhs){for(;;){pay(W);let k=(a[0]|a[1])&-(a[0]|a[1]);if(!k)return rhs===0;let q=equations.get(k);if(!q){if(a[1]&k){a=neg(a);rhs=mod(-rhs)}equations.set(k,{a,rhs});return true}
  let sign=a[0]&k?-1:1;a=add(a,sign===1?q.a:neg(q.a));rhs=mod(rhs+sign*q.rhs)}}
 const out=(status,extra={})=>({status,rank:equations.size,free:B.length-equations.size,sourceRanks:bases.map(b=>b.size),...extra});
 for(let j=0;j<2;j++){let base=bases[j],target=reduce([j===0?left:right,0n],base);if(j===0)target=neg(target);
  let u=B.map(r=>reduce([bit(r),0n],base));
  for(let r=0;r<rows;r++){pay(W);let b=bit(r),p=0n,n=0n;for(let i=0;i<B.length;i++){pay(W);if(u[i][0]&b)p|=bit(i);else if(u[i][1]&b)n|=bit(i)}
   if(!insert([p,n],target[0]&b?1:target[1]&b?2:0))return out("EMPTY",{candidates:[],visits:0})}}
 let piv=[...equations.keys()].sort((a,b)=>{pay(W);return a>b?-1:a<b?1:0}),free=B.map((_,i)=>bit(i)).filter(k=>{pay(W);return !equations.has(k)}),candidates=[],visits=0;
 function count(a){let n=0;while(a){pay(W);a&=a-1n;n++}return n}
 function visit(j,x){pay(W);if(j<free.length){visit(j+1,x);visit(j+1,x|free[j]);return}
  visits++;for(let k of piv){pay(W);let q=equations.get(k),v=mod(q.rhs-count(q.a[0]&x)+count(q.a[1]&x));if(v===2)return;if(v===1)x|=k}
  let mask=0n;for(let i=0;i<B.length;i++){pay(W);if(x&bit(i))mask|=bit(B[i])}candidates.push(mask)}
 visit(0,0n);return out(candidates.length?"AFFINE":"EMPTY",{candidates,visits});
}
function campaign(){
 let seed=3691214,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,ternary:0,profiles:0,exactProfiles:0,empty:0,caps:0},ck=(x,m)=>{if(!x)throw Error(m)},bit=i=>1n<<BigInt(i);
 for(let t=0;t<500;t++){let n=1+rnd(7),m=1+rnd(8),C=Array.from({length:m},()=>BigInt(1+rnd(2**n-1))),V=C.map((_,i)=>i).filter(()=>rnd(2)),S=new Set(V),l=0n,r=0n;
  for(let i=0;i<m;i++)if(S.has(i))l|=C[i];else r|=C[i];
  let B=Array.from({length:n},(_,i)=>i).filter(i=>Boolean(l&r&bit(i))||rnd(3)===0),expected=new Set(),exact=new Set();
  for(let a=0;a<3**m;a++){let k=a,x=Array(n).fill(0),p=Array(n).fill(0);for(let j=0;j<m;j++){let v=k%3;k=Math.floor(k/3);for(let i=0;i<n;i++)if(C[j]&bit(i)){x[i]+=v;if(S.has(j))p[i]+=v}}
   T.ternary++;if(x.some(v=>v%3!==1)||B.some(i=>p[i]%3===2))continue;let mask=B.reduce((b,i)=>b|(p[i]%3===1?bit(i):0n),0n);expected.add(mask);
   if(x.every(v=>v===1))exact.add(mask)}
  let work=0,q=boundaryCandidates(n,C,V,B,v=>work+=v);ck(q.candidates.length===expected.size&&q.candidates.every(x=>expected.has(x)),"affine profile oracle");ck([...exact].every(x=>q.candidates.includes(x)),"exact lift containment");
  let used=0,stopped=false;try{boundaryCandidates(n,C,V,B,v=>{if(v>work-1-used)throw "cap";used+=v})}catch(e){if(e!=="cap")throw e;stopped=true}ck(stopped,"cap");T.caps++;T.sources++;T.profiles+=expected.size;T.exactProfiles+=exact.size;T.empty+=Number(!expected.size);
 }
 let n=36,C=[],V=[],B=Array.from({length:n},(_,i)=>i);for(let j=0;j<12;j++){let c=7n<<BigInt(3*j);V.push(C.length);C.push(c,c)}
 let work=0,q=boundaryCandidates(n,C,V,B,v=>work+=v);ck(q.free===12&&q.visits===4096&&q.candidates.length===4096,"wide paired source");
 return {T,wide:{rows:n,rank:q.rank,free:q.free,visits:q.visits,profiles:q.candidates.length,work,ambientProfiles:String(2n**36n)}};
}
function sourceCutRank(rows,cols,parts,pay=()=>{}){
 const ck=(v,m)=>{if(!v)throw Error(m)},W=1+Math.ceil((rows+cols.length)/32),all=(1n<<BigInt(rows))-1n;
 pay(W*(1+rows+cols.length+parts.length));ck(Number.isSafeInteger(rows)&&rows>=0&&parts.length>=2,"source cut");
 let owner=new Int32Array(cols.length).fill(-1),bases=parts.map(()=>new Map()),full=new Map(),support=parts.map(()=>0n);
 for(let j=0;j<parts.length;j++)for(let i of parts[j]){pay();ck(Number.isInteger(i)&&i>=0&&i<cols.length&&owner[i]<0,"partition ownership");owner[i]=j}
 function add(a,b){pay(W);let [p,n]=a,[q,s]=b,u=~(p|n),v=~(q|s);return [(p&v)|(u&q)|(n&s),(n&v)|(u&s)|(p&q)]}
 function reduce(a,base){for(;;){pay(W);let k=(a[0]|a[1])&-(a[0]|a[1]);if(!k||!base.has(k))return a;let q=base.get(k);a=add(a,a[0]&k?[q[1],q[0]]:q)}}
 function insert(c,base){let a=reduce([c,0n],base),k=(a[0]|a[1])&-(a[0]|a[1]);if(k)base.set(k,a[0]&k?a:[a[1],a[0]])}
 for(let i=0;i<cols.length;i++){pay(W);let c=cols[i],j=owner[i];ck(j>=0&&typeof c==="bigint"&&c>0n&&!(c&~all),"original source");support[j]|=c;insert(c,bases[j]);insert(c,full)}
 let shared=0n,seen=0n;for(let c of support){pay(W);shared|=seen&c;seen|=c}
 let sharedRows=0;while(shared){pay(W);shared&=shared-1n;sharedRows++}
 let target=reduce([all,0n],full),ranks=bases.map(b=>b.size),feasible=!(target[0]|target[1]),dimension=ranks.reduce((a,b)=>a+b,0)-full.size;
 return {ranks,fullRank:full.size,sharedRows,feasible,dimension:feasible?dimension:null};
}
module.exports={boundaryCandidates,campaign,sourceCutRank};
if(require.main===module)console.log(JSON.stringify(campaign(),null,2));
