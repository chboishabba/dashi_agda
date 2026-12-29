'use strict';
// Johl Brown / DASHI, ChatGPT-assisted. Classical GF(2) syndrome solving and kernel-circuit Hamming descent; original signed closure and original mixedSession local repair reused. A parity point is not a full original cover unless integer replay passes. No uniform C1 or clock claim.
const P=require('./check_pnp_bidi_propagated_affine_dual_20261214.js'),S=require('./check_pnp_bidi_signed_original_core_20261214.js');
function parityLift(n,C,pins,bank,limit=500000,opt={}){
 const m=C.length,k=n/3,W=1+Math.ceil(m/32),R=1+Math.ceil(n/32),stop=Symbol(),bit=i=>1n<<BigInt(i);let work=0,first=null,best=null,chosenPoint=null,bestWeight=Infinity,bases=0,cycles=0,improvements=0,pairMoves=0,repairCalls=0,repairWork=0,seed=opt.seed??369;
 const pay=(v=1)=>{if(v>limit-work)throw stop;work+=v},out=(status,e={})=>({status,work,firstWeight:first,bestWeight:Number.isFinite(bestWeight)?bestWeight:null,bases,cycles,improvements,pairMoves,repairCalls,repairWork,...e}),ck=(v,s)=>{if(!v)throw Error(s)};
 function pop(x){pay(W);let v=0;while(x){let t=Number(x&0xffffffffn)>>>0;t-= (t>>>1)&0x55555555;t=(t&0x33333333)+((t>>>2)&0x33333333);v+=Math.imul((t+(t>>>4))&0x0f0f0f0f,0x01010101)>>>24;x>>=32n}return v}
 function ids(x){let a=[];while(x){pay(W);let h=x&-x;a.push(h.toString(2).length-1);x^=h}return a}
 function rnd(){pay();seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed}
 try{
  pay(n+m+bank.length+pins.length);if(n%3||C.some(c=>c.length!==3))return out("OPEN");
  let B=new Set(bank),P0=new Set(pins),pm=0n,paid=0n,all=bit(n)-1n,mask=C.map(c=>c.reduce((a,r)=>a|bit(r),0n)),deg=Array(n).fill(0);
  for(let j of pins){pay(R);ck(B.has(j)&&!(paid&mask[j]),"closed pins");paid|=mask[j];pm|=bit(j)}
  let free=bank.filter(j=>!P0.has(j));for(let j of free){pay(R);ck(!(paid&mask[j]),"closed free");for(let r of C[j]){pay();deg[r]++}}
  let target=all^paid,priority=free.map(j=>({j,score:C[j].reduce((a,r)=>a+deg[r],0),tie:j}));pay(4*free.length);
  function remember(x,w){
   if(first===null)first=w;
   if(w>=bestWeight)return;let Y=ids(x|pm),a=Array(n).fill(0);pay(n+Y.length);for(let j of Y){pay();ck(B.has(j),"bank");for(let r of C[j]){pay();a[r]++}}
   ck(Y.length===w&&a.every(v=>v>=1&&v%2===1)&&pins.every(j=>Y.includes(j)),"original parity replay");
   let defects=a.flatMap((v,r)=>v===1?[]:[[r,(v-1)/2]]);ck(defects.reduce((a,x)=>a+x[1],0)===(3*w-n)/2,"integer overpayment");
   best=x;bestWeight=w;chosenPoint={chosen:Y,defects,excess:w-k};return chosenPoint;
  }
  for(let pass=0;pass<(opt.bases??6);pass++){
   let soft=opt.balanced?Math.floor(limit*(pass+1)/(opt.bases??6)):limit;
   let order=priority.map(a=>({...a,tie:pass?rnd():a.j}));pay(order.length);
   order.sort((a,b)=>{pay(W);let aa=best&&best&bit(a.j)?1:0,bb=best&&best&bit(b.j)?1:0;return pass%2===1&&aa!==bb?bb-aa:a.score-b.score||a.tie-b.tie});
   let greedy=[],rest=[],occ=0n;for(let a of order){pay(R);if(!(occ&mask[a.j])){occ|=mask[a.j];greedy.push(a.j)}else rest.push(a.j)}
   let basis=new Map(),kernel=[];bases++;
   for(let j of greedy.concat(rest)){
    let v=mask[j],x=bit(j);pay(R+W);
    while(v){let h=v&-v,q=basis.get(h);pay(R+W);if(!q){basis.set(h,{v,x});break}v^=q.v;x^=q.x}
    if(!v){kernel.push(x);cycles++}
   }
   let v=target,x=0n;while(v){let h=v&-v,q=basis.get(h);pay(R+W);if(!q)return out("OPEN",{reason:"binary target not in active span"});v^=q.v;x^=q.x}
   let w=pop(x)+pins.length;remember(x,w);
   if(w===k)return out("WITNESS",{chosen:chosenPoint.chosen});
   for(;;){
    let bestMove=0n,bw=w,scored=[];for(let g of kernel){let h=pop(x^g)+pins.length;if(opt.pairTop)scored.push({g,h});if(h<bw){bw=h;bestMove=g}}
    if(!bestMove&&opt.pairs!==false){
     let list=kernel;if(opt.pairTop){scored.sort((a,b)=>{pay();return a.h-b.h});list=scored.slice(0,opt.pairTop).map(a=>a.g)}
     pairScan:for(let i=0;i<list.length;i++)for(let j=i+1;j<list.length;j++){if(opt.balanced&&work+W>soft)break pairScan;let g=list[i]^list[j],h=pop(x^g)+pins.length;if(h<bw){bw=h;bestMove=g}}
     if(bestMove)pairMoves++;
    }
    if(!bestMove)break;x^=bestMove;w=bw;improvements++;remember(x,w);if(w===k)return out("WITNESS",{chosen:chosenPoint.chosen});if(opt.balanced&&work>=soft)break;
   }
   // Original-source local repair only: keep every immutable pin and
   // clean selected column; release the overpaid-row owners.
   if(chosenPoint&&opt.repair!==false&&chosenPoint.excess<=(opt.maxRepairExcess??8)&&limit-work>20000){
    let bad=new Set(chosenPoint.defects.map(v=>v[0])),fixed=chosenPoint.chosen.filter(j=>P0.has(j)||C[j].every(r=>!bad.has(r)));pay(chosenPoint.chosen.length*4);
    let room=Math.min(opt.repairCap??50000,limit-work);repairCalls++;
    try{let session=S.mixedSession(n,C,room),z=session.solve(fixed,bank,session.left);let used=session.work;pay(used);repairWork+=used;if(z.status==="WITNESS"){let a=Array(n).fill(0);pay(n+z.chosen.length);for(let j of z.chosen)for(let r of C[j]){pay();a[r]++}ck(a.every(v=>v===1)&&pins.every(j=>z.chosen.includes(j))&&z.chosen.every(j=>B.has(j)),"repair original replay");bestWeight=k;return out("WITNESS",{chosen:z.chosen,repair:true})}}catch(e){if(typeof e!=="symbol")throw e;pay(room);repairWork+=room}
   }
  }
  return out("OPEN",chosenPoint?{point:chosenPoint}:{});
 }catch(e){if(e===stop)return out("UNKNOWN",chosenPoint?{point:chosenPoint}:{});throw e}
}

function query(n,C,pins,bank,limit=500000,opt={}){
 let meta=null;let z=P.query(n,C,pins,bank,limit,false,false,(n,C,p,b,cap)=>{meta=parityLift(n,C,p,b,cap,opt);return meta});return {...z,lift:meta};
}

function verify(n,C,pins,bank,z){
 if(!P.verify(n,C,pins,bank,z))return false;
 if(z.lift?.point){let Y=z.lift.point.chosen,B=new Set(bank),a=Array(n).fill(0);if(new Set(Y).size!==Y.length||Y.some(j=>!B.has(j))||pins.some(j=>!Y.includes(j)))return false;for(let j of Y)for(let r of C[j])a[r]++;let defects=a.flatMap((v,r)=>v===1?[]:[[r,(v-1)/2]]);if(a.some(v=>v<1||v%2!==1)||JSON.stringify(defects)!==JSON.stringify(z.lift.point.defects)||Y.length-n/3!==z.lift.point.excess||Y.length!==z.lift.bestWeight)return false}
 return true;
}

function campaign(K){
 let seed=369707,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,queries:0,subsets:0,witness:0,core:0,open:0,unknown:0,points:0,improved:0,globalChecks:0,caps:0},ck=(v,s)=>{if(!v)throw Error(s)};
 for(let t=0;t<400;t++){let n=3*(2+rnd(3)),C=[];for(let j=0;j<5+rnd(10);j++){let a=new Set();while(a.size<3)a.add(rnd(n));C.push([...a])}if(t%3===0)for(let r=0;r<n;r+=3)C.push([r,r+1,r+2]);let m=C.length,Y=[];
  for(let x=0;x<2**m;x++){T.subsets++;let y=[],a=Array(n).fill(0);for(let j=0;j<m;j++)if(x>>j&1){y.push(j);for(let r of C[j])a[r]++}if(a.every(v=>v===1))Y.push(y)}
  for(let i=0;i<3;i++){let B=C.map((_,j)=>j).filter(()=>rnd(5)!==0),P=B.filter(()=>rnd(7)===0),z=K.query(n,C,P,B,1e6,{bases:4,repair:false}),ys=Y.filter(y=>P.every(j=>y.includes(j))&&y.every(j=>B.includes(j)));T.queries++;ck(K.verify(n,C,P,B,z),"original proof/point");if(z.status==="WITNESS"){T.witness++;ck(ys.length,"false witness")}else if(z.status==="CORE"){T.core++;ck(!ys.length,"false core");for(let y of Y){T.globalChecks++;ck(!z.plus.every(j=>y.includes(j))||z.minus.some(j=>y.includes(j)),"global signed")}}else if(z.status==="OPEN")T.open++;else T.unknown++;
   if(z.lift?.point){T.points++;T.improved+=Number(z.lift.bestWeight<z.lift.firstWeight)}
   ck(K.query(n,C,P,B,z.work-1,{bases:4,repair:false}).status==="UNKNOWN","cap");T.caps++;
  }T.sources++;
 }return T;
}

function replay(sources,ret,prior,K,limit=500000,opt={}){
 let out=[],ck=(v,s)=>{if(!v)throw Error(s)};
 for(let {seed,n,C} of sources){let hash=2166136261;for(let a of C)for(let r of a)hash=Math.imul(hash^r,16777619)>>>0;ck(hash===[1802515415,2953556593][seed-369],"original fingerprint");
  let carriers=ret.find(x=>x.seed===seed).closure.queue.map(x=>x.P),initial=[...new Set(carriers.flat())],p=prior.find(x=>x.seed===seed),T={seed,fingerprint:hash,queries:0,witness:0,core:0,open:0,unknown:0,work:0,firstMin:null,bestMin:null,improved:0,points:0,repairCalls:0,repairWork:0,details:[]},index=0;
  for(let a of p.attempts){let P=a.i===undefined?[]:carriers[a.i].slice(),B=new Set(initial);for(let h of a.trail){ck(P.length===h.pins&&B.size===h.bank,"prior state");if(h.status==="UNKNOWN"){
   let z=K.query(n,C,P,[...B],limit,{...opt,seed:seed+index}),v=z.lift;ck(K.verify(n,C,P,[...B],z),"actual parity original proof");T.queries++;T[z.status.toLowerCase()]++;T.work+=z.work;
   if(v?.firstWeight!==null&&v?.firstWeight!==undefined)T.firstMin=T.firstMin===null?v.firstWeight:Math.min(T.firstMin,v.firstWeight);
   if(v?.bestWeight!==null&&v?.bestWeight!==undefined){T.bestMin=T.bestMin===null?v.bestWeight:Math.min(T.bestMin,v.bestWeight);T.improved+=Number(v.bestWeight<v.firstWeight)}
   T.points+=Number(!!v?.point);T.repairCalls+=v?.repairCalls??0;T.repairWork+=v?.repairWork??0;T.details.push({index,attempt:a.i,status:z.status,work:z.work,lift:v,...(z.chosen?{chosen:z.chosen}:{})});
  }for(let x of h.actions){if(x.kind==="release"){ck(P.includes(x.j),"release");P=P.filter(j=>j!==x.j)}else{ck(!B.has(x.j),"admit");B.add(x.j)}}index++}
  ck(JSON.stringify(P)===JSON.stringify(a.pins)&&JSON.stringify([...B])===JSON.stringify(a.support),"final replay");
  }out.push(T)
 }return out;
}
function actual(limit=500000,opt={bases:4,pairs:true,repair:true,repairCap:50000,maxRepairExcess:8}){const G=require('./check_pnp_bidi_partition_synthesis_20261214.js'),ret=require('./receipts/pnp_collective_retained_escape_20261214.json').results,prior=require('./receipts/pnp_bidi_signed_original_core_20261214.json').results,sources=[];G.wideCampaign({},0,(n,C,_,o)=>{if(n===192&&C.length===576&&o.seed<=370)sources.push({n,C,seed:o.seed});return {}});return replay(sources,ret,prior,{query,verify},limit,opt)}
module.exports={parityLift,query,verify,campaign,replay,actual};if(require.main===module)console.log(JSON.stringify(process.argv.includes('--refresh')?actual(500000,{bases:8,pairs:false,repair:true,repairCap:50000,maxRepairExcess:8}):process.argv.includes('--balanced')?actual(500000,{bases:6,pairs:true,pairTop:24,balanced:true,repair:true,repairCap:50000,maxRepairExcess:8}):process.argv.includes('--actual')?actual():campaign({query,verify})));
