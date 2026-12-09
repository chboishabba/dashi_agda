// Section100: syntax-sensitive bounded pin-neighbourhood accelerator; no SAT inference from failure.
function pinBall(M,n,F,r,per,B,run){
 const ck=(x,m)=>{if(!x)throw Error(m||"pin ball")},seq=n=>Array.from({length:n},(_,i)=>i);
 ck(Number.isSafeInteger(n)&&n>=1&&Number.isSafeInteger(r)&&r>=0&&Number.isSafeInteger(per)&&per>=0&&F.every(c=>c.every(l=>Number.isSafeInteger(l)&&l&&Math.abs(l)<=n)));
 let queries=0,invalid=0,levels=Array(r+1).fill(0),pins=[],grade=1+n+F.reduce((a,c)=>a+1+c.length,0);
 function valid(G,x){return typeof x==="bigint"&&x>=0n&&x<(1n<<BigInt(n))&&M.valid(G,x)}
 function visit(depth){
  if(pins.length===depth){let G=F.concat(pins.map(l=>[l]));B.pay(grade+2*depth+per);queries++;levels[depth]++;
   let z=run(G,n,per);if(z.status!=="WITNESS")return null;
   let x;try{x=BigInt(z.witness)}catch(e){invalid++;return null}
   B.pay(2*grade+2*depth);if(!valid(G,x)||!valid(F,x)){invalid++;return null}return {status:"WITNESS",witness:String(x),pins:pins.slice(),depth};
  }
  // Syntax-sensitive: keep every ordered appended pin sequence, including
  // repetitions. Deduplicating by the semantic subcube is not sound for
  // arbitrary candidate code. Contradictory pins can never verify.
  for(let j=1;j<=n;j++)for(let l of [-j,j]){B.pay();pins.push(l);let z=visit(depth);pins.pop();if(z)return z}return null
 }
 try{for(let depth=0;depth<=r;depth++){let z=visit(depth);if(z)return {...z,queries,levels,invalid,work:B.cap-B.left}}
 return {status:"NO_VERIFIED_EXIT",queries,levels,invalid,work:B.cap-B.left}
 }catch(e){if(e instanceof M.Refusal)return {status:"UNKNOWN",queries,levels,invalid,work:B.cap-B.left};throw e}
}
function campaign(M,K,Ball){
 const ck=(x,m)=>{if(!x)throw Error(m||"campaign")},seq=n=>Array.from({length:n},(_,i)=>i);let seed=100371,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)},fixtures=0,balls=0,closed=0,success=0,comparisons=0,refusals=0,depths={},actual=[];
 function raw(G,n,cap){let a=0n;for(let c of G)if(c.length===1&&c[0]>0)a|=1n<<BigInt(c[0]-1);if(M.valid(G,a))return {status:"WITNESS",witness:String(a)};
  // deliberately syntax-sensitive original candidate.
  if(G.length>1&&G.at(-1).length===1&&G.at(-2).length===1&&G.at(-2)[0]>G.at(-1)[0]){let x=(1n<<BigInt(n))-1n;if(M.valid(G,x))return {status:"WITNESS",witness:String(x)}}
  return {status:"UNKNOWN"}
 }
 function independent(F,n,r,run){let L=seq(n).flatMap(i=>[-i-1,i+1]);let good=[];for(let d=0;d<=r;d++){for(let i=0;i<L.length**d;i++){let p=seq(d).map(j=>L[Math.floor(i/L.length**j)%L.length]),G=F.concat(p.map(l=>[l])),q=run(G,n,0);comparisons++;if(q.status==="WITNESS"){let x=BigInt(q.witness);if(x>=0n&&x<(1n<<BigInt(n))&&M.valid(G,x))good.push(d)}}if(good.length)return d}return null}
 for(let n=1;n<=6;n++)for(let t=0;t<30;t++){let F=seq(rnd(10)).map(()=>seq(1+rnd(3)).map(()=> (rnd(2)?1:-1)*(1+rnd(n))));fixtures++;
  for(let r=0;r<=2;r++){let b=new M.Work(10000000),z=Ball(M,n,F,r,0,b,raw),d=independent(F,n,r,raw);ck((z.status==="WITNESS")===(d!==null));if(d!==null){ck(z.depth===d&&M.valid(F,BigInt(z.witness)));success++;depths[d]=(depths[d]??0)+1}else{ck(z.status==="NO_VERIFIED_EXIT"&&z.queries===seq(r+1).reduce((a,j)=>a+(2*n)**j,0));closed++}balls++;
  let q=Ball(M,n,F,r,0,new M.Work(0),raw);ck(q.status==="UNKNOWN"&&q.queries===0);refusals++
  }
 }
 // Ordered pin-only success, same semantic subcube in the opposite order
 // does not return a witness. This is not a semantic SAT oracle.
 let order=(G)=>JSON.stringify(G)===JSON.stringify([[2],[1]])?{status:"WITNESS",witness:"3"}:{status:"UNKNOWN"};
 let ord=Ball(M,2,[],2,0,new M.Work(1000000),order);ck(ord.status==="WITNESS"&&String(ord.pins)==="2,1"&&ord.depth===2);
 let malformed=Ball(M,2,[[1]],1,0,new M.Work(1000000),()=>({status:"WITNESS",witness:"8"}));ck(malformed.status==="NO_VERIFIED_EXIT"&&malformed.invalid===malformed.queries);
 // Actual original signed producer, one fixed per-call allowance; report
 // a stronger neighbourhood only if it verifies a new source witness.
 for(let n of [6,8,10,12])for(let t=0;t<8;t++){
  let F=seq(Math.round(4.26*n)).map(()=>{let I=new Set();while(I.size<3)I.add(1+rnd(n));return [...I].map(i=>rnd(2)?i:-i)}),cap=3000,run=(G,n,c)=>K.portfolio(G,n,2,new M.Work(c),"gated",true),root=run(F,n,cap),z=Ball(M,n,F,1,cap,new M.Work(150000),run);
  if(z.status==="WITNESS")ck(M.valid(F,BigInt(z.witness)));if(root.status==="WITNESS")ck(z.status==="WITNESS"&&z.depth===0);
  actual.push({n,root:root.status,ball:z.status,depth:z.depth??null,queries:z.queries,work:z.work})
 }
 return {fixtures,balls,closed,success,comparisons,refusals,depths,ordered:ord.pins,invalid:malformed.invalid,actual:actual.reduce((a,z)=>{a.root+=Number(z.root==="WITNESS");a.ball+=Number(z.ball==="WITNESS");a.new+=Number(z.root!=="WITNESS"&&z.ball==="WITNESS");return a},{root:0,ball:0,new:0}),actualRows:actual}
}
module.exports={pinBall,campaign};
if(require.main===module)console.log(JSON.stringify(campaign(require('./check_pnp_mixed_source_certificate_20261129.js'),require('./check_pnp_section94_weighted_sector_20261202.js'),pinBall),null,2));
