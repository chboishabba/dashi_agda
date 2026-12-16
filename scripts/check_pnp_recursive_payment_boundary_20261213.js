// Original payment boundary tree. Optional exact reference, not default.
// Existing liveFold/historyCredit; direct owner 17626a7f; shared row 304aeb0c.
// Classical separator decomposition and sum-product/min-plus DP.
"use strict";
const L=require("./check_pnp_ndim_boundary_fabric_20261210.js");
const AffineFaces=require("./check_pnp_source_affine_faces_20261214.js");
const bit=i=>1n<<BigInt(i),ck=(x,m)=>{if(!x)throw Error(m)},STOP=Symbol("cap");
function meter(cap){ck(Number.isSafeInteger(cap)&&cap>=0,"cap");let work=0;return {pay(n=1){ck(Number.isSafeInteger(n)&&n>=0,"charge");if(n>cap-work)throw STOP;work+=n},get work(){return work},get left(){return cap-work}}}
function add(a,b){let c=a+b;ck(Number.isSafeInteger(c)&&c>=0,"loss overflow");return c}
function acquire(rows,cols,cap=1000000,opt={}){
 const M=meter(cap),pay=M.pay,W=1+Math.ceil((rows+cols.length)/32),Bmax=opt.maxBoundary??4,probe=opt.probe??6,depth=opt.depth??12;
 const stats={nodes:0,leaves:0,splits:0,pairs:0,depth:0,probes:0,peakBoundary:0,peakLocal:0,archives:0};
 const out=(status,x={})=>({status,work:M.work,stats,...x});
 try{
  ck(Number.isSafeInteger(rows)&&rows>=0&&Number.isSafeInteger(Bmax)&&Bmax>=0&&Bmax<=(opt.affineBoundary?32:8)&&Number.isSafeInteger(probe)&&probe>=0&&probe<=16&&Number.isSafeInteger(depth)&&depth>=0&&depth<=32,"scope");
  pay(W*(rows+cols.length+1));let C=cols.slice(),all=bit(rows)-1n,post=Array.from({length:rows},()=>[]),sup=[],ids=new Map();
  for(let r=0;r<rows;r++){pay(W);ids.set(bit(r),r)}
  for(let v=0;v<C.length;v++){pay(W);let u=C[v];ck(typeof u==="bigint"&&u>0n&&!(u&~all),"support");let a=[];while(u){pay(W);let b=u&-u;u^=b;let r=ids.get(b);a.push(r);post[r].push(v)}sup.push(a)}
  function mask(rs){let m=0n;for(const r of rs){pay(W);m|=bit(r)}return m}
  function partition(rs,vs,cut){pay(rs.length+vs.length+cut.length);let rem=new Set(rs),avail=new Set(vs),parts=[];for(const r of cut)rem.delete(r);
   for(const r of rs){pay();if(!rem.delete(r))continue;let R=[r],V=[];for(let i=0;i<R.length;i++)for(const v of post[R[i]]){pay();if(!avail.delete(v))continue;V.push(v);for(const t of sup[v]){pay();if(rem.delete(t))R.push(t)}}parts.push({rs:R,vs:V})}
   for(const v of avail){pay();parts.push({rs:[],vs:[v]})}return parts}
  function discover(rs,vs,B,d){if(d>=depth||vs.length<=2)return null;let V=new Set(vs),best=null;pay(vs.length);
   function consider(cut){if(B.length+cut.length>Bmax)return;stats.probes++;let parts=partition(rs,vs,cut),largest=0;for(const p of parts){pay();largest=Math.max(largest,p.vs.length)}if(parts.length<2||largest>=vs.length)return;if(!best||largest<best.largest||largest===best.largest&&cut.length<best.cut.length)best={cut,parts,largest}}
   consider([]);if(best)return best;let rank=rs.map(r=>{let d=0;for(const v of post[r]){pay();if(V.has(v))d++}return {r,d}}).sort((a,b)=>{pay();return b.d-a.d||a.r-b.r}).slice(0,probe).map(x=>x.r);
   for(const r of rank)consider([r]);if(!best||best.largest*2>vs.length)for(let i=0;i<rank.length;i++)for(let j=i+1;j<rank.length;j++)consider([rank[i],rank[j]]);return best}
  function join(t,get,weighted,P){let D=new Map([[0n,weighted?{loss:0,w:0n}:{c:1n,w:0n}]]);
   for(const child of t.children){let F=get(child),E=new Map();for(const [a,u] of D)for(const [b,v] of F){P.pay(W);if(a&b)continue;let k=a|b,old=E.get(k);
    if(weighted){let loss=add(u.loss,v.loss);if(!old||loss<old.loss)E.set(k,{loss,w:u.w|v.w})}
    else{P.pay(W+Math.ceil((u.c.toString(2).length+v.c.toString(2).length+(old?.c.toString(2).length??0))/32));E.set(k,{c:u.c*v.c+(old?.c??0n),w:old?.w??(u.w|v.w)})}
   }D=E}
   let R=new Map();for(const [k,v] of D){P.pay(W);if((k&t.cm)!==t.cm)continue;ck(!(k&~(t.cm|t.bm)),"scope");R.set(k&t.bm,v)}return R}
  function build(rs,vs,B,d){pay(W*(rs.length+vs.length+B.length+1));let inc=0n;for(const v of vs){pay(W);inc|=C[v]}B=B.filter(r=>{pay(W);return !!(inc&bit(r))});
   stats.depth=Math.max(stats.depth,d);stats.peakBoundary=Math.max(stats.peakBoundary,B.length);let t={id:stats.nodes++,vs,bm:mask(B),profiles:new Map()},cut=discover(rs,vs,B,d);
   if(cut){stats.splits++;if(cut.cut.length===2)stats.pairs++;t.cm=mask(cut.cut);t.children=cut.parts.map(p=>build(p.rs,p.vs,[...B,...cut.cut],d+1));t.profiles=join(t,c=>c.profiles,false,M);return t}
   stats.leaves++;t.locals=new Map();
   // Optional global affine cut: all actual global witnesses survive.
   // Local profiles are now globally affine-admissible only; root counts
   // and weighted original witnesses retain their original semantics.
   let bank=null;if(opt.affineBoundary&&B.length){let q=AffineFaces.boundaryCandidates(rows,C,vs,B,pay);bank=q.candidates;stats.affineCalls=(stats.affineCalls??0)+1;stats.affineVisits=(stats.affineVisits??0)+q.visits;stats.affineProfiles=(stats.affineProfiles??0)+bank.length;stats.affineFreeMax=Math.max(stats.affineFreeMax??0,q.free)}
   for(let sig=0;sig<(bank?bank.length:2**B.length);sig++){pay(W);let paid=bank?B.filter(r=>!!(bank[sig]&bit(r))):B.filter((_,i)=>sig>>i&1),key=mask(paid),rr=[...rs,...paid],ix=new Map(rr.map((r,i)=>[r,i])),cs=[],map=[];pay(rr.length);
    for(const v of vs){pay(W);if(C[v]&t.bm&~key)continue;let u=0n;for(const r of sup[v]){pay(W);ck(ix.has(r),"local scope");u|=bit(ix.get(r))}ck(u>0n,"zero column");cs.push(u);map.push(v)}
    let z;if(!rr.length){ck(!cs.length,"empty");z={status:"WITNESS",count:"1",witness:"0",peak:1}}else{z=L.liveFold(rr.length,cs,M.left,{history:true,order:"retire",maxStates:opt.maxStates??4096});pay(z.work);if(z.status==="UNKNOWN")throw STOP;stats.peakLocal=Math.max(stats.peakLocal,z.peak)}
    if(z.status==="EMPTY")continue;let w=0n,x=BigInt(z.witness);for(let j=0;j<map.length;j++){pay(W);if(x&bit(j))w|=bit(map[j])}
    t.locals.set(key,{rows:rr.length,cs,map,H:z.history??null});if(z.history)stats.archives++;t.profiles.set(key,{c:BigInt(z.count),w});
   }return t}
  let root=build(Array.from({length:rows},(_,i)=>i),Array.from({length:C.length},(_,i)=>i),[],0),z=root.profiles.get(0n);if(!z)return out("EMPTY",{count:"0"});
  function replay(w,P,Z=null,O=null,H=null){let seen=0n,loss=0;for(let v=0;v<C.length;v++){P.pay(W);let b=!!(w&bit(v));if(b){ck(!(seen&C[v]),"overlap");seen|=C[v]}if(Z){ck(H[v]<0||H[v]===Number(b),"hard");loss=add(loss,b?O[v]:Z[v])}}ck(seen===all,"coverage");return loss}
  replay(z.w,M);
  // Qualification-only bounded Cartesian reopening.
  function paths(t,limit){if(!t.children){let R=new Map();for(const [k,l] of t.locals){let a=[];if(!l.H)a=[0n];else{let A=L.auditHistory(l.rows,l.cs,l.H);ck(A.count<=BigInt(limit),"qualification cap");for(let i=0n;i<A.count;i++){let x=BigInt(L.reopenHistory(l.rows,l.cs,l.H,i,()=>{},A).witness),w=0n;for(let j=0;j<l.map.length;j++)if(x&bit(j))w|=bit(l.map[j]);a.push(w)}}R.set(k,a)}return R}
   let D=new Map([[0n,[0n]]]);for(const c of t.children){let E=new Map(),F=paths(c,limit);for(const [a,U] of D)for(const [b,V] of F){if(a&b)continue;let k=a|b,p=E.get(k)??[];ck(p.length+U.length*V.length<=limit,"qualification cap");for(const u of U)for(const v of V)p.push(u|v);E.set(k,p)}D=E}let R=new Map();for(const [k,p] of D)if((k&t.cm)===t.cm)R.set(k&t.bm,p);return R}
  function credit(cap,saved=null){let P=meter(cap),n=C.length,Z,O,H,windows=0,cache=new Map();
   function evaluate(t,z,o,h,dirty,D,T,S){T.pay(t.vs.length+1);if(!t.vs.some(v=>dirty.has(v))&&D.has(t.id))return D.get(t.id);
    let R;if(t.children){S.branches++;R=join(t,c=>evaluate(c,z,o,h,dirty,D,T,S),true,T)}
    else{S.leaves++;R=new Map();for(const [k,l] of t.locals){T.pay(W);let inc=new Set(l.map),loss=0,w=0n,ok=true;for(const v of t.vs){T.pay(W);if(!inc.has(v)){if(h[v]===1)ok=false;loss=add(loss,z[v])}}if(!ok)continue;
      if(l.H){let q=L.historyCredit(l.rows,l.cs,l.H,T.left);T.pay(q.work);if(q.status==="UNKNOWN")throw STOP;ck(q.status==="VERIFIED","local credit");let d=l.map.map((v,j)=>{T.pay(W);return {column:j,zero:z[v],one:o[v],...(h[v]<0?{}:{pin:h[v]})}}),a=q.candidate(d,T.left);T.pay(a.work);if(a.status==="UNKNOWN")throw STOP;if(a.status==="EMPTY")continue;loss=add(loss,a.loss);let x=BigInt(a.witness);for(let j=0;j<l.map.length;j++){T.pay(W);if(x&bit(j))w|=bit(l.map[j])}}R.set(k,{loss,w});
    }}D.set(t.id,R);return R}
   try{P.pay(W*(n+1));Z=Array(n).fill(0);O=Array(n).fill(0);H=Array(n).fill(-1);if(saved){ck(saved.version===1&&saved.rows===rows&&Array.isArray(saved.source)&&saved.source.length===n&&["zero","one","hard"].every(k=>Array.isArray(saved[k])&&saved[k].length===n)&&Number.isSafeInteger(saved.windows)&&saved.windows>=0,"checkpoint");
    for(let v=0;v<n;v++){P.pay(W);ck(saved.source[v]===String(C[v])&&Number.isSafeInteger(saved.zero[v])&&saved.zero[v]>=0&&Number.isSafeInteger(saved.one[v])&&saved.one[v]>=0&&[-1,0,1].includes(saved.hard[v]),"checkpoint source");Z[v]=saved.zero[v];O[v]=saved.one[v];H[v]=saved.hard[v]}windows=saved.windows}
    let a=evaluate(root,Z,O,H,new Set(root.vs),cache,P,{leaves:0,branches:0}).get(0n);if(!a)return {status:"EMPTY",work:P.work};ck(replay(a.w,P,Z,O,H)===a.loss,"loss");
   }catch(e){if(e===STOP)return {status:"UNKNOWN",work:P.work};throw e}
   function update(delta,cap,commit){let T=meter(cap),S={leaves:0,branches:0};try{T.pay(W*(3*n+cache.size+1));let z=Z.slice(),o=O.slice(),h=H.slice(),D=new Map(cache),dirty=new Set();
    for(const e of delta){T.pay(W);let v=e.column,a=e.zero??0,b=e.one??0;ck(Number.isSafeInteger(v)&&v>=0&&v<n&&Number.isSafeInteger(a)&&a>=0&&Number.isSafeInteger(b)&&b>=0&&(e.pin===undefined||e.pin===0||e.pin===1),"evidence");if(e.pin!==undefined&&h[v]>=0&&h[v]!==e.pin)return {status:"EMPTY",work:T.work,committed:false,...S};z[v]=add(z[v],a);o[v]=add(o[v],b);if(e.pin!==undefined)h[v]=e.pin;if(a||b||e.pin!==undefined)dirty.add(v)}
    let a=evaluate(root,z,o,h,dirty,D,T,S).get(0n);if(!a)return {status:"EMPTY",work:T.work,committed:false,...S};ck(replay(a.w,T,z,o,h)===a.loss,"objective");if(commit){let next=add(windows,1);Z=z;O=o;H=h;cache=D;windows=next}return {status:"WITNESS",witness:String(a.w),loss:a.loss,committed:commit,work:T.work,...S};
   }catch(e){if(e===STOP)return {status:"UNKNOWN",work:T.work,committed:false,...S};throw e}}
   return {status:"VERIFIED",work:P.work,candidate:(d,c)=>update(d,c,false),observe:(d,c)=>update(d,c,true),checkpoint:()=>({version:1,rows,source:C.map(String),zero:Z.slice(),one:O.slice(),hard:H.slice(),windows})}}
  return out("WITNESS",{count:String(z.c),witness:String(z.w),credit,qualify:(limit=10000)=>(paths(root,limit).get(0n)??[]).map(String)});
 }catch(e){if(e===STOP)return out("UNKNOWN");throw e}
}
function pairStar(n){let cols=[],s=bit(n),t=bit(n+1);for(let i=0;i<n;i++){let a=bit(i);cols.push(a,a|s,a|t,a|s|t)}return {rows:n+2,cols}}
function nested(n){let cols=[],next=1;for(let i=0;i<n;i++){let h=bit(next++);cols.push(h,h|1n);for(let j=0;j<3;j++){let a=bit(next++),b=bit(next++);cols.push(a,b,a|b,a|h,a|b|h)}}return {rows:next,cols}}
function campaign(){
 let seed=3691548,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},S={sources:0,assignments:0,paths:0,empty:0,inhabited:0,windows:0,commits:0,caps:0,restores:0,wrongSource:0,splits:0,pairs:0},controls=[];
 function check(rows,cols){let sols=[],n=cols.length,all=bit(rows)-1n;for(let x=0;x<2**n;x++){let m=0n,ok=true;for(let v=0;v<n;v++)if(x>>v&1){if(m&cols[v]){ok=false;break}m|=cols[v]}if(ok&&m===all)sols.push(x);S.assignments++}
  let a=acquire(rows,cols,3000000);let affine=acquire(rows,cols,3000000,{affineBoundary:true});ck(affine.status===a.status&&affine.count===a.count,"global affine profile root count");if(affine.status==="WITNESS"){let paths=affine.qualify();ck(paths.length===sols.length&&new Set(paths).size===paths.length&&paths.every(w=>sols.includes(Number(w))),"affine profile root paths")}S.sources++;S.splits+=a.stats.splits;S.pairs+=a.stats.pairs;ck(a.status!=="UNKNOWN"&&BigInt(a.count)===BigInt(sols.length),"count");if(!sols.length){S.empty++;return}S.inhabited++;let got=a.qualify();ck(got.length===sols.length&&new Set(got).size===got.length&&got.every(w=>sols.includes(Number(w))),"paths");S.paths+=got.length;
  let q=a.credit(3000000);ck(q.status==="VERIFIED","credit");for(let i=0;i<4;i++){let before=q.checkpoint(),d=Array.from({length:1+rnd(3)},()=>({column:rnd(n),zero:rnd(4),one:rnd(4),...(rnd(4)===0?{pin:rnd(2)}:{})})),z=before.zero.slice(),o=before.one.slice(),h=before.hard.slice(),bad=false;
   for(const e of d){z[e.column]+=e.zero;o[e.column]+=e.one;if(e.pin!==undefined){if(h[e.column]>=0&&h[e.column]!==e.pin)bad=true;h[e.column]=e.pin}}
   let allowed=bad?[]:sols.filter(x=>h.every((b,j)=>b<0||b===(x>>j&1))),cost=x=>z.reduce((a,b,j)=>a+((x>>j&1)?o[j]:b),0),best=allowed.length?Math.min(...allowed.map(cost)):null;
   let p=q.candidate(d,3000000);ck(p.status===(best===null?"EMPTY":"WITNESS")&&(best===null||p.loss===best&&allowed.includes(Number(p.witness))&&cost(Number(p.witness))===best),"weighted");ck(JSON.stringify(q.checkpoint())===JSON.stringify(before),"speculative mutation");ck(q.observe(d,0).status==="UNKNOWN"&&JSON.stringify(q.checkpoint())===JSON.stringify(before),"cap mutation");S.caps++;
   let r=q.observe(d,3000000);ck(r.status===p.status&&r.loss===p.loss&&r.witness===p.witness,"commit parity");if(best===null)ck(JSON.stringify(q.checkpoint())===JSON.stringify(before),"empty mutation");else S.commits++;
   let saved=q.checkpoint(),rr=a.credit(3000000,JSON.parse(JSON.stringify(saved)));ck(rr.status==="VERIFIED"&&JSON.stringify(rr.checkpoint())===JSON.stringify(saved)&&rr.candidate([],3000000).loss===q.candidate([],3000000).loss,"restore");S.restores++;S.windows++;
  }let b=q.checkpoint();b.source[0]="0";let refused=false;try{a.credit(3000000,b)}catch(e){refused=true}ck(refused,"source identity");S.wrongSource++}
 for(let i=0;i<300;i++){let r=1+rnd(7),cols=Array.from({length:1+rnd(10)},()=>BigInt(1+rnd((1<<r)-1)));check(r,cols)}
 for(let n=2;n<=3;n++){let a=pairStar(n);check(a.rows,a.cols)}
 for(let [kind,ns] of [["pair",[4,8,16,32,64]],["nested",[4,8,16]]])for(let n of ns){let a=kind==="pair"?pairStar(n):nested(n),z=acquire(a.rows,a.cols,20000000);ck(z.status==="WITNESS","structured witness");if(kind==="pair")ck(BigInt(z.count)===BigInt(n*n)&&z.stats.pairs>0,"pair seam");else ck(z.stats.depth>=2,"recursive seam");
  let base=L.liveFold(a.rows,a.cols,20000000,{history:true,order:"retire"});if(base.status!=="UNKNOWN")ck(base.count===z.count,"baseline count");let q=z.credit(20000000);ck(q.status==="VERIFIED","structured credit");let p=q.observe([{column:0,one:9}],20000000);ck(p.status==="WITNESS"&&p.leaves===1,"dirty leaf "+JSON.stringify(p));controls.push({kind,n,count:z.count,work:z.work,base:base.work,baseStatus:base.status,stats:z.stats,update:p.work,dirty:p.leaves,branches:p.branches})}
 let q=acquire(1,[1n,1n],100000).credit(100000),a=q.observe([{column:0,zero:1}],100000),b=q.observe([{column:0,one:3}],100000);ck(a.witness==="1"&&b.witness==="2","winner reversal");return {S,controls,reversal:[a.witness,b.witness]};
}
function denseCampaign(O){
 const results=[];
 for(const a of O.fixtureSources()){
  const n=O.normalize(a.n,a.F,80000000),P=L.pullExactOne(a.n,n.H,80000000);
  ck(P.status==="ADMITTED","dense ingress");
  const z=acquire(P.rows.length,P.cols,2000000);
  if(z.status==="WITNESS"){
   let x=Array(a.n).fill(0),w=BigInt(z.witness);for(const [v,b] of n.fixed)x[v-1]=Number(b);
   for(let j=0;j<P.ids.length;j++)x[P.ids[j]-1]=Number(!!(w&bit(j)));
   ck(a.F.every(c=>c.some(l=>x[Math.abs(l)-1]===Number(l>0))),"dense CNF replay");
  }
  results.push({k:a.k,t:a.t,rows:P.rows.length,cols:P.cols.length,status:z.status,work:z.work,stats:z.stats,ingress:n.work+P.work});
 }
 return results;
}
function repetitionCampaign(){
 const a=acquire(1,[1n,1n],100000),q=a.credit(100000),stats=JSON.stringify(a.stats);
 let work=0;for(let i=0;i<4096;i++){let z=q.observe([{column:0,one:1}],100000);ck(z.status==="WITNESS"&&z.witness==="2"&&z.loss===0,"repeated evidence");work+=z.work}
 ck(q.checkpoint().one[0]===4096&&q.checkpoint().windows===4096&&JSON.stringify(a.stats)===stats&&a.count==="2","relation inventory");
 const tiny=acquire(1,[1n,1n],0);ck(tiny.status==="UNKNOWN"&&!tiny.credit&&!tiny.qualify,"partial relation");
 return {windows:4096,work,stats:a.stats,count:a.count};
}
module.exports={acquire,pairStar,nested,campaign,denseCampaign,repetitionCampaign};
if(require.main===module)console.log(JSON.stringify({reference:campaign(),repetition:repetitionCampaign(),dense:denseCampaign(require("./check_pnp_owner_partition_repair_20261210.js"))},null,2));
