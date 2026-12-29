'use strict';
// Johl Brown / DASHI, ChatGPT-assisted. Original exact-one complement substitution and conditional domain conflict intersection; reuse signed core and collective demand closure. Pure positive projected requirements retain exact original row proof. No C1 totality or native clock.
const S=require('./check_pnp_bidi_signed_original_core_20261214.js'),D=require('./check_pnp_bidi_collective_demand_closure_20261214.js');
function pull(src,pins,bank,limit=500000,opt={}){
 let {n,m,W,all,post,conflict,C,D:demands}=src,work=0,stop=Symbol(),pay=(v=1)=>{if(v>limit-work)throw stop;work+=v},bit=j=>1n<<BigInt(j),idx=b=>b.toString(2).length-1,ck=(v,s)=>{if(!v)throw Error(s)},proof=[],extra=[],seen=new Set(),last=null,base=null,T={rounds:0,seedScans:0,projections:0,potential:0,strict:0,closureWork:0};
 function mask(a){let v=0n;for(let j of a){pay(W);v|=bit(j)}return v}
 function ids(v){let a=[];for(;v;v&=v-1n){pay(W);a.push(idx(v&-v))}return a}
 function bad(v){let b=all;for(;v&&b;v&=v-1n){pay(W);b&=conflict[idx(v&-v)]}return b}
 function pop(v){pay(W);let a=0;while(v){let t=Number(v&0xffffffffn)>>>0;t-=(t>>>1)&0x55555555;t=(t&0x33333333)+((t>>>2)&0x33333333);a+=Math.imul((t+(t>>>4))&0x0f0f0f0f,0x01010101)>>>24;v>>=32n}return a}
 function out(status){return {status,work,...T,proof,base,last}}
 try{
  for(let round=0;round<(opt.rounds??4);round++){
   T.rounds++;let z=D.closure({...src,D:demands.concat(extra)},pins,bank,limit-work);pay(z.work);T.closureWork+=z.work;last=z;if(!base)base=z;
   if(z.status!=="OPEN")return out(z.status);
   let L=mask(z.support),X=mask(z.pins),U=L&~X,before=proof.length,union=0n,cache=new Map();
   // For each original p, each of its three row alternatives supplies
   // the exact equivalence not x_p iff some other posting is selected.
   function alternative(p){
    if(cache.has(p))return cache.get(p);let a=[],g=0n;
    for(let r of C[p]){pay(W);let q=post[r]&~bit(p),live=q&L,b=bad(live);a.push({r,q,b,size:pop(live)});g|=b}
    a.sort((a,b)=>a.size-b.size||a.r-b.r);let z={a,g};cache.set(p,z);return z
   }
   for(let i=n;i<demands.length;i++){
    let d=demands[i];pay(W);T.seedScans++;if(d.q&X)continue;
    let b=bad(d.q&L)&U;if(!b)continue;
    let P=ids(d.p),A=[];for(let p of P){let a=alternative(p);b&=a.g;pay(W);if(!b)break;A.push(a)}
    if(!b)continue;union|=b;
    for(let v=b;v;v&=v-1n){pay(W);let j=idx(v&-v),q=d.q,rows=[];
     for(let a of A){pay(W);let h=a.a.find(x=>x.b&bit(j));ck(h,"projection row");q|=h.q;rows.push(h.r)}
     ck(!(q&L&~conflict[j]),"projected entire demand conflicts");
     let key=String(q);if(seen.has(key))continue;seen.add(key);
     let receipt={seed:i-n,rows,minus:ids(q),excludes:j};proof.push(receipt);extra.push({p:0n,q});T.projections++;
    }
   }
   T.potential+=pop(union);
   if(proof.length===before)return out("OPEN");
   T.strict+=pop(union);
  }
  // Consume the final acquired projections before handing the closure
  // forward. If cutoff, preserve proofs but do not use partial state.
  let z=D.closure({...src,D:demands.concat(extra)},pins,bank,limit-work);pay(z.work);T.closureWork+=z.work;last=z;return out(z.status);
 }catch(e){if(e===stop)return out("UNKNOWN");throw e}
}

function verify(src,seeds,z){
 let m=src.m;for(let p of z.proof){let d=seeds[p.seed];if(!d||p.rows.length!==d.plus.length)return false;
 // Producer enumerates positive original IDs in ascending order.
 let P=d.plus.slice().sort((a,b)=>a-b),Q=new Set(d.minus);
 for(let i=0;i<P.length;i++){let j=P[i],r=p.rows[i];if(!src.C[j].includes(r))return false;for(let k=0;k<m;k++)if(k!==j&&src.C[k].includes(r))Q.add(k)}
 if(Q.size!==p.minus.length||p.minus.some(j=>!Q.has(j)))return false;
 }return true
}

function compose(src,solver,pins,bank,cap=500000,opt={}){
 let start=solver.work,limit=Math.min(cap,solver.left),z=pull(src,pins,bank,limit,opt);solver.pay(z.work);
 let {base,last,proof,...meta}=z;meta.proof=proof;meta.baseStatus=base?.status;meta.baseSupport=base?.support?.length??null;meta.basePins=base?.pins?.length??null;meta.finalSupport=last?.support?.length??null;meta.finalPins=last?.pins?.length??null;
 const out=(r)=>({...r,work:solver.work-start,pull:meta});
 if(z.status==="UNKNOWN")return out({status:"UNKNOWN"});
 if(z.status!=="OPEN")return out(last);
 let reserve=3*src.m+1;if(solver.work-start+reserve>=limit)return out({status:"UNKNOWN"});
 let r=solver.solve(last.pins,last.support,limit-(solver.work-start)-reserve);if(r.status!=="CORE")return out(r);
 solver.pay(src.m+r.plus.length+r.minus.length+1);let h=0n;for(let j of r.plus.concat(r.minus))h|=BigInt(last.reasonMasks[j]);
 let P=new Set(pins),B=new Set(bank),plus=[],minus=[];for(let j=0;j<src.m;j++)if(h&(1n<<BigInt(j))){if(P.has(j))plus.push(j);else if(!B.has(j))minus.push(j);else throw Error("scope")}
 return out({...r,plus,minus})
}

function campaign(K){
 let seed=369431,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,subsets:0,seeds:0,queries:0,projections:0,strict:0,globalChecks:0,core:0,witness:0,open:0,cap:0,composed:0},ck=(v,s)=>{if(!v)throw Error(s)};
 for(let t=0;t<400;t++){let n=3*(2+rnd(3)),C=[];for(let j=0;j<6+rnd(9);j++){let a=new Set();while(a.size<3)a.add(rnd(n));C.push([...a])}if(t%3===0)for(let r=0;r<n;r+=3)C.push([r,r+1,r+2]);let m=C.length,Y=[],all=C.map((_,j)=>j);
  for(let x=0;x<2**m;x++){T.subsets++;let y=[],a=Array(n).fill(0);for(let j=0;j<m;j++)if(x>>j&1){y.push(j);for(let r of C[j])a[r]++}if(a.every(v=>v===1))Y.push(y)}
  let ses=S.mixedSession(n,C,1e7),seeds=[];for(let i=0;i<8;i++){let B=all.filter(()=>rnd(4)!==0),P=[],rs=new Set();for(let j of B)if(rnd(5)===0&&C[j].every(r=>!rs.has(r))){P.push(j);C[j].forEach(r=>rs.add(r))}let z=ses.solve(P,B,1e6);if(z.status==="CORE")seeds.push(z)}
  let src=D.demandSource(n,C,seeds);T.seeds+=seeds.length;
  for(let i=0;i<4;i++){let B=all.filter(()=>rnd(6)!==0),P=[],rs=new Set();for(let j of B)if(rnd(8)===0&&C[j].every(r=>!rs.has(r))){P.push(j);C[j].forEach(r=>rs.add(r))}let ys=Y.filter(y=>P.every(j=>y.includes(j))&&y.every(j=>B.includes(j))),z=K.pull(src,P,B,1e6);ck(z.status!=="UNKNOWN"&&K.verify(src,seeds,z),"projection proof");T.queries++;T[z.status.toLowerCase()]++;T.projections+=z.projections;T.strict+=Number(z.base.status!==z.status||z.status==="OPEN"&&z.last.support.length<z.base.support.length);
   for(let p of z.proof)for(let y of Y){ck(p.minus.some(j=>y.includes(j)),"global projected demand");T.globalChecks++}
   if(z.status==="CORE")ck(!ys.length,"false refusal");if(z.status==="WITNESS")ck(ys.length,"false witness");if(z.status==="OPEN")for(let y of ys)ck(z.last.pins.every(j=>y.includes(j))&&y.every(j=>z.last.support.includes(j)),"lost cover");
   let q=K.pull(src,P,B,z.work-1);ck(q.status==="UNKNOWN"&&K.verify(src,seeds,q),"cap");T.cap++;
   let r=K.compose(src,ses,P,B,1e6);ck(r.status!=="UNKNOWN"&&(r.status==="WITNESS")===!!ys.length,"composed");if(r.status==="CORE")for(let y of Y)ck(!r.plus.every(j=>y.includes(j))||r.minus.some(j=>y.includes(j)),"global composed");T.composed++;
  }T.sources++;
 }return T
}
function actualReplay(sources,ret,prior,prev,K,limit=25000000,queryCap=500000){
 let results=[],ck=(v,s)=>{if(!v)throw Error(s)};
 for(let {seed,n,C} of sources){let hash=2166136261;for(let a of C)for(let r of a)hash=Math.imul(hash^r,16777619)>>>0;ck(hash===[1802515415,2953556593][seed-369],"fingerprint");
  let seeds=prev.find(x=>x.seed===seed).cores,all=C.map((_,j)=>j),carriers=ret.find(x=>x.seed===seed).closure.queue.map(x=>x.P),initial=[...new Set(carriers.flat())],states=[],index=0;
  for(let a of prior.find(x=>x.seed===seed).attempts){let P=carriers[a.i].slice(),B=new Set(initial);for(let h of a.trail){if(h.status==="UNKNOWN")states.push({index,pins:P.slice(),bank:[...B]});for(let x of h.actions){if(x.kind==="release")P=P.filter(j=>j!==x.j);else B.add(x.j)}index++}}
  let solver=S.mixedSession(n,C,limit),src=D.demandSource(n,C,seeds,solver.pay),T={seed,fingerprint:hash,queries:0,core:0,witness:0,unknown:0,projections:0,potential:0,strict:0,pullWork:0,closureWork:0,details:[]};
  for(let st of states){let z=K.compose(src,solver,st.pins,st.bank,Math.min(queryCap,solver.left));T.queries++;T[z.status.toLowerCase()]++;let q=z.pull;T.projections+=q.projections;T.potential+=q.potential;T.strict+=Number(q.baseSupport!==null&&q.finalSupport!==null&&q.finalSupport<q.baseSupport||q.baseStatus==="OPEN"&&z.status==="CORE"&&q.projections>0);T.pullWork+=q.work;T.closureWork+=q.closureWork;ck(K.verify(src,seeds,{proof:q.proof}),"projection independent");
   if(z.status==="CORE"){ck(z.plus.every(j=>st.pins.includes(j))&&z.minus.every(j=>!st.bank.includes(j)),"scope");}
   if(z.status==="WITNESS"){let a=Array(n).fill(0);for(let j of z.chosen)for(let r of C[j])a[r]++;ck(a.every(v=>v===1)&&st.pins.every(j=>z.chosen.includes(j))&&z.chosen.every(j=>st.bank.includes(j)),"original witness")}
   T.details.push({index:st.index,...z})
  }T.stats=solver.stats();results.push(T)
 }return results
}
function actual(){const G=require('./check_pnp_bidi_partition_synthesis_20261214.js'),ret=require('./receipts/pnp_collective_retained_escape_20261214.json').results,prior=require('./receipts/pnp_bidi_signed_original_core_20261214.json').results,prev=require('./receipts/pnp_bidi_signed_core_reproof_20261214.json').results,sources=[];G.wideCampaign({},0,(n,C,_,o)=>{if(n===192&&C.length===576&&o.seed<=370)sources.push({n,C,seed:o.seed});return {}});return actualReplay(sources,ret,prior,prev,{pull,verify,compose})}
module.exports={pull,verify,compose,campaign,actualReplay,actual};if(require.main===module)console.log(JSON.stringify(process.argv.includes('--actual')?actual():campaign({pull,verify,compose})));
