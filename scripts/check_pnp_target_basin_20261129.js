// Section57 target-conditioned reachability receiver; reuse Section48 compiler.
function basinCampaign(K,kernelOnly){
"use strict";
const ck=(x,m="check")=>{if(!x)throw Error(m)},seq=n=>Array.from({length:n},(_,i)=>i),bit=i=>1n<<BigInt(i),I=i=>["i",i],G=i=>["g",i],p=K.parity;
class Refused extends Error{}
class Budget{constructor(cap){this.cap=cap;this.left=cap}pay(x=1){if(!Number.isSafeInteger(x)||x<0||x>this.left)throw new Refused();this.left-=x}}
function rowTimes(r,M,B){let z=0n;while(r){let v=r&-r,i=v.toString(2).length-1;B.pay(1+M.length);z^=M[i];r^=v}return z}
function reducer(B){let P=new Map();function reduce(x){while(x){B.pay(1+x.toString(2).length);let k=x.toString(2).length;if(!P.has(k))break;x^=P.get(k)}return x}return {reduce,add(x){x=reduce(x);if(!x)return false;P.set(x.toString(2).length,x);return true}}}
function replaySource(n,A,O,R,B){
 function add(a,b){let c=new Set(a);for(let m of b){B.pay();if(c.has(m))c.delete(m);else c.add(m)}return c}
 function mul(a,b){let c=new Set();for(let x of a)for(let y of b){B.pay();let m=x|y;if(c.has(m))c.delete(m);else c.add(m)}return c}
 const one=new Set([0n]),zero=new Set(),same=(a,b)=>a.size===b.size&&[...a].every(x=>b.has(x));
 function interpret(C){let v=[];let read=w=>w[0]==="i"?new Set([bit(w[1])]):v[w[1]];for(let [op,args] of C.gates){B.pay();let a=op==="const"?null:read(args[0]),b=args.length>1?read(args[1]):null;v.push(op==="const"?(args[0]?one:zero):op==="not"?add(one,a):op==="xor"?add(a,b):op==="and"?mul(a,b):add(add(a,b),mul(a,b)))}return C.out.map(read)}
 function lin(r){let z=new Set();for(let i=0;i<R.rows.length;i++){B.pay();if(r&bit(i))z=add(z,R.rows[i])}return z}
 function pull(P,T){let z=new Set();for(let m of P){let a=one;while(m){let b=m&-m,i=b.toString(2).length-1;B.pay();a=mul(a,T[i]);m^=b}z=add(z,a)}return z}
 ck(O.out.length===1&&same(interpret(O)[0],lin(R.obsCoords[0])),"target source");
 for(let [j,C] of A.entries()){let T=interpret(C);for(let i=0;i<R.rows.length;i++)ck(same(pull(R.rows[i],T),lin(R.coords[j][i])),"transition source")}
}
function compile(n,A,O,limits){
 let R=K.compiler(n,A,O,limits);if(R.status!=="EXACT")return {status:"UNKNOWN",stage:"pullback",reason:R.reason,work:R.stats.work};
 let B=new Budget(limits.work-R.stats.work),words=[],basis=reducer(B);
 try{
 replaySource(n,A,O,R,B);
 function add(r,w){if(basis.add(r))words.push({r,w})}
 add(R.obsCoords[0],[]);
 for(let i=0;i<words.length;i++)for(let a=0;a<A.length;a++)add(rowTimes(words[i].r,R.coords[a],B),[a,...words[i].w]);
 let V=reducer(B),last=-1;for(let {r,w} of words){ck(w.length>=last,"layer");last=w.length;let z=R.obsCoords[0];for(let a of w.slice().reverse())z=rowTimes(z,R.coords[a],B);ck(z===r&&V.add(r),"basis word")}
 ck(V.reduce(R.obsCoords[0])===0n,"target in span");for(let {r} of words)for(let M of R.coords)ck(V.reduce(rowTimes(r,M,B))===0n,"closed span");
 // Prefix spans certify the shortest-word assertion, not just final closure.
 let layer=reducer(B),j=0,prior=[];
 while(j<words.length){let d=words[j].w.length,next=[];while(j<words.length&&words[j].w.length===d){let z=words[j++];ck(layer.add(z.r));next.push(z)}
 if(d===0)ck(layer.reduce(R.obsCoords[0])===0n);
 for(let z of prior)for(let M of R.coords)ck(layer.reduce(rowTimes(z.r,M,B))===0n,"prefix span");
 prior=next;
 }
 let identity=JSON.stringify([A,O]);B.pay(identity.length);
 return {status:"EXACT",R,words,rank:words.length,identity,work:limits.work-B.left};
 }catch(e){if(e instanceof Refused)return {status:"UNKNOWN",stage:"basin_replay",work:limits.work-B.left};throw e}
}
function query(C,A,O,x,horizon,allowance,authorized,cap=1000000){
 if(C.status!=="EXACT")return {status:"UNKNOWN",stage:C.stage};
 let B=new Budget(cap);try{
 let identity=JSON.stringify([A,O]);B.pay(identity.length);ck(identity===C.identity,"changed source");let R=C.R;B.pay(1+R.rows.reduce((s,r)=>s+r.size,0));let q=K.pack(R.rows,x),hit=null;
 for(let z of C.words){B.pay(1+C.rank);if(p(z.r&q)){hit=z;break}}
 if(!hit)return {status:"UNREACHABLE",rank:C.rank,discoveryWork:cap-B.left};
 let t=hit.w.length,y=x;for(let a of hit.w){B.pay(1+A[a].gates.length+A[a].out.length);y=K.actual(A[a],y)}B.pay(1+O.gates.length+O.out.length);ck(K.actual(O,y)===1n,"original endpoint");
 return {status:"REACHABLE",time:t,word:hit.w,endpoint:String(y),withinHorizon:horizon===null||t<=horizon,admission:t>allowance?"OVER_BUDGET":horizon!==null&&t>horizon?"OUTSIDE_HORIZON":authorized?"ADMITTED":"AWAIT_AUTHORIZATION",discoveryWork:cap-B.left};
 }catch(e){if(e instanceof Refused)return {status:"UNKNOWN",stage:"query",discoveryWork:cap-B.left};throw e}
}
function affine(n,rows){let gates=[],emit=(op,args)=>{let i=gates.length;gates.push([op,args]);return G(i)},out=rows.map(([r,b])=>{let w=emit("const",[b]);for(let i=0;i<n;i++)if(r&bit(i))w=emit("xor",[w,I(i)]);return w});return {gates,out}}
function obs(n,terms){let gates=[],emit=(op,args)=>{let i=gates.length;gates.push([op,args]);return G(i)},w=emit("const",[0]);for(let m of terms){let v=emit("const",[1]);for(let i=0;i<n;i++)if(m&bit(i))v=emit("and",[v,I(i)]);w=emit("xor",[w,v])}return {gates,out:[w]}}
function brute(A,O,x){let seen=new Set([x]),Q=[[x,0]];for(let i=0;i<Q.length;i++){let [y,d]=Q[i];if(K.actual(O,y))return d;for(let a of A){let z=K.actual(a,y);if(!seen.has(z)){seen.add(z);Q.push([z,d+1])}}}return null}
function parameters(C,A,O,u,V,n,cap){
 if(C.status!=="EXACT")return {status:"UNKNOWN",stage:C.stage};
 let B=new Budget(cap);try{
 let identity=JSON.stringify([A,O]);B.pay(identity.length);ck(identity===C.identity,"changed source");
 ck(u>=0n&&u<bit(n)&&V.every(v=>v>=0n&&v<bit(n)),"affine chart");
 function add(a,b){let c=new Set(a);for(let m of b){B.pay();if(c.has(m))c.delete(m);else c.add(m)}return c}
 function mul(a,b){let c=new Set();for(let x of a)for(let y of b){B.pay();let m=x|y;if(c.has(m))c.delete(m);else c.add(m)}return c}
 let subs=seq(n).map(i=>{let P=new Set();if(u&bit(i))P.add(0n);for(let j=0;j<V.length;j++){B.pay();if(V[j]&bit(i))P.add(bit(j))}return P});
 let rows=C.R.rows.map(P=>{let q=new Set();for(let m of P){let a=new Set([0n]);while(m){let z=m&-m;m^=z;a=mul(a,subs[z.toString(2).length-1])}q=add(q,a)}return q});
 let conditions=C.words.map(({r,w})=>{let Q=new Set();while(r){let z=r&-r;r^=z;Q=add(Q,rows[z.toString(2).length-1])}return {word:w,terms:[...Q].map(String)}});
 let first=conditions.findIndex(z=>z.terms.length);
 if(first<0)return {status:"EMPTY",conditions,work:cap-B.left};
 let weight=x=>{let k=0;while(x){x&=x-1n;k++}return k};
 let theta=conditions[first].terms.map(BigInt).reduce((a,b)=>weight(a)<=weight(b)?a:b),x=u;
 for(let j=0;j<V.length;j++){B.pay();if(theta&bit(j))x^=V[j]}
 let q=query(C,A,O,x,null,0,false,B.left);B.pay(q.discoveryWork||0);if(q.status==="UNKNOWN")throw new Refused();
 ck(q.status==="REACHABLE"&&q.time===conditions[first].word.length,"earliest parameter witness");
 return {status:"INHABITED",conditions,theta:String(theta),state:String(x),time:q.time,work:cap-B.left};
 }catch(e){if(e instanceof Refused)return {status:"UNKNOWN",stage:"parameters",work:cap-B.left};throw e}
}
if(kernelOnly)return {compile,query,parameters};
let seed=5701,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n},S={systems:0,states:0,reachable:0,unreachable:0,horizons:0,governance:0,large:[],refusals:0,parameterFamilies:0,parameterPoints:0,parameterEmpty:0};
const lim={rank:512,terms:4096,work:30000000};
for(let i=0;i<96;i++){let n=2+rnd(6),A=seq(1+rnd(3)).map(()=>affine(n,seq(n).map(()=>[BigInt(rnd(1<<n)),rnd(2)]))),O=obs(n,seq(1+rnd(5)).map(()=>bit(rnd(n))|bit(rnd(n))));let C=compile(n,A,O,lim);ck(C.status==="EXACT");S.systems++;
for(let x of seq(1<<n).map(BigInt)){let d=brute(A,O,x),h=rnd(8),q=query(C,A,O,x,h,h,false);ck(q.status===(d===null?"UNREACHABLE":"REACHABLE"),"status");if(d!==null){ck(q.time===d&&d<C.rank&&q.withinHorizon===(d<=h),"earliest");ck(q.admission===(d>h?"OVER_BUDGET":"AWAIT_AUTHORIZATION"),"governance");S.reachable++;S.horizons++;S.governance++}else S.unreachable++;S.states++}
let u=BigInt(rnd(1<<n)),V=seq(rnd(n+1)).map(()=>BigInt(rnd(1<<n))),P=parameters(C,A,O,u,V,n,30000000);ck(P.status!=="UNKNOWN");let best=null;
for(let a of seq(1<<V.length).map(BigInt)){let x=u;for(let j=0;j<V.length;j++)if(a&bit(j))x^=V[j];let d=brute(A,O,x),hits=P.conditions.filter(c=>c.terms.reduce((v,m)=>v^Number((a&BigInt(m))===BigInt(m)),0));ck((hits.length?hits[0].word.length:null)===d,"parameter exact");if(d!==null&&(best===null||d<best))best=d;S.parameterPoints++}
ck(P.status===(best===null?"EMPTY":"INHABITED")&&(best===null||P.time===best),"parameter earliest");S.parameterFamilies++;if(best===null)S.parameterEmpty++;
}
for(let n of [32,64,128,256]){
 let A=[{gates:[["const",[0]]],out:[G(0),...seq(n-1).map(I)]}],O={gates:[],out:[I(n-1)]},C=compile(n,A,O,{rank:512,terms:4096,work:200000000});ck(C.status==="EXACT","shift "+n);let q=query(C,A,O,1n,null,n-2,false,2000000);ck(q.time===n-1&&q.admission==="OVER_BUDGET");let u=query(C,A,O,0n,null,n,true);ck(u.status==="UNREACHABLE");let v=query(C,A,O,1n,n-1,n-1,true,2000000);ck(v.admission==="ADMITTED");S.large.push({n,rank:C.rank,firstHit:q.time,work:C.work,queryWork:q.discoveryWork,explicitStates:"2^"+n})}
 let n=12,gates=[],emit=(op,args)=>{let i=gates.length;gates.push([op,args]);return G(i)},carry=emit("const",[1]),out=[];
 for(let i=0;i<n;i++){out.push(emit("xor",[I(i),carry]));carry=emit("and",[I(i),carry])}
 let A=[{gates,out}],O=obs(n,[(1n<<BigInt(n))-1n]),C=compile(n,A,O,{rank:64,terms:1024,work:2000000});ck(C.status==="UNKNOWN");ck(brute(A,O,0n)===(1<<n)-1);S.refusals++;S.counter={n,knownFirstHit:(1<<n)-1,refusal:C};
 let small=compile(2,[affine(2,[[1n,0],[2n,0]])],obs(2,[1n]),lim);ck(query(small,[],{},1n,null,0,false,0).status==="UNKNOWN");S.refusals++;
 return {status:"PASS",stats:S,scope:"total deterministic actions, existential action words, scalar Boolean target, exact source replay; modeled work only"}
}
if(require.main===module)console.log(JSON.stringify(basinCampaign(require('./check_pnp_sparse_future_pullback_20261129.js')),null,2));
module.exports=basinCampaign(require("./check_pnp_sparse_future_pullback_20261129.js"),true);
