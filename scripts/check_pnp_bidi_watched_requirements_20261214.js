'use strict';
// Johl Brown / DASHI; ChatGPT-assisted. Persistent positive-demand watches.
// Classical watched-literal propagation (Moskewicz et al., Chaff, DAC 2001,
// DOI 10.1145/378239.379017), adapted to source-global positive clauses and
// original conflict-discharge certificates. No uniform C1 assertion.
const ck=(v,s)=>{if(!v)throw Error(s)},bit=j=>1n<<BigInt(j),idx=x=>x.toString(2).length-1;
function ids(x){let a=[];for(;x;x&=x-1n)a.push(idx(x&-x));return a}
function pop(x,lim=Infinity){let n=0;for(;x&&n<lim;x&=x-1n)n++;return n}
function geometry(n,C){
 let post=Array(n).fill(0n),mask=C.map((a,j)=>a.reduce((v,r)=>{post[r]|=bit(j);return v|bit(r)},0n)),conf=C.map(a=>a.reduce((v,r)=>v|post[r],0n));
 let cols=a=>a.reduce((v,j)=>v|bit(j),0n);
 function carrier(st){let X=cols(st.pins),B=cols(st.bank),F=0n,U=bit(n)-1n;ck(!(X&~B),"pins in bank");for(let j of st.pins){ck((mask[j]&U)===mask[j],"disjoint pins");U^=mask[j];F|=conf[j]}return {X,B,U,A:B&~F,V:X|(B&~F),F}}
 return {n,m:C.length,C,post,mask,conf,cols,carrier}
}
function pivot(G,E,branches,lookup){
 let out=E,seen=0n;for(let b of branches){let j=b.j,h=bit(j),d=lookup(b.ref);ck(typeof d==="bigint"&&(E&h)&&(out&h)&&!(seen&h)&&!(d&h),"invalid pivot");seen|=h;out=(out&~h)|(d&~G.conf[j])}return out
}
function run(G,P,st,cap=6000000,opt={}){
 const {X,A,U,V}=G.carrier(st),D=new Map(),proof=[],known=new Map(),watch=Array.from({length:G.m},()=>new Set()),slots=new Map(),learned=new Set(),stop=Symbol(),T={work:0,nodes:0,rowScans:0,watchVisits:0,watchMoves:0,watchHits:0,watchLearned:0,watchDropped:0,setupChecks:0,setupWidthChecks:0,setupSortComparisons:0,rootWatches:0,branches:0,proofNodes:0,pivots:0,backjumps:0,collectiveScans:0,collectivePivots:0,maxDepth:0};
 const lookup=r=>D.has(r)?D.get(r):P.D.get(r);
 function pay(n=1){if(n>cap-T.work)throw stop;T.work+=n}
 function choose(d){return idx(d&-d)}
 function install(z,v,learn=false){
  if(slots.has(z.ref)||!(z.e&v))return;
  if(learn&&learned.size>=(opt.learnLimit??10000)){T.watchDropped++;return}
  pay();let j=choose(z.e&v);watch[j].add(z.ref);slots.set(z.ref,j);if(learn){learned.add(z.ref);T.watchLearned++}
 }
 // At entry, inherited watched clauses have a live payment at parentV.
 // Backtracking enlarges V, so moves made in a child need not be undone.
 // Newly learned clauses are installed only at a parent with a live payment.
 function checkWatches(parentV,v){
  for(let j of ids(parentV&~v)){
   for(let r of watch[j]){
    pay();T.watchVisits++;let e=lookup(r),d=e&v;
    if(!d){T.watchHits++;return {e,ref:r}}
    let h=choose(d);ck(h!==j,"watch move");watch[j].delete(r);watch[h].add(r);slots.set(r,h);T.watchMoves++;
   }
  }
  return null
 }
 function learn(base,branches,e){
  pay(1+branches.length);if(known.has(e))return {e,ref:known.get(e)};
  let ref="w:"+proof.length;ck(pivot(G,lookup(base),branches,lookup)===e,"proof discharge");
  D.set(ref,e);known.set(e,ref);proof.push({ref,base,branches});T.proofNodes++;T.pivots+=branches.length;return {e,ref}
 }
 let extra=[];
 function go(q,a,x,parentV,depth){
  if(T.nodes>=(opt.nodeLimit??Infinity))throw stop;
  pay();T.nodes++;T.maxDepth=Math.max(T.maxDepth,depth);
  let v=a|x,hit=checkWatches(parentV,v);if(hit)return hit;
  if(!q)return {chosen:[]};
  let best=0n,sz=Infinity,base=null,collective=false;
  for(let rows=q;rows;rows&=rows-1n){pay();T.rowScans++;let r=idx(rows&-rows),e=G.post[r],d=e&a;if(!d)return {e,ref:"row:"+r};let k=pop(d,sz);if(k<sz){sz=k;best=d;base="row:"+r;if(k===1)break}}
  if(sz>1)for(let z of extra){pay();T.collectiveScans++;if(z.e&x)continue;let d=z.e&a;if(!d)return z;let k=pop(d,sz);if(k<sz){sz=k;best=d;base=z.ref;collective=true;if(k===1)break}}
  if(collective)T.collectivePivots++;
  let E=lookup(base)&~best,branches=[],order=ids(best).map(j=>{pay();return {j,score:pop(G.conf[j]&a)}});
  order.sort((a,b)=>a.score-b.score||a.j-b.j);if(opt.reverse)order.reverse();
  for(let {j} of order){pay();T.branches++;let z=go(q&~G.mask[j],a&~G.conf[j],x|bit(j),v,depth+1);
   if(z.chosen)return {chosen:[j,...z.chosen]};
   ck(!(z.e&(x|bit(j)|(a&~G.conf[j]))),"child scope");
   if(!(z.e&v)){T.backjumps++;return z}
   install(z,v,true);branches.push({j,ref:z.ref});E|=z.e&~G.conf[j]
  }
  let z=learn(base,branches,E);ck(!(z.e&v),"parent scope");return z
 }
 function extract(ref){let seen=new Set(),todo=[ref];while(todo.length){let r=todo.pop();if(!r.startsWith("w:")||seen.has(r))continue;seen.add(r);let a=proof[Number(r.slice(2))];todo.push(a.base,...a.branches.map(b=>b.ref))}return proof.filter(a=>seen.has(a.ref))}
 let out;
 try{
  let candidates=new Map(),root=null;for(let z of P.unique){pay();T.setupChecks++;if(z.e&X)continue;let d=z.e&A;if(!d){root=z;break}let w=pop(d,(opt.width??8)+1);T.setupWidthChecks+=w;if(w>(opt.width??8))continue;let old=candidates.get(d);if(!old||pop(z.e)<pop(old.e))candidates.set(d,{...z,d,w})}
  if(!root){
   let order=[...candidates.values()].sort((a,b)=>{T.setupSortComparisons++;return a.w-b.w||pop(a.e)-pop(b.e)});
   for(let z of order.slice(0,opt.watchLimit??1024))install(z,V);
   T.rootWatches=slots.size;let rows=G.post.filter(e=>!(e&X)).map(e=>e&A);
   for(let z of order){if(extra.length>=(opt.extraLimit??48))break;if(!rows.some(d=>!(d&~z.d))&&!extra.some(h=>!(h.d&~z.d)))extra.push(z)}
   root=go(U,A,X,V,0)
  }
  if(root.chosen){let chosen=st.pins.concat(root.chosen);out={status:"WITNESS",chosen}}
  else {ck(!(root.e&V),"root scope");out={status:"CORE",ref:root.ref,exterior:ids(root.e),proof:extract(root.ref),compatibleAdmissions:ids(root.e&~G.carrier(st).F)}}
 }catch(e){if(e!==stop)throw e;out={status:"UNKNOWN"}}
 if(opt.retainCompleted)out.completed=proof.slice();
 T.generatedProofBytes=JSON.stringify(proof).length;T.retainedProofBytes=JSON.stringify(out.proof??[]).length;T.watchSlots=slots.size;
 return {...out,T}
}
function verify(G,P,st,z){
 if(z.status==="UNKNOWN")return true;
 if(z.status==="WITNESS"){let a=Array(G.n).fill(0);if(!st.pins.every(j=>z.chosen.includes(j))||new Set(z.chosen).size!==z.chosen.length)return false;for(let j of z.chosen){if(!st.bank.includes(j)||!G.C[j])return false;for(let r of G.C[j])a[r]++}return a.every(v=>v===1)}
 let D=new Map(),lookup=r=>{if(D.has(r))return D.get(r);let e=P.D.get(r);ck(typeof e==="bigint","missing ref");return new Set(ids(e))},T={incidenceChecks:0,references:0};
 for(let a of z.proof){let base=lookup(a.base),E=new Set(base),seen=new Set;ck(!D.has(a.ref)&&!P.D.has(a.ref),"duplicate proof");T.references++;
  for(let b of a.branches){let j=b.j,H=lookup(b.ref);T.references++;ck(base.has(j)&&E.has(j)&&!seen.has(j)&&!H.has(j),"pivot");seen.add(j);E.delete(j);for(let h of H){T.incidenceChecks++;if(!G.C[h].some(r=>G.C[j].includes(r)))E.add(h)}}D.set(a.ref,E)}
 let E=lookup(z.ref),V=G.carrier(st).V;ck(E.size===z.exterior.length&&new Set(z.exterior).size===E.size&&z.exterior.every(j=>E.has(j))&&[...E].every(j=>!(V&bit(j))),"root refusal");return T
}
function base(G){let D=new Map(G.post.map((e,i)=>["row:"+i,e]));return {D,unique:[...D].map(([ref,e])=>({ref,e}))}}
function add(G,P,ref,base,branches){let e=pivot(G,P.D.get(base),branches,r=>P.D.get(r));P.D.set(ref,e);return e}
function importPack(G,P,path,pack){for(let i=0;i<pack.nodes.length;i++){let a=pack.nodes[i],branches=[];for(let k=1;k<a.length;k+=2)branches.push({j:a[k],ref:path+":"+a[k+1]});add(G,P,path+":"+i,"row:"+a[0],branches)}}
function importChunks(G,P,z,rows){let c=z.compact,decode=r=>r<0?c.external[-1-r]:"query:"+z.index+":new:"+rows[r][0];for(let a of rows){let bs=[];for(let k=2;k<a.length;k+=2)bs.push({j:a[k],ref:decode(a[k+1])});add(G,P,"query:"+z.index+":new:"+a[0],decode(a[1]),bs)}}
function decodeVarint(c){let rows=[],cursor=0,last=-1;function read(){let x=0,f=1;while(cursor<c.data.length){let d=c.alphabet.indexOf(c.data[cursor++]);ck(d>=0,"alphabet");x+=(d%32)*f;if(d<32)return x;f*=32;ck(Number.isSafeInteger(f),"varint overflow")}throw Error("truncated")}function dec(r,i){if(r%2){let e=c.external[(r-1)/2];ck(typeof e==="string","external ref");return e}let j=i-r/2;ck(j>=0&&j<i,"local ref");return rows[j].ref}for(let i=0;i<c.count;i++){last+=read();let ref="new:"+last,base=dec(read(),i),n=read(),branches=[];for(let j=0;j<n;j++)branches.push({j:read(),ref:dec(read(),i)});rows.push({ref,base,branches})}ck(cursor===c.data.length,"trailing");return rows}
function importVarint(G,P,z,prefix){let rows=decodeVarint(z.compact),rn=r=>r.startsWith("new:")?prefix+r:r;for(let a of rows)add(G,P,rn(a.ref),rn(a.base),a.branches.map(b=>({j:b.j,ref:rn(b.ref)})))}
function dedup(P){let s=new Set;P.unique=[];for(let [ref,e] of P.D){if(!s.has(e)){s.add(e);P.unique.push({ref,e})}}}
function statesFor(seed,ret,prior){let carriers=ret.find(x=>x.seed===seed).closure.queue.map(x=>x.P),initial=[...new Set(carriers.flat())],states=[],index=0;for(let a of prior.find(x=>x.seed===seed).attempts){let P=carriers[a.i].slice(),B=new Set(initial);for(let h of a.trail){if(h.status==="UNKNOWN")states.push({index,pins:P.slice(),bank:[...B]});for(let x of h.actions){if(x.kind==="release")P=P.filter(j=>j!==x.j);else B.add(x.j)}index++}}return states}
function controls(){let seed=172369,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,queries:0,subsets:0,cores:0,witnesses:0,cutoffs:0,watchHits:0,watchMoves:0,learned:0};
 for(let t=0;t<240;t++){let n=3*(2+rnd(3)),C=[];for(let j=0;j<6+rnd(8);j++){let a=new Set;while(a.size<3)a.add(rnd(n));C.push([...a])}if(t%2===0)for(let r=0;r<n;r+=3)C.push([r,r+1,r+2]);let G=geometry(n,C),P=base(G),Y=[];
 for(let x=0;x<2**C.length;x++){T.subsets++;let a=Array(n).fill(0);for(let j=0;j<C.length;j++)if(x>>j&1)for(let r of C[j])a[r]++;if(a.every(v=>v===1))Y.push(x)}
 for(let k=0;k<5;k++){let bank=C.map((_,j)=>j).filter(()=>rnd(4)!==0),pins=[],rs=new Set;for(let j of bank)if(rnd(6)===0&&C[j].every(r=>!rs.has(r))){pins.push(j);C[j].forEach(r=>rs.add(r))}let st={bank,pins},ys=Y.filter(x=>pins.every(j=>x>>j&1)&&C.every((_,j)=>!(x>>j&1)||bank.includes(j))),z=run(G,P,st,100000,{watchLimit:128,extraLimit:16});ck(z.status!=="UNKNOWN"&&(z.status==="WITNESS")===!!ys.length,"oracle");ck(verify(G,P,st,z),"verify");T[z.status==="CORE"?"cores":"witnesses"]++;T.queries++;T.watchHits+=z.T.watchHits;T.watchMoves+=z.T.watchMoves;T.learned+=z.T.watchLearned;
 if(z.status==="CORE"){ck(Y.every(x=>z.exterior.some(j=>x>>j&1)),"source global");let rn=r=>r.startsWith("w:")?"test:"+k+":"+r:r;for(let a of z.proof)add(G,P,rn(a.ref),rn(a.base),a.branches.map(b=>({j:b.j,ref:rn(b.ref)})));dedup(P)}
 let zero=run(G,P,st,0);ck(zero.status==="UNKNOWN"&&zero.T.work===0,"zero cap");T.cutoffs++
 }T.sources++}return T}
module.exports={geometry,run,verify,base,add,importPack,importChunks,decodeVarint,importVarint,dedup,statesFor,controls};
if(require.main===module)console.log(JSON.stringify(controls()));
