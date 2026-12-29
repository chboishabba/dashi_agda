// Johl Brown / DASHI, ChatGPT-assisted. Classical max-flow/min-cut; exact original phase-cut donor #1548 a4905722. Generator copied from check_pnp_bidi_partition_synthesis_20261214.js wideCampaign, only incidence returned; retained origins from committed receipt. No planted witness access.
function source(){
 let seed=3102084036,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 for(let n of [24,48,96,192])for(let d of [6,9])for(let t=0;t<4;t++){let C=[],keys=new Set;for(let phase=0;phase<d;phase++){let block=null;for(let trial=0;trial<1000&&!block;trial++){let a=Array.from({length:n},(_,i)=>i);for(let i=n-1;i>0;i--){let j=rnd(i+1);[a[i],a[j]]=[a[j],a[i]]}let b=[];for(let i=0;i<n;i+=3)b.push(a.slice(i,i+3).sort((u,v)=>u-v));if(b.every(s=>!keys.has(s.join(","))))block=b}if(!block)throw Error("source");for(let s of block){keys.add(s.join(","));C.push(s)}}for(let i=C.length-1;i>0;i--){let j=rnd(i+1);[C[i],C[j]]=[C[j],C[i]]}if(n===192&&d===9&&t===1)return C}
}
function suite(L,R){
 const ok=(b,m)=>{if(!b)throw Error(m)};
 function chart(C,n,L,R){R=R.filter(j=>!L.includes(j));let O=[...L,...R],g0=O.length,g1=g0+1,l=Array(n).fill(g0),h=Array(n).fill(g1);L.forEach((j,i)=>C[j].forEach(r=>{ok(l[r]===g0,"left disjoint");l[r]=i}));R.forEach((j,i)=>C[j].forEach(r=>{ok(h[r]===g1,"right disjoint");h[r]=L.length+i}));return {l,h,g0,g1,O,ext:C.map((_,i)=>i).filter(i=>!O.includes(i))}}
 function cut(C,n,Z,Y,A,w){
   let {l,h,g0,g1}=Z,N=g1+1,INF=1+w.reduce((a,b)=>a+b,0),G=Array.from({length:N},()=>[]),paid=new Set(Y.flatMap(j=>C[j])),available=new Set(A.flatMap(j=>C[j]));
   function edge(u,v,c){if(u===v)return;let a={v,c,rev:G[v].length,orig:c};G[u].push(a);G[v].push({v:u,c:0,rev:G[u].length-1,orig:0})}
   for(let r=0;r<n;r++){edge(l[r],h[r],INF);edge(h[r],l[r],w[r]);if(paid.has(r)){edge(l[r],g0,INF);edge(g1,h[r],INF)}else if(!available.has(r))edge(h[r],l[r],INF)}
   let f=0,seen;for(;;){let q=[g1],p=Array(N).fill(null);p[g1]=[-1,-1];for(let k=0;k<q.length;k++){let u=q[k];G[u].forEach((e,i)=>{if(e.c>0&&p[e.v]===null){p[e.v]=[u,i];q.push(e.v)}})}if(p[g0]===null){seen=new Set(q);break}let d=Infinity;for(let v=g0;v!==g1;){let[u,i]=p[v];d=Math.min(d,G[u][i].c);v=u}for(let v=g0;v!==g1;){let[u,i]=p[v],e=G[u][i];e.c-=d;G[v][e.rev].c+=d;v=u}f+=d}
   let cap=0;for(let u of seen)for(let e of G[u])if(!seen.has(e.v))cap+=e.orig;ok(cap===f,"flow cut dual");
   if(f>=INF)return {value:Infinity};let rows=[];for(let r=0;r<n;r++){let a=Number(seen.has(l[r])),b=Number(seen.has(h[r]));ok(a<=b,"implication");if(paid.has(r))ok(b-a===1,"paid");else if(!available.has(r))ok(a===b,"unavailable");if(b-a)rows.push(r)}
   ok(rows.reduce((s,r)=>s+w[r],0)===f,"row cost");return {value:f,rows}
 }
 let seed=8269,rng=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 let cases=0,assignments=0,full=0,strict=0;for(let k=0;k<500;k++){
   let n=3+3*rng(3),C=Array.from({length:3+rng(10)},()=>{let a=[];while(a.length<3){let x=rng(n);if(!a.includes(x))a.push(x)}return a});
   function packing(){let a=[],seen=new Set;C.forEach((c,j)=>{if(rng(2)&&c.every(r=>!seen.has(r))){a.push(j);c.forEach(r=>seen.add(r))}});return a}
   let Z=chart(C,n,packing(),packing()),Y=[],A=Z.ext.filter(()=>rng(2)),w=Array.from({length:n},()=>rng(5)),z=cut(C,n,Z,Y,A,w),best=Infinity;
   for(let s=0;s<(1<<Z.O.length);s++){assignments++;let p=i=>i===Z.g1?1:i===Z.g0?0:(s>>i)&1,val=0,valid=true;for(let r=0;r<n;r++){let e=p(Z.h[r])-p(Z.l[r]);if(e<0||e&&!A.some(j=>C[j].includes(r))){valid=false;break}val+=e*w[r]}if(valid)best=Math.min(best,val)}
   ok(best===z.value,"exhaustive phase optimum");cases++;
   // Full original cover oracle: each exterior column costs its original row sum.
   let B=Z.O.concat(A),target=Infinity;for(let s=0;s<(1<<B.length);s++){let x=Array(n).fill(0),val=0;B.forEach((j,i)=>{if(s>>i&1){C[j].forEach(r=>x[r]++);if(A.includes(j))val+=C[j].reduce((a,r)=>a+w[r],0)}});if(x.every(v=>v===1))target=Math.min(target,val)}
   ok(z.value<=target,"valid lower bound");if(Number.isFinite(target)){full++;if(z.value<target)strict++}
 }
 let C=source(),fingerprint=2166136261;for(let c of C)for(let r of c)fingerprint=Math.imul(fingerprint^r,16777619)>>>0;ok(fingerprint===2953556593&&C.length===576,"source fingerprint");
 let Z=chart(C,192,L,R),w=Array(192).fill(1),root=cut(C,192,Z,[],Z.ext,w),hist={},impossible=0,eligible=[];for(let j of Z.ext){let A=Z.ext.filter(k=>k!==j&&C[k].every(r=>!C[j].includes(r))),z=cut(C,192,Z,[j],A,w);if(!Number.isFinite(z.value))impossible++;else {hist[z.value]=(hist[z.value]||0)+1;if(z.value<=9)eligible.push([j,z.value])}}
 let counts=[0,0,0,0],witness=null,checks=0;
// Independent exact completion replay: all unpaid rows force reverse implication.
function complete(Y){let paid=new Set(Y.flatMap(j=>C[j])),G=Array.from({length:Z.g1+1},()=>[]);for(let r=0;r<192;r++){let l=Z.l[r],h=Z.h[r];G[l].push(h);if(paid.has(r)){G[l].push(Z.g0);G[Z.g1].push(h)}else G[h].push(l)}let q=[Z.g1],seen=new Set(q);for(let i=0;i<q.length;i++)for(let v of G[q[i]])if(!seen.has(v)){seen.add(v);q.push(v)}if(seen.has(Z.g0))return false;let W=Y.concat(Z.O.filter((j,i)=>seen.has(i)===(i<L.length))),x=Array(192).fill(0);W.forEach(j=>C[j].forEach(r=>x[r]++));ok(x.every(v=>v===1),"original completion");witness=W;return true}
function rec(start,Y,paid,k){if(Y.length===k){counts[k]++;return complete(Y)}for(let i=start;i<eligible.length;i++){let [j,lb]=eligible[i];if(lb>3*k||C[j].some(r=>paid.has(r)))continue;checks++;let p=new Set([...paid,...C[j]]);if(rec(i+1,[...Y,j],p,k))return true}return false}
for(let k=1;k<=3;k++)if(rec(0,[],new Set(),k))break;
return {counts,checks,witness,cases,assignments,full,strict,actual:{fingerprint,origin:Z.O.length,exterior:Z.ext.length,minRows:root.value,rootRows:root.rows,conditionedHistogram:hist,impossible,eligible}}
}
console.log(JSON.stringify(suite([2,18,20,30,41,49,56,68,74,90,93,96,112,143,146,148,159,199,209,219,221,228,232,235,239,240,249,254,255,264,268,270,290,316,341,358,360,368,374,384,387,402,406,423,443,455,459,460,467,470,473,496,497,522,530,543,546,549,556,557,563,568,571],[8,50,66,69,78,85,95,99,124,128,139,153,157,159,169,173,204,208,232,236,254,270,278,283,288,290,296,305,309,312,316,319,328,329,334,335,347,385,397,398,409,411,416,420,422,428,442,447,448,451,461,473,480,481,491,496,502,552,559,563,564,566,567]),null,2));
