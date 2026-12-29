// Section99: finite code-prefix witness selection and tail-size preserving fixed-candidate gain.
function tailCampaign(M){
 const ck=(v,m)=>{if(!v)throw Error(m||"tail")},seq=n=>Array.from({length:n},(_,i)=>i),grade=(F,n)=>1+n+F.reduce((a,c)=>a+1+c.length,0);
 // Finite constant-output code controls, not an unrestricted machine
 // interpreter. The code index determines the original witness word.
 function sim(e,n){return e===0?null:e===1?1n<<BigInt(n):BigInt(e-2)}
 function valid(F,n,x){return typeof x==="bigint"&&x>=0n&&x<(1n<<BigInt(n))&&M.valid(F,x)}
 function select(F,n,limit){for(let e=0;e<limit;e++){let x=sim(e,n);if(valid(F,n,x))return x}return null}
 function run(F,n,cap){let pins=new Map();for(let c of F)if(c.length===1){let l=c[0],i=Math.abs(l)-1,b=Number(l>0);if(pins.has(i)&&pins.get(i)!==b)return null;pins.set(i,b)}
  if(pins.size===n){let x=0n;for(let [i,b] of pins)if(b)x|=1n<<BigInt(i);if(valid(F,n,x))return x}
  return select(F,n,Math.min(cap,grade(F,n)+1))}
 let seed=990371,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)},fixtures=0,coverage=0,monotone=0,misses=0,gains=0,pinQueries=0,malformed=0;
 for(let n=1;n<=6;n++)for(let t=0;t<80;t++){
  let F=seq(rnd(10)).map(()=>{let I=new Set(),d=1+rnd(Math.min(3,n));while(I.size<d)I.add(1+rnd(n));return [...I].map(i=>rnd(2)?i:-i)}),truth=seq(2**n).filter(x=>M.valid(F,BigInt(x)));
  let prev=false;for(let m=0;m<=2**n+3;m++){let x=select(F,n,m),expected=truth.find(y=>y+2<m);ck((x===null)===(expected===undefined));if(x!==null)ck(x===BigInt(expected));ck(!prev||x!==null);prev=x!==null;coverage++;monotone++;if(m===2){ck(x===null);malformed++}}
  for(let cap of [2,3,5,9]){let root=run(F,n,cap);if(root!==null){ck(valid(F,n,root));continue}if(!truth.length)continue;misses++;let w=truth.at(-1),pins=seq(n).map(i=>[(i+1)*(w>>i&1?1:-1)]),get=i=>F.concat(pins.slice(0,i)),lo=0,hi=n;ck(run(get(lo),n,cap)===null&&run(get(hi),n,cap)!==null);pinQueries+=2;
    while(hi-lo>1){let m=Math.floor((lo+hi)/2);if(run(get(m),n,cap)===null)lo=m;else hi=m;pinQueries++}
    let P=get(lo),child=get(hi),x=run(child,n,cap);ck(grade(P,n)>=grade(F,n)&&run(P,n,cap)===null&&valid(child,n,x)&&valid(P,n,x));gains++;
  }fixtures++
 }
 return {fixtures,coverage,monotone,malformed,misses,gains,pinQueries}
}
module.exports=tailCampaign;
if(require.main===module)console.log(JSON.stringify(tailCampaign(require('./check_pnp_mixed_source_certificate_20261129.js')),null,2));
