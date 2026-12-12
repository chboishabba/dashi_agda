// Section98: time-dependent input-owner partitions, causal head and memory transfers.
function movingKernel(){
 const seq=n=>Array.from({length:n},(_,i)=>i),key=x=>JSON.stringify(x),cmp=(a,b)=>a[0]-b[0]||a[1].localeCompare(b[1])||a[4]-b[4],cross=(e,c)=>Math.min(e[2],e[3])<c&&c<=Math.max(e[2],e[3]);
 function compile(N,T,M,q,P){
  const H=T+1,owner=(t,h)=>P[t][h];
  if(P.length!==T+1||P.some(r=>r.length!==H||r.some(x=>!Number.isInteger(x)||x<0||x>=N)))throw Error("owner schedule");
  const work=(t,h,j,s,p)=>[t,"w",owner(t-1,h),owner(t,j),h,j,s,p],mem=(t,h,v)=>[t,"m",owner(t-1,h),owner(t,h),h,v],read=(t,p,h,v)=>[t,"r",p,owner(t,h),p,h,v];
  function valid(e,c){let [t,k,o,d,h,j,s,p]=e;if(!Number.isInteger(t)||!cross(e,c))return false;
   if(k==="r")return t>=0&&t<T&&e.length===7&&Number.isInteger(h)&&h>=0&&h<N&&Number.isInteger(j)&&j>=0&&j<H&&[0,1].includes(s)&&o===h&&d===owner(t,j);
   if(t<1||t>T||!Number.isInteger(h)||h<0||h>=H||o!==owner(t-1,h))return false;
   if(k==="m")return e.length===6&&[0,1].includes(j)&&d===owner(t,h);
   return k==="w"&&e.length===8&&Number.isInteger(j)&&j>=0&&j<H&&Math.abs(j-h)<=1&&d===owner(t,j)&&Number.isInteger(s)&&s>=-2&&s<q&&Number.isInteger(p)&&p>=0&&p<=N;
  }
  const slot=e=>e[0]+":"+e[1]+":"+(e[1]==="m"?e[4]:"");
  function label(A,c){let S=new Set();for(let e of A){if(!valid(e,c)||S.has(slot(e)))return false;S.add(slot(e))}return key(A)===key(A.slice().sort(cmp))}
  function source(tape,x){
   let z=tape.run(M,i=>x>>i&1,N,T),v=Array(H).fill(2),C=seq(N+1).map(()=>[]);
   function add(e){for(let c=Math.min(e[2],e[3])+1;c<=Math.max(e[2],e[3]);c++)C[c].push(e)}
   for(let t=0;t<T;t++){
    if(t<z.rows.length-1){let a=z.rows[t],b=z.rows[t+1],h=a[1],p=a[2],is=b[2]>p,x0=is?x>>p&1:2;
     if(is)add(read(t,p,h,x0));let [s,w,d]=M.step(a[3],v[h],x0);v[h]=w;add(work(t+1,h,b[1],s,b[2]))
    }
    for(let h=0;h<H;h++)if(v[h]!==2)add(mem(t+1,h,v[h]))
   }
   C.forEach(z=>z.sort(cmp));return {labels:C,reject:z.rows.at(-1)[3]===-2}
  }
  function block(a,b,word,A,B,catalog=null){
   if(!label(A,a)||!label(B,b))return false;
   const inside=o=>a<=o&&o<b,E=new Map([...A,...B].map(e=>[key(e),e])),out=new Set(),required=new Set(),inner=seq(b-a+1).map(()=>new Map());
   function record(e){for(let c=Math.max(a+1,Math.min(e[2],e[3])+1);c<=Math.min(b-1,Math.max(e[2],e[3]));c++){let M=inner[c-a],s=slot(e);if(M.has(s)&&key(M.get(s))!==key(e))return false;M.set(s,e)}return true}
   for(let [id,e] of E){
    if(cross(e,a)!==A.some(z=>key(z)===id)||cross(e,b)!==B.some(z=>key(z)===id))return false;
    if(!record(e))return false;
    if(e[1]==="r"){if(inside(e[2])&&word[e[4]-a]!==e[6])return false;if(inside(e[3]))required.add(id)}
    else if(inside(e[2]))required.add(id);
   }
   let v=new Map(),tokens=new Map();if(inside(owner(0,0)))tokens.set(0,[0,0]);
   function put(M,h,z){if(M.has(h))return false;M.set(h,z);return true}
   for(let t=0;t<=T;t++){
    for(let [id,e] of E)if(e[0]===t&&e[1]!=="r"&&inside(e[3])&&!inside(e[2])){
     if(e[1]==="m"){if(!put(v,e[4],e[5]))return false}else if(!put(tokens,e[5],[e[6],e[7]]))return false
    }
    let next=new Map();
    for(let [h,[s,p]] of tokens){
     if(s===-2)continue;if(s===-1||t===T)return false;
     let x=2,is=M.read(s)&&p<N;
     if(is){
      if(inside(p)){x=word[p-a];let e=read(t,p,h,x);if(!record(e))return false}
      else{let e=read(t,p,h,0),f=read(t,p,h,1),v0=E.has(key(e)),v1=E.has(key(f));if(v0===v1)return false;x=Number(v1);out.add(key(v1?f:e))}
     }
     let [s1,w,d]=M.step(s,v.get(h)??2,x),j=Math.max(0,h+d);if(j>=H)return false;
     if(w===2)v.delete(h);else v.set(h,w);
     let e=work(t+1,h,j,s1,p+Number(is));if(!record(e))return false;
     if(inside(e[3])){if(!put(next,j,[s1,p+Number(is)]))return false}
     else {if(!E.has(key(e)))return false;out.add(key(e))}
    }
    if(t===T)break;
    let nv=new Map();for(let [h,w] of v){let e=mem(t+1,h,w);if(!record(e))return false;if(inside(e[3]))nv.set(h,w);else{if(!E.has(key(e)))return false;out.add(key(e))}}
    v=nv;tokens=next;
   }
   if([...required].some(id=>!out.has(id)))return false;
   if(catalog)for(let c=a+1;c<b;c++){let z=[...inner[c-a].values()].sort(cmp);if(!catalog[c].some(x=>key(x)===key(z)))return false}
   return true
  }
  function product(a,b,word,C){let A=seq(C[a].length).map(i=>new Map([[i,1]]));for(let i=a;i<b;i++){let B=seq(C[i].length).map(l=>new Map(seq(C[i+1].length).filter(r=>block(i,i+1,[word[i-a]],C[i][l],C[i+1][r])).map(r=>[r,1]))),D=A.map(()=>new Map());for(let l=0;l<A.length;l++)for(let [j,v] of A[l])for(let [r,w] of B[j])D[l].set(r,(D[l].get(r)??0)+v*w);A=D}return A}
  return {source,block,product}
 }
 return {compile}
}
function campaign(K,tape){
 const seq=n=>Array.from({length:n},(_,i)=>i),key=x=>JSON.stringify(x),ck=(x,m)=>{if(!x)throw Error(m||"check")};let seed=981369,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 let fixtures=0,words=0,full=0,entries=0,mutations=0,transfers=0,controls=[];
 function test(N,T,M,q,P,name){
  let C=K.compile(N,T,M,q,P),runs=seq(2**N).map(x=>C.source(tape,x)),maps=seq(N+1).map(()=>new Map([["[]",[]]]));words+=runs.length;
  for(let r of runs)for(let i=1;i<N;i++){let z=r.labels[i];maps[i].set(key(z),z);transfers+=z.filter(e=>e[1]==="m").length}
  for(let i=1;i<N;i++)for(let z of [...maps[i].values()].slice(0,3)){let p=z.findIndex(e=>e[1]==="r"||e[1]==="m");if(p>=0){let a=z.map((e,j)=>j===p?e.slice(0,-1).concat([1-e.at(-1)]):e);maps[i].set(key(a),a);mutations++}}
  let rows=[];for(let cap of [0,1,2,2*T*(T+1)]){
   let A=maps.map(m=>[...m.values()].filter(z=>z.length<=cap)),reject=0,overflow=0;
   for(let x=0;x<2**N;x++){let r=runs[x],w=seq(N).map(i=>x>>i&1),o=r.labels.some(z=>z.length>cap),z=C.product(0,N,w,A)[0].get(0)??0;
    ck(z===Number(r.reject&&!o),"full "+JSON.stringify({N,T,x,cap,z,name,r}));full++;reject+=z;overflow+=Number(o);
    if(cap===2*T*(T+1))for(let t=0;t<3;t++){let a=rnd(N),b=a+1+rnd(N-a),V=C.product(a,b,w.slice(a,b),A);for(let l=0;l<A[a].length;l++)for(let j=0;j<A[b].length;j++){let z=V[l].get(j)??0;ck(z===Number(C.block(a,b,w.slice(a,b),A[a][l],A[b][j],A)),"interval "+JSON.stringify({name,x,a,b,z,L:A[a][l],R:A[b][j]}));entries++}}
   }rows.push({cap,reject,overflow})
  }fixtures++;if(name!=="random")controls.push({name,N,T,max:Math.max(...runs.flatMap(r=>r.labels.map(z=>z.length))),rows})
 }
 for(let N of [2,3,4])for(let t=0;t<6;t++){
  let T=N+3,q=3,R=seq(q).map(()=>!!rnd(2)),A=seq(q).map(()=>seq(3).map(()=>seq(3).map(()=>[rnd(q+2)-2,rnd(3),rnd(3)-1]))),P=seq(T+1).map(()=>seq(T+1).map(()=>rnd(N)).sort((a,b)=>a-b));test(N,T,{read:s=>R[s],step:(s,v,x)=>A[s][v][x]},q,P,"random")
 }
 for(let N of [4,8]){let T=N+1,M={read:()=>true,step:(s,v,x)=>x===2?[s?-2:-1,v,0]:[s^x,2,0]};test(N,T,M,2,seq(T+1).map(t=>seq(T+1).map(()=>Math.min(t,N-1))),"moving stationary parity");
  let W={read:()=>true,step:(s,v,x)=>x===2?[s?-2:-1,v,0]:[s^x,x,0]};test(N,T,W,2,seq(T+1).map(t=>seq(T+1).map(()=>Math.min(t,N-1))),"moving stationary parity with write");
  let U={read:()=>true,step:(s,v,x)=>x===2?[s?-2:-1,v,0]:[s^x,x,1]};test(N,T,U,2,seq(T+1).map(()=>seq(T+1).map(h=>Math.min(h,N-1))),"fixed aligned parity")
 }
 return {fixtures,words,full,entries,mutations,transfers,controls}
}
module.exports=movingKernel();
module.exports.campaign=campaign;
if(require.main===module)console.log(JSON.stringify(campaign(module.exports,require('./check_pnp_actual_tape_hyperfabric_20261130.js')(true)),null,2))
