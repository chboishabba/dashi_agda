// Section98: literal separate-input causal crossing/read-message products.
function kernel(){
 const seq=n=>Array.from({length:n},(_,i)=>i),key=x=>JSON.stringify(x),empty=()=>({w:[],r:[]}),cross=(p,h,c)=>Math.min(p,h)<c&&c<=Math.max(p,h);
 function compile(N,T,M,q){
  const L=Math.max(N,T+1);
  function source(tape,x){
   let z=tape.run(M,i=>x>>i&1,N,T),C=seq(L+1).map(empty);
   for(let t=0;t<z.rows.length-1;t++){let a=z.rows[t],b=z.rows[t+1],h=a[1],p=a[2];
    if(h!==b[1])C[Math.max(h,b[1])].w.push([t+1,b[1]>h?1:-1,b[3],b[2]]);
    if(b[2]>p)for(let c=Math.min(p,h)+1;c<=Math.max(p,h);c++)C[c].r.push([t,p,h,x>>p&1])
   }
   return {labels:C,reject:z.rows.at(-1)[3]===-2,steps:z.rows.length-1,read:z.rows.at(-1)[2]}
  }
  function valid(A,c){
   return A&&A.w.every(([t,d,s,p],i)=>Number.isInteger(t)&&t>=1&&t<=T&&(!i||A.w[i-1][0]<t)&&[-1,1].includes(d)&&Number.isInteger(s)&&s>=-2&&s<q&&Number.isInteger(p)&&p>=0&&p<=N)
    &&A.r.every(([t,p,h,v],i)=>Number.isInteger(t)&&t>=0&&t<T&&(!i||A.r[i-1][0]<t)&&Number.isInteger(p)&&p>=0&&p<N&&Number.isInteger(h)&&h>=0&&h<L&&cross(p,h,c)&&[0,1].includes(v))
  }
  function block(a,b,word,A,B,catalog=null){
   if(!valid(A,a)||!valid(B,b))return false;
   let inside=i=>a<=i&&i<b, mem=Array(b-a).fill(2),tokens=new Map(),outA=[],outB=[],inner=seq(b-a+1).map(empty);
   if(inside(0))tokens.set(0,[0,0]);
   const wires=new Map(),required=new Set(),used=new Set();
   for(let E of [A,B])for(let e of E.r){
    let id=key(e);wires.set(id,e);
    if(inside(e[1])&&word[e[1]-a]!==e[3])return false;
    if(inside(e[2]))required.add(id);
   }
   // Through messages have exactly the same identity at both edges.
   // A wire ending at the local work head must be consumed by a real read.
   for(let [id,e] of wires){if(cross(e[1],e[2],a)!==A.r.some(z=>key(z)===id)||cross(e[1],e[2],b)!==B.r.some(z=>key(z)===id))return false}
   function put(Q,i,v){if(Q.has(i))return false;Q.set(i,v);return true}
   function record(c,type,e){let R=inner[c-a][type];if(R.some(z=>z[0]===e[0]))return false;R.push(e);return true}
   for(let e of wires.values())for(let c=a+1;c<b;c++)if(cross(e[1],e[2],c)&&!record(c,"r",e))return false;
   for(let t=0;t<=T;t++){
    for(let [u,d,s,p] of A.w)if(u===t&&d===1&&!put(tokens,a,[s,p]))return false;
    for(let [u,d,s,p] of B.w)if(u===t&&d===-1&&!put(tokens,b-1,[s,p]))return false;
    let next=new Map();
    for(let [h,[s,p]] of tokens){
     if(s===-2)continue;
     if(s===-1||t===T)return false;
     let v=2,read=M.read(s)&&p<N;
     if(read){
      if(inside(p)){
       v=word[p-a];let e=[t,p,h,v];for(let c=Math.min(p,h)+1;c<=Math.max(p,h);c++)if(!record(c,"r",e))return false
      }else{
       let e=(p<a?A:B).r.find(e=>e[0]===t&&e[1]===p&&e[2]===h);if(!e)return false;v=e[3];used.add(key(e))
      }
     }
     let [s1,w,d]=M.step(s,mem[h-a],v),j=Math.max(0,h+d),p1=p+Number(read);mem[h-a]=w;
     if(j<a)outA.push([t+1,-1,s1,p1]);
     else if(j>=b)outB.push([t+1,1,s1,p1]);
     else{if(j!==h&&!record(Math.max(j,h),"w",[t+1,j>h?1:-1,s1,p1]))return false;if(!put(next,j,[s1,p1]))return false}
    }
    tokens=next;
   }
   if([...required].some(id=>!used.has(id)))return false;
   if(key(outA)!==key(A.w.filter(e=>e[1]===-1))||key(outB)!==key(B.w.filter(e=>e[1]===1)))return false;
   if(catalog)for(let c=a+1;c<b;c++){let z=inner[c-a];for(let k of ["w","r"])z[k].sort((a,b)=>a[0]-b[0]);if(!catalog[c].some(v=>key(v)===key(z)))return false}
   return true
  }
  function product(a,b,word,C){let A=seq(C[a].length).map(i=>new Map([[i,1]]));
   for(let i=a;i<b;i++){let B=seq(C[i].length).map(l=>new Map(seq(C[i+1].length).filter(r=>block(i,i+1,[word[i-a]],C[i][l],C[i+1][r])).map(r=>[r,1]))),D=A.map(()=>new Map());for(let l=0;l<A.length;l++)for(let [j,v] of A[l])for(let [r,w] of B[j])D[l].set(r,(D[l].get(r)??0)+v*w);A=D}
   return A
  }
  return {L,source,block,product}
 }
 return {compile,empty}
}
function campaign(K,tape){
 const seq=n=>Array.from({length:n},(_,i)=>i),key=x=>JSON.stringify(x),ck=(x,m)=>{if(!x)throw Error(m||"check")};
 let seed=980369,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 let fixtures=0,original=0,full=0,entries=0,nontrivial=0,overflow=0,readWires=0,mutations=0,controls=[];
 function test(N,T,M,q,name){
  let C=K.compile(N,T,M,q),runs=seq(2**N).map(x=>C.source(tape,x)),maps=seq(C.L+1).map(()=>new Map([[key(K.empty()),K.empty()]]));original+=runs.length;
  for(let r of runs)for(let c=1;c<C.L;c++){let z=r.labels[c];maps[c].set(key(z),z);readWires+=z.r.length}
  for(let c=1;c<C.L;c++){let L=[...maps[c].values()];for(let z of L.slice(0,4))if(z.r.length){let t={w:z.w,r:z.r.map((e,i)=>i===0?[...e.slice(0,3),1-e[3]]:e)};maps[c].set(key(t),t);mutations++}}
  let rows=[];
  for(let cap of [0,1,2,2*T]){
   let A=maps.map(m=>[...m.values()].filter(z=>z.w.length+z.r.length<=cap)),reject=0,over=0;
   for(let x=0;x<2**N;x++){
    let w=seq(C.L).map(i=>i<N?x>>i&1:2),r=runs[x],o=r.labels.some(z=>z.w.length+z.r.length>cap),z=C.product(0,C.L,w,A)[0].get(0)??0;
    ck(z===Number(r.reject&&!o),"original "+JSON.stringify({name,N,T,x,cap,z,r}));full++;reject+=z;over+=Number(o);
    if(cap===2*T)for(let t=0;t<3;t++){let a=rnd(C.L),b=a+1+rnd(C.L-a),P=C.product(a,b,w.slice(a,b),A);for(let l=0;l<A[a].length;l++)for(let j=0;j<A[b].length;j++){
      let v=P[l].get(j)??0;ck(v===Number(C.block(a,b,w.slice(a,b),A[a][l],A[b][j],A)),"interval "+JSON.stringify({name,N,T,x,a,b,l,j,v,A:A[a][l],B:A[b][j]}));entries++;if(v&&l&&j)nontrivial++
    }}
   }overflow+=over;rows.push({cap,reject,over})
  }fixtures++;if(name!=="random")controls.push({name,N,T,rows,maxWork:Math.max(...runs.flatMap(r=>r.labels.map(z=>z.w.length))),maxRead:Math.max(...runs.flatMap(r=>r.labels.map(z=>z.r.length)))})
 }
 for(let N of [2,3,4])for(let t=0;t<10;t++){let q=3,T=2*N+3,R=seq(q).map(()=>!!rnd(2)),A=seq(q).map(()=>seq(3).map(()=>seq(3).map(()=>[rnd(q+2)-2,rnd(3),rnd(3)-1])));test(N,T,{read:s=>R[s],step:(s,v,x)=>A[s][v][x]},q,"random")}
 for(let N of [4,8]){
  test(N,N+1,{read:()=>true,step:(s,v,x)=>x===2?[s?-2:-1,v,0]:[s^x,v,0]},2,"stationary parity");
  test(N,N+1,{read:()=>true,step:(s,v,x)=>x===2?[s?-2:-1,v,0]:[s^x,x,1]},2,"aligned parity");
  test(N,2*N+1,{read:s=>s<2,step:(s,v,x)=>s<2?(x===2?[2+s,v,-1]:[s^x,x,1]):v===2?[s===3?-2:-1,v,0]:[s,1-v,-1]},4,"copy then reverse");
 }
 return {fixtures,original,full,entries,nontrivial,overflow,readWires,mutations,controls}
}
module.exports=kernel();
module.exports.campaign=campaign;
if(require.main===module)console.log(JSON.stringify(campaign(module.exports,require('./check_pnp_actual_tape_hyperfabric_20261130.js')(true)),null,2))
