// Johl Brown / DASHI, ChatGPT-assisted. Classical max flow/min cut, Ford-Fulkerson 1956, DOI 10.4153/CJM-1956-045-5.
// Selected two-partition conservation model; integer residual capacities, not physical admission.
function suite(){
 const assert=(b,m)=>{if(!b)throw Error(m)};
 // Integral residual supply/demand on two partitions; parallel gain nodes retained.
 function flow(L,R,edges,s,t){
  const a=L+R,b=a+1,n=b+1,G=Array.from({length:n},()=>[]);
  function link(u,v,c){let e={v,c,rev:G[v].length,orig:c};G[u].push(e);G[v].push({v:u,c:0,rev:G[u].length-1});return e}
  s.forEach((c,u)=>link(a,u,c));t.forEach((c,v)=>link(L+v,b,c));
  const es=edges.map(([u,v,c])=>link(u,L+v,c));
  let f=0,reach;
  for(;;){let q=[a],par=Array(n).fill(null);par[a]=[-1,-1];for(let k=0;k<q.length;k++)G[q[k]].forEach((e,i)=>{if(e.c>0&&par[e.v]===null){par[e.v]=[q[k],i];q.push(e.v)}});
   if(par[b]===null){reach=new Set(q);break}let d=Infinity;
   for(let v=b;v!==a;){let[u,i]=par[v];d=Math.min(d,G[u][i].c);v=u}
   for(let v=b;v!==a;){let[u,i]=par[v],e=G[u][i];e.c-=d;G[v][e.rev].c+=d;v=u}f+=d;
  }
  return {f,values:es.map(e=>e.orig-e.c),U:Array.from({length:L},(_,i)=>i).filter(i=>reach.has(i)),V:Array.from({length:R},(_,i)=>i).filter(i=>reach.has(L+i))};
 }
 let seed=2469;function rand(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)}
 let good=0,bad=0,cases=0;
 for(let k=0;k<700;k++){
  const L=1+rand(3),R=1+rand(3),edges=Array.from({length:1+rand(7)},()=>[rand(L),rand(R),rand(3)]);
  let s=Array(L).fill(0),t=Array(R).fill(0),N=0;
  if(k%2){for(let[u,v,c]of edges){let x=rand(c+1);s[u]+=x;t[v]+=x;N+=x}}
  else {N=rand(8);for(let i=0;i<N;i++){s[rand(L)]++;t[rand(R)]++}}
  let exists=false,ss=Array(L).fill(0),tt=Array(R).fill(0);
  function brute(i){if(i===edges.length){if(ss.every((x,j)=>x===s[j])&&tt.every((x,j)=>x===t[j]))exists=true;return}let[u,v,c]=edges[i];for(let x=0;x<=c;x++){ss[u]+=x;tt[v]+=x;brute(i+1);ss[u]-=x;tt[v]-=x}}
  brute(0);let z=flow(L,R,edges,s,t);assert((z.f===N)===exists,"oracle");
  if(exists){good++;ss.fill(0);tt.fill(0);edges.forEach(([u,v,c],i)=>{let x=z.values[i];assert(x>=0&&x<=c,"capacity");ss[u]+=x;tt[v]+=x});assert(ss.every((x,j)=>x===s[j])&&tt.every((x,j)=>x===t[j]),"margins")}
  else{bad++;let U=new Set(z.U),V=new Set(z.V);let lhs=z.U.reduce((x,u)=>x+s[u],0),rhs=z.V.reduce((x,v)=>x+t[v],0)+edges.reduce((x,[u,v,c])=>x+(U.has(u)&&!V.has(v)?c:0),0);assert(lhs>rhs&&lhs-rhs===N-z.f,"cut certificate")}
  cases++;
 }
 return {cases,good,bad};
}
console.log(JSON.stringify(suite(),null,2));
