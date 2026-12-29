// Johl Brown / DASHI, ChatGPT-assisted. Classical min-cost flow and residual potential dual; pass80 two-partition conservation.
function suite(){
 let seed=81369;const rng=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)},ok=(x,m)=>{if(!x)throw Error(m)};
 function flow(L,R,E,s,t){
  let S=L+R,T=S+1,n=T+1,G=Array.from({length:n},()=>[]);
  function edge(u,v,c,w){let a={v,c,w,rev:G[v].length,orig:c};G[u].push(a);G[v].push({v:u,c:0,w:-w,rev:G[u].length-1});return a}
  s.forEach((c,u)=>edge(S,u,c,0));t.forEach((c,v)=>edge(L+v,T,c,0));let es=E.map(([u,v,c,w])=>edge(u,L+v,c,-w)),f=0,N=s.reduce((a,b)=>a+b,0);
  while(f<N){let d=Array(n).fill(Infinity),p=Array(n).fill(null);d[S]=0;
   for(let k=0;k<n-1;k++){let changed=false;for(let u=0;u<n;u++)for(let i=0;i<G[u].length;i++){let a=G[u][i];if(a.c&&d[u]+a.w<d[a.v]){d[a.v]=d[u]+a.w;p[a.v]=[u,i];changed=true}}if(!changed)break}
   if(!p[T])return null;
   let h=N-f;for(let v=T;v!==S;){let[u,i]=p[v];h=Math.min(h,G[u][i].c);v=u}
   for(let v=T;v!==S;){let[u,i]=p[v],a=G[u][i];a.c-=h;G[v][a.rev].c+=h;v=u}f+=h;
  }
  let pi=Array(n).fill(0);for(let k=0;k<n;k++){let changed=false;for(let u=0;u<n;u++)for(let a of G[u])if(a.c&&pi[u]+a.w<pi[a.v]){pi[a.v]=pi[u]+a.w;changed=true}if(!changed)break;ok(k<n-1,"negative residual cycle")}
  for(let u=0;u<n;u++)for(let a of G[u])if(a.c)ok(a.w+pi[u]-pi[a.v]>=0,"dual");
  let x=es.map(a=>a.orig-a.c);return {x,pi,value:x.reduce((z,v,i)=>z+v*E[i][3],0)}
 }
 let counts={cases:0,admitted:0,infeasible:0,allocations:0};
 for(let k=0;k<900;k++){
  let L=1+rng(3),R=1+rng(3),E=Array.from({length:1+rng(7)},()=>[rng(L),rng(R),rng(3),rng(3)-1]),s=Array(L).fill(0),t=Array(R).fill(0);
  if(k%2){for(let[u,v,c]of E){let x=rng(c+1);s[u]+=x;t[v]+=x}}else{for(let j=0,jmax=rng(8);j<jmax;j++){s[rng(L)]++;t[rng(R)]++}}
  let best=-Infinity,ss=Array(L).fill(0),tt=Array(R).fill(0);
  function visit(i,w){if(i===E.length){counts.allocations++;if(ss.every((x,j)=>x===s[j])&&tt.every((x,j)=>x===t[j]))best=Math.max(best,w);return}let[u,v,c,a]=E[i];for(let x=0;x<=c;x++){ss[u]+=x;tt[v]+=x;visit(i+1,w+x*a);ss[u]-=x;tt[v]-=x}}
  visit(0,0);let z=flow(L,R,E,s,t);ok((z!==null)===(best!==-Infinity),"flow feasibility");if(z){counts.admitted++;ok(z.value===best,"flow optimum");ss.fill(0);tt.fill(0);E.forEach(([u,v,c],i)=>{ok(z.x[i]>=0&&z.x[i]<=c,"capacity");ss[u]+=z.x[i];tt[v]+=z.x[i]});ok(ss.every((x,i)=>x===s[i])&&tt.every((x,i)=>x===t[i]),"margin")}else counts.infeasible++;counts.cases++;
 }
 return counts
}
console.log(JSON.stringify(suite(),null,2));
