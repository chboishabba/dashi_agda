// Johl Brown / DASHI, ChatGPT-assisted. Pass79 literal K3,3,3; PNP #1548 5a6346e conflict intersection.
// Exact BigInt witness/dual, independent bounded modular rank oracle. Synthetic fixtures, no corpus or native claims.
function suite(){
 const edges=[]; for(let g=0;g<3;g++)for(let i=0;i<3;i++)for(let j=0;j<3;j++)edges.push([3*g+i,3*((g+1)%3)+j]);
 const zero=n=>Array(n).fill(0n), add=(a,b,s=1n)=>a.map((v,i)=>v+s*b[i]), dot=(a,b)=>a.reduce((z,v,i)=>z+v*b[i],0n), det=(a,b)=>a[0]*b[1]-a[1]*b[0];
 const check=(b,m)=>{if(!b)throw Error(m)};
 function solve(locks,values){
   const m=locks.length; if(m!==values.length||new Set(locks).size!==m||locks.some(i=>!Number.isInteger(i)||i<0||i>=27))throw Error("invalid locks");
   const d=values.map(BigInt),adj=Array.from({length:9},()=>[]),p=Array(9).fill(null),components=[];
   locks.forEach((e,i)=>{let [u,v]=edges[e];adj[u].push([v,i,-1n]);adj[v].push([u,i,1n])});
   for(let root=0;root<9;root++)if(p[root]===null){let q=[root];p[root]=zero(m);for(let k=0;k<q.length;k++)for(let [v,i,s] of adj[q[k]]){let next=p[q[k]].slice();next[i]+=s;if(p[v]===null){p[v]=next;q.push(v)}else{let y=add(next,p[v],-1n);if(dot(y,d)!==0n)return {kind:"cycle",y}}}components.push(q)}
   const rows=[zero(m),zero(m)],B=components.map(q=>{let n=[0n,0n,0n];q.forEach(v=>n[Math.floor(v/3)]++);return [n[0]-n[1],n[1]-n[2]]});
   for(let v=0;v<9;v++){let g=Math.floor(v/3);if(g===0)rows[0]=add(rows[0],p[v]);if(g===1){rows[0]=add(rows[0],p[v],-1n);rows[1]=add(rows[1],p[v])}if(g===2)rows[1]=add(rows[1],p[v],-1n)}
   const target=rows.map(row=>-dot(row,d)),t=zero(B.length);let scale=1n;
   let j=B.findIndex(b=>b[0]!==0n||b[1]!==0n);
   if(j<0){let k=target.findIndex(v=>v!==0n);if(k>=0)return {kind:"balance",y:rows[k]}}
   else {let k=B.findIndex(b=>det(B[j],b)!==0n);
     if(k>=0){scale=det(B[j],B[k]);t[j]=det(target,B[k]);t[k]=det(B[j],target)}
     else if(det(B[j],target)!==0n){return {kind:"balance",y:add(rows[0].map(x=>-B[j][1]*x),rows[1],B[j][0])}}
     else {let a=B[j][0]!==0n?0:1;scale=B[j][a];t[j]=target[a]}
   }
   if(scale<0n){scale=-scale;for(let i=0;i<t.length;i++)t[i]=-t[i]}
   let n=zero(9);components.forEach((q,i)=>q.forEach(v=>n[v]=scale*dot(p[v],d)+t[i]));
   let s=n[0]+n[1]+n[2];n=n.map(v=>3n*v-s);scale*=3n;
   return {kind:"witness",n,scale};
 }
 const basis=Array.from({length:6},(_,j)=>Array.from({length:9},(_,i)=>Math.floor(i/3)===Math.floor(j/2)?(i%3===j%2?1:i%3===2?-1:0):0));
 const A=edges.map(([u,v])=>basis.map(b=>b[u]-b[v]));
 function rank(M){const P=65521;let a=M.map(r=>r.map(v=>(Number(v)%P+P)%P)),r=0;function pow(x,n){let y=1;while(n){if(n%2)y=y*x%P;x=x*x%P;n=Math.floor(n/2)}return y}for(let j=0;j<(a[0]?.length||0)&&r<a.length;j++){let k=a.findIndex((v,i)=>i>=r&&v[j]!==0);if(k<0)continue;[a[k],a[r]]=[a[r],a[k]];let q=pow(a[r][j],P-2);a[r]=a[r].map(v=>v*q%P);for(let i=r+1;i<a.length;i++){let z=a[i][j];a[i]=a[i].map((v,h)=>(v-z*a[r][h]%P+P)%P)}r++}return r}
 let seed=369;function rand(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n}
 let counts={witness:0,cycle:0,balance:0},tests=0;
 function fixture(locks,d,oracle=true){let z=solve(locks,d);counts[z.kind]++;tests++;let a=locks.map(i=>A[i]);
 if(oracle)check((rank(a)===rank(a.map((row,i)=>row.concat(d[i]))))===(z.kind==="witness"),"rank oracle");
 if(z.kind==="witness"){check(z.scale>0n,"scale");for(let g=0;g<3;g++)check(z.n.slice(3*g,3*g+3).reduce((a,b)=>a+b,0n)===0n,"balance");locks.forEach((e,i)=>{let[u,v]=edges[e];check(z.n[u]-z.n[v]===BigInt(d[i])*z.scale,"locked read")})}
 else {check(dot(z.y,d.map(BigInt))!==0n,"nonzero certificate");for(let j=0;j<6;j++)check(dot(z.y,a.map(row=>BigInt(row[j])))===0n,"annihilator")}
 return z.kind}
 for(let size=0;size<=27;size++)for(let k=0;k<160;k++){
 let ids=Array.from({length:27},(_,i)=>i);for(let i=26;i>0;i--){let j=rand(i+1);[ids[i],ids[j]]=[ids[j],ids[i]]}let locks=ids.slice(0,size);
 // Small arbitrary RHS oracle: every augmented row norm <= sqrt(13),
 // every minor of order <=7 bounded by 13^(7/2) < 65521.
 fixture(locks,locks.map(()=>rand(7)-3));
 // Exact compatible (potential-generated) RHS; no modular oracle needed.
 let p=zero(9);for(let g=0;g<3;g++){p[3*g]=BigInt(rand(2001)-1000);p[3*g+1]=BigInt(rand(2001)-1000);p[3*g+2]=-p[3*g]-p[3*g+1]}
 check(fixture(locks,locks.map(e=>{let[u,v]=edges[e];return p[u]-p[v]}),false)==="witness","generated compatible");
 }
 // All three determinant edges in X form an inconsistent balance condition
 // without a cycle. Triangle X01,Y12,Z20 forms inconsistent cycle.
 check(fixture([0,4,8],[1,0,0])==="balance","balance negative");
 check(fixture([1,14,24],[1,0,0])==="cycle","cycle negative");
 // Source-global positive clauses and pair conflicts: eliminate j iff
 // every remaining payer of one original demand conflicts with j.
 let propagation={fixtures:0,refused:0,excluded:0,solutions:0};
 for(let k=0;k<1200;k++){
 let n=2+rand(9),conf=Array(n).fill(0),D=[];
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(rand(4)===0){conf[i]|=1<<j;conf[j]|=1<<i}
 for(let j=0;j<1+rand(8);j++)D.push(rand(1<<n));
 let active=rand(1<<n),live=active,trail=[],refused=false;
 while(true){let dead=D.findIndex(d=>(d&live)===0);if(dead>=0){refused=true;break}
 let kill=0;for(let j=0;j<n;j++)if(live&(1<<j)){let h=D.findIndex(d=>((d&live)&~conf[j])===0);if(h>=0){kill|=1<<j;trail.push([j,h,live])}}
 if(!kill)break;live&=~kill}
 let solutions=[];for(let s=0;s<(1<<n);s++)if((s&~active)===0&&D.every(d=>d&s)&&conf.every((c,j)=>!(s&(1<<j))||!(s&c)))solutions.push(s);
 check(solutions.every(s=>(s&~live)===0),"sound elimination");check(!refused||!solutions.length,"sound refusal");
 for(let[j,h,L]of trail)check((L&(1<<j))!==0&&(D[h]&L)!==0&&((D[h]&L)&~conf[j])===0,"replay");
 propagation.fixtures++;propagation.refused+=Number(refused);propagation.excluded+=trail.length;propagation.solutions+=solutions.length;
 }
 return {repair:{tests,...counts},propagation};
}
console.log(JSON.stringify(suite(),null,2));
