'use strict';
// Original required-row exact-one complement quotient; binary clauses retain every original overlap.
function phaseCover(S,ids,required,pins=[],cap=2000000,externalPay=()=>{}){
 const STOP=Symbol(),pay=(k=1)=>{if(k>cap-work)throw STOP;externalPay(k);work+=k};let work=0,branches=0,variables=0,hard=0,rawHard=0,taut=0,short=0;
 const out=(status,extra={})=>({status,work,branches,variables,hard,rawHard,taut,short,...extra});
 try{
  let {n,C}=S;ids=[...new Set(ids)];let m=ids.length,idx=new Map(ids.map((id,i)=>[id,i])),post=Array.from({length:n},()=>[]),need=Array.from({length:n},(_,r)=>Boolean(required&(1n<<BigInt(r))));pay(n+m);
  for(let i=0;i<m;i++)for(let r of C[ids[i]]){pay();post[r].push(i)}
  let graph=Array.from({length:m},()=>[]);pay(m);
  for(let r=0;r<n;r++)if(need[r]){pay();let a=post[r];if(!a.length)return out("REFUSED");if(a.length>2)rawHard++;if(a.length===2){graph[a[0]].push(a[1]);graph[a[1]].push(a[0])}}
  let group=new Int32Array(m).fill(-1),color=new Uint8Array(m);
  for(let i=0;i<m;i++){pay();if(group[i]>=0)continue;let Q=[i];group[i]=variables;for(let k=0;k<Q.length;k++){let u=Q[k];pay();for(let v of graph[u]){pay();if(group[v]<0){group[v]=variables;color[v]=color[u]^1;Q.push(v)}else if(color[u]===color[v])return out("REFUSED")}}variables++}
  let lit=i=>2*group[i]+color[i],clauses=[];
  function add(a,positive=false){let s=new Set();for(let l of a){pay();if(s.has(l^1)){if(positive)taut++;return} s.add(l)}let b=[...s];if(positive&&a.length>2&&b.length<=2)short++;if(b.length>2)hard++;clauses.push(b)}
  for(let r=0;r<n;r++){let a=post[r];pay();if(need[r])add(a.map(lit),true);for(let i=0;i<a.length;i++)for(let j=i+1;j<a.length;j++){pay();add([lit(a[i])^1,lit(a[j])^1])}}
  for(let id of pins){pay();if(!idx.has(id))throw Error("pin outside bank");add([lit(idx.get(id))])}
  function binary(cs,assigned){
   let K=2*variables,g=Array.from({length:K},()=>[]),h=Array.from({length:K},()=>[]);pay(K);
   const edge=(a,b)=>{pay();g[a].push(b);h[b].push(a)};
   for(let c of cs){pay();if(!c.length)return null;let [a,b=a]=c;edge(a^1,b);edge(b^1,a)}
   for(let i=0;i<variables;i++)if(assigned[i]>=0)edge((2*i+assigned[i])^1,2*i+assigned[i]);
   let seen=new Uint8Array(K),order=[];for(let i=0;i<K;i++){pay();if(seen[i])continue;seen[i]=1;let q=[[i,0]];while(q.length){pay();let f=q[q.length-1];if(f[1]===g[f[0]].length){order.push(f[0]);q.pop();continue}let j=g[f[0]][f[1]++];if(!seen[j]){seen[j]=1;q.push([j,0])}}}
   let comp=new Int32Array(K).fill(-1),k=0;for(let i of order.reverse()){pay();if(comp[i]>=0)continue;comp[i]=k;let q=[i];while(q.length){let j=q.pop();pay();for(let u of h[j]){pay();if(comp[u]<0){comp[u]=k;q.push(u)}}}k++}
   let ans=[];for(let i=0;i<variables;i++){pay();if(comp[2*i]===comp[2*i+1])return null;ans.push(comp[2*i]>comp[2*i+1]?0:1)}return ans
  }
  function dfs(cs,a){pay();branches++;for(;;){let changed=false,next=[];for(let c of cs){let live=[],yes=false;for(let l of c){pay();let x=a[l>>1];if(x<0)live.push(l);else if(x===(l&1)){yes=true;break}}if(yes)continue;if(!live.length)return null;if(live.length===1){a[live[0]>>1]=live[0]&1;changed=true}next.push(live)}cs=next;if(!changed)break}
   let big=null;for(let c of cs){pay();if(c.length>2&&(!big||c.length<big.length))big=c}if(!big)return binary(cs,a);
   // Branch on a satisfying literal of one remaining long clause, with disjoint prefix exclusions.
   for(let l of big){pay(variables);let b=a.slice();b[l>>1]=l&1;let z=dfs(cs,b);if(z)return z;a[l>>1]=(l&1)^1}return null
  }
  let ans=dfs(clauses,new Int8Array(variables).fill(-1));if(!ans)return out("REFUSED");let chosen=ids.filter((_,i)=>{pay();return ans[group[i]]===color[i]}),seen=new Set();for(let id of chosen)for(let r of C[id]){pay();if(seen.has(r))throw Error("overlap");seen.add(r)}for(let r=0;r<n;r++){pay();if(need[r]&&!seen.has(r))throw Error("coverage")}if(pins.some(i=>!chosen.includes(i)))throw Error("pin");return out("WITNESS",{chosen})
 }catch(e){if(e===STOP)return out("UNKNOWN");throw e}
}
module.exports={phaseCover};
