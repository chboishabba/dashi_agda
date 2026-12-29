// Johl Brown / DASHI, ChatGPT-assisted. #1598 complete-fibre optional response + pass80 simultaneous restrictions. Explicit four-state inventories, not actual authority.
function suite(){
 const ok=(x,m)=>{if(!x)throw Error(m)};
 function partitions(n){let out=[];function visit(a,max){if(a.length===n){out.push(a);return}for(let i=0;i<=max+1;i++)visit([...a,i],Math.max(max,i))}visit([0],0);return out}
 function solve(P,D,G){
   let n=D.length,adj=Array.from({length:n},()=>[]);
   for(let k=0;k<P.length;k++)for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(P[k][i]===P[k][j]){adj[i].push([j,k]);adj[j].push([i,k])}
   let label=Array(n).fill(-1),answer=Array(n).fill(-1),cert=Array(n).fill(null);
   for(let root=0;root<n;root++)if(label[root]<0){let q=[root];label[root]=root;for(let h=0;h<q.length;h++)for(let [v,k] of adj[q[h]])if(label[v]<0){label[v]=root;q.push(v)}
     let bad=q.find(v=>!G[v]||D[v]!==D[root]);if(bad===undefined){q.forEach(v=>answer[v]=D[root]);continue}
     for(let x of q){let t=q.find(v=>!G[v]||D[v]!==D[x]);ok(t!==undefined,"unready fibre");let p=Array(n).fill(null),b=[x];p[x]=[-1,-1];for(let h=0;h<b.length&&p[t]===null;h++)for(let[v,k]of adj[b[h]])if(p[v]===null){p[v]=[b[h],k];b.push(v)}
       let path=[];for(let v=t;v!==x;){let[u,k]=p[v];path.push([u,v,k]);v=u}cert[x]={end:t,path:path.reverse(),reason:!G[t]?"grant":"demand"};
     }
   }return {answer,cert}
 }
 let counts={inventories:0,candidatePlans:0,readyStates:0,blockedStates:0,pathEdges:0},n=4,ps=partitions(n),plans=[];
 for(let z=0;z<3**n;z++){let a=[],v=z;for(let i=0;i<n;i++){a.push(v%3-1);v=Math.floor(v/3)}plans.push(a)}
 for(let P of ps)for(let Q of ps)for(let d=0;d<1<<n;d++)for(let g=0;g<1<<n;g++){
   let D=Array.from({length:n},(_,i)=>(d>>i)&1),G=D.map((_,i)=>Boolean((g>>i)&1)),z=solve([P,Q],D,G),valid=a=>a.every((v,i)=>v<0||G[i]&&v===D[i])&&a.every((v,i)=>a.every((w,j)=>(P[i]!==P[j]&&Q[i]!==Q[j])||v===w));
   ok(valid(z.answer),"safe sound");
   for(let a of plans){counts.candidatePlans++;if(valid(a))ok(a.every((v,i)=>v<0||z.answer[i]===v),"maximal availability")}
   for(let i=0;i<n;i++)if(z.answer[i]>=0)counts.readyStates++;else{counts.blockedStates++;let c=z.cert[i],v=i;for(let[u,w,k]of c.path){ok(u===v&&[P,Q][k][u]===[P,Q][k][w],"original policy edge");v=w;counts.pathEdges++}ok(v===c.end&&(!G[v]||D[v]!==D[i]),"obstruction endpoint")}
   counts.inventories++;
 }
 return counts
}
console.log(JSON.stringify(suite(),null,2));
