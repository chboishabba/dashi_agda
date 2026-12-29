// Johl Brown / DASHI, ChatGPT-assisted. #1598 static relational plan donor; finite positive-cost AND/OR reachability with history-complete state. Classical minimax label setting, not actual action authority.
function suite(){
 let seed=82369,rng=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)},ok=(b,m)=>{if(!b)throw Error(m)};
 function solve(G,terminal){
  let n=G.length,V=Array(n).fill(Infinity),P=Array(n).fill(-1),settled=Array(n).fill(false),order=[];
  for(let i=0;i<n;i++)if(terminal[i])V[i]=0;
  while(true){let x=-1;for(let i=0;i<n;i++)if(!settled[i]&&Number.isFinite(V[i])&&(x<0||V[i]<V[x]))x=i;if(x<0)break;
   settled[x]=true;order.push(x);
   for(let i=0;i<n;i++)if(!settled[i])for(let a=0;a<G[i].length;a++){let {cost,next}=G[i][a];if(!next.length||!next.every(j=>settled[j]))continue;let value=cost+Math.max(...next.map(j=>V[j]));if(value<V[i]){V[i]=value;P[i]=a}}
  }
  // Certified Bellman inequalities in both directions and strict rank descent.
  for(let i=0;i<n;i++){let rhs=terminal[i]?0:Math.min(Infinity,...G[i].filter(a=>a.next.length).map(a=>a.cost+Math.max(...a.next.map(j=>V[j]))));ok(rhs===V[i],"Bellman");
   if(Number.isFinite(V[i])&&!terminal[i]){let a=G[i][P[i]];ok(a&&a.next.every(j=>V[j]<V[i]),"strict decrease");ok(a.cost+Math.max(...a.next.map(j=>V[j]))===V[i],"attainment")}
   if(!Number.isFinite(V[i]))ok(G[i].every(a=>!a.next.length||a.next.some(j=>!Number.isFinite(V[j]))),"closed losing trap");
  }
  return {V,P,order}
 }
 let counts={systems:0,states:0,winning:0,losing:0,budgetChecks:0,certifiedBranches:0};
 function test(G,T){let n=G.length,z=solve(G,T),maxCost=Math.max(1,...G.flat().map(a=>a.cost)),max=(n-1)*maxCost,memo=new Map();
  function win(i,b){if(T[i])return true;let key=i+":"+b;if(memo.has(key))return memo.get(key);let v=G[i].some(a=>a.cost<=b&&a.next.length&&a.next.every(j=>win(j,b-a.cost)));memo.set(key,Boolean(v));return Boolean(v)}
  for(let i=0;i<n;i++){counts.states++;if(Number.isFinite(z.V[i])){counts.winning++;if(!T[i])counts.certifiedBranches+=G[i][z.P[i]].next.length}else counts.losing++;for(let b=0;b<=max;b++){ok(win(i,b)===(z.V[i]<=b),"independent budget oracle");counts.budgetChecks++}}
  counts.systems++;return z
 }
 for(let k=0;k<800;k++){let n=2+rng(6),T=Array.from({length:n},()=>rng(4)===0),G=Array.from({length:n},()=>Array.from({length:rng(5)},()=>({cost:1+rng(4),next:[...new Set(Array.from({length:rng(5)},()=>rng(n)))]})));test(G,T)}
 // Changing-state action may revisit same observation with a different actual state.
 // State 0 observation is same as state 1, but only state 1 can terminate.
 let z=test([[{cost:2,next:[1]}],[{cost:1,next:[2]}],[]],[false,false,true]);ok(z.V[0]===3,"history retained");
 // Nonempty nondeterministic self-loop with possible exit cannot guarantee termination.
 z=test([[{cost:1,next:[0,1]}],[]],[false,true]);ok(z.V[0]===Infinity,"adversarial trap");
 return counts
}
console.log(JSON.stringify(suite(),null,2));
