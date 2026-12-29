"use strict";
function controls(E,P){
 let seed=369975,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,subsets:0,queries:0,witness:0,refused:0,forced:0,proofNodes:0,alternatives:0,components:0,neutralDropped:0,twoDefect:0,tamper:0,caps:0,demandBranches:0};
 for(let t=0;t<240;t++){
  const n=[6,9,12][rnd(3)],C=Array.from({length:4+rnd(11)},()=>{let a=new Set();while(a.size<3)a.add(rnd(n));return [...a]});if(t%3===0)for(let r=0;r<n;r+=3)C.push([r,r+1,r+2]);const Y=C.map((_,j)=>j).filter(()=>rnd(3)===0).slice(0,n/3+1),Ws=[];
  for(let b=0;b<2**C.length;b++){T.subsets++;const a=C.map((_,j)=>j).filter(j=>b>>j&1);if(a.length===n/3&&new Set(a.flatMap(j=>C[j])).size===n)Ws.push(a);}
  const cores=[];for(let k=0;k<2;k++){const bank=C.map((_,j)=>j).filter(()=>rnd(3)!==0),q=P.acquire(C,n,[],bank,{exact:true,work:1000000,nodes:10000});if(q.status==="REFUSED")cores.push(q.cert);}
  for(const useCores of [false,true]){const q=E.solve(C,n,Y,{nodes:100000,work:10000000,cores,useCores}),v=E.replay(C,n,Y,q);if(q.status!==(Ws.length?"WITNESS":"REFUSED"))throw Error("oracle");T.queries++;T.witness+=!!Ws.length;T.refused+=!Ws.length;T.forced+=q.T.forced;T.proofNodes+=v.nodes;T.alternatives+=v.alternatives;T.demandBranches+=q.T.demandBranches;
   if(!T.tamper&&q.status==="REFUSED"&&(q.guarded?q.proof[q.root].steps:q.proof[q.root].children).length){const b=JSON.parse(JSON.stringify(q));(b.guarded?b.proof[b.root].steps:b.proof[b.root].children).pop();let rejected=false;try{E.replay(C,n,Y,b)}catch(e){rejected=true;}if(!rejected)throw Error("tamper");T.tamper++;}
  }
  for(const W of Ws){const v=E.component(C,n,Y,W);T.components++;T.neutralDropped+=v.pieces.length-v.active;const count=Array(n).fill(0);for(const j of Y)for(const r of C[j])count[r]++;if(count.filter(x=>x===0).length===1&&count.filter(x=>x===2).length===1&&count.every(x=>x<=2)){if(v.active!==1)throw Error("two-defect component");T.twoDefect++;}}
  const q=E.solve(C,n,Y,{nodes:0});E.replay(C,n,Y,q);if(q.status!=="UNKNOWN")throw Error("cap");T.caps++;T.sources++;
 }
 const chains=[];for(const k of [8,32,128,256]){const C=Array.from({length:k},(_,i)=>[3*i,3*i+1,3*i+2]);for(let i=0;i<k-1;i++)C.push([3*i,3*i+1,3*(i+1)+2]);const Y=Array.from({length:k-1},(_,i)=>k+i).concat(k-1),q=E.solve(C,3*k,Y,{nodes:10000,work:10000000});E.replay(C,3*k,Y,q);if(q.status!=="WITNESS"||Y.filter(j=>!q.W.includes(j)).length!==k-1)throw Error("chain");const v=E.component(C,3*k,Y,q.W);if(v.active!==1)throw Error("chain comp");chains.push({k,release:k-1,nodes:q.T.nodes,forced:q.T.forced,work:q.T.work});}
 // Connected original source, but disconnected symmetric difference:
 // one active two-defect component and one neutral replacement cycle.
 const C=[[0,1,2],[3,4,5],[0,1,5],[6,7,8],[9,10,11],[6,7,9],[8,10,11],[0,6,7]],Y=[2,1,3,4],W=[0,1,5,6],v=E.component(C,12,Y,W);
 if(v.active!==1||v.pieces.length!==2||v.W.join(",")!=="1,3,4,0")throw Error("strict neutral component deletion");
 return {T,chains,strictNeutral:{active:v.active,pieces:v.pieces.length,W:v.W}};
}
module.exports={controls};
if(require.main===module){const P=require("./check_pnp_bidi_exact_phase_demand_20261215.js");console.log(JSON.stringify(controls(require("./check_pnp_bidi_signed_component_exchange_20261215.js").engine(P),P)));}
