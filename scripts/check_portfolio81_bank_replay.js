// Johl Brown / DASHI, ChatGPT-assisted. #1548 db2c8ba residual DAG replay; exact incremental bank guards, synthetic explicit inventories. Logical edge checks only.
function suite(){
 let seed=36981;const rng=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)},ok=(b,m)=>{if(!b)throw Error(m)};
 let c={sources:0,updates:0,records:0,fullChecks:0,incrementalChecks:0,accepted:0,rejected:0,oracleChecks:0,changed:0};
 for(let trial=0;trial<400;trial++){
  let n=3+3*rng(3),m=3+rng(15),all=(1<<n)-1,C=[];
  for(let i=0;i<m;i++){let x=0;while(x.toString(2).replace(/0/g,"").length<3)x|=1<<rng(n);C.push(x)}
  let bank=Array.from({length:m},()=>rng(2)===1),records=[],lookup=new Map();
  // Complete residual proof inventory under the initial bank, not a search speed claim.
  let truth=Array(1<<n).fill(false);truth[0]=true;
  for(let U=1;U<=all;U++){
    let pivot=U&-U,J=C.map((x,i)=>i).filter(i=>bank[i]&&(C[i]&U)===C[i]&&(C[i]&pivot));
    truth[U]=J.some(j=>truth[U^C[j]]);
    if(!truth[U]){lookup.set(U,records.length);records.push({U,pivot})}
  }
  // Source-global bank conditions: dependencies point only to smaller residuals.
  let rev=records.map(()=>[]),byCol=Array.from({length:m},()=>[]);
  records.forEach((r,i)=>{r.edges=[];for(let j=0;j<m;j++)if((C[j]&r.U)===C[j]&&(C[j]&r.pivot)){let h=lookup.get(r.U^C[j]);r.edges.push([j,h]);byCol[j].push(i);if(h!==undefined)rev[h].push(i)}});
  let live=Array(records.length).fill(true);
  function value(i,L,counter){for(let[j,h]of records[i].edges){c[counter]++;if(bank[j]&&(h===undefined||!L[h]))return false}return true}
  function full(){let L=[];for(let i=0;i<records.length;i++)L.push(value(i,L,"fullChecks"));return L}
  ok(full().every(Boolean),"initial inventory");
  for(let step=0;step<12;step++){
    let j=rng(m);bank[j]=!bank[j];let dirty=new Set(byCol[j]);
    // Topological dirty propagation, not a scan of every record.
    while(dirty.size){let i=Infinity;for(let q of dirty)if(q<i)i=q;dirty.delete(i);let v=value(i,live,"incrementalChecks");if(v!==live[i]){live[i]=v;c.changed++;rev[i].forEach(h=>dirty.add(h))}}
    let L=full();ok(L.every((v,i)=>v===live[i]),"incremental equivalence");
    // Independent exact reachability oracle for the new bank.
    let T=Array(1<<n).fill(false);T[0]=true;for(let U=1;U<=all;U++){let p=U&-U;T[U]=C.some((x,i)=>bank[i]&&(x&U)===x&&(x&p)&&T[U^x])}
    records.forEach((r,i)=>{c.oracleChecks++;if(live[i]){ok(!T[r.U],"sound replay");c.accepted++}else c.rejected++});
    c.updates++;
  }c.records+=records.length;c.sources++;
 }
 return c
}
console.log(JSON.stringify(suite(),null,2));
