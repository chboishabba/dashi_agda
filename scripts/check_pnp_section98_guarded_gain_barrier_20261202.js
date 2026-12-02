// Section98: zero-hash guarded collision sector and independent resolution extraction.
function guardKernel(){
 const seq=n=>Array.from({length:n},(_,i)=>i),ck=(x,m)=>{if(!x)throw Error(m||"guard")},norm=c=>[...new Set(c)].sort((a,b)=>a-b);
 function guard(G,m){let n=m+2,F=G.map(c=>[-1,...c.map(l=>(Math.abs(l)+1)*Math.sign(l))]);for(let i=2;i<=n;i++)F.push([1,-i]);return {n,F,p:seq(n).map(()=>0)}}
 function php(h){let G=[];for(let i=0;i<=h;i++)G.push(seq(h).map(j=>i*h+j+1));for(let j=0;j<h;j++)for(let a=0;a<=h;a++)for(let b=a+1;b<=h;b++)G.push([-(a*h+j+1),-(b*h+j+1)]);return {G,m:h*(h+1)}}
 // Independent resolution extractor on G, not on a simplified surrogate.
 // Every returned clause is falsified by the current partial assignment.
 function extract(G,m,audit){
  let rows=G.map(c=>({c:norm(c),source:true})),A=new Map(),calls=0,units=0,local=0,skipped=0;
  function falseLit(l){return A.has(Math.abs(l))&&A.get(Math.abs(l))!==Number(l>0)}
  function residual(){return G.map((c,i)=>({i,c:c.filter(l=>!A.has(Math.abs(l))),sat:c.some(l=>A.has(Math.abs(l))&&!falseLit(l))})).filter(r=>!r.sat)}
  function join(i,a,b){let x=rows[a].c,y=rows[b].c;if(!x.includes(i))return a;if(!y.includes(-i))return b;let c=norm(x.filter(l=>l!==i).concat(y.filter(l=>l!==-i)));ck(c.every(falseLit),"resolvent falsified");let z=rows.length;rows.push({c,a,b,p:i});return z}
  function split(i,f,g){ck(!A.has(i));A.set(i,0);let a=f();ck(rows[a].c.every(falseLit));A.set(i,1);let b=g();ck(rows[b].c.every(falseLit));A.delete(i);return join(i,a,b)}
  function solveSmall(R){let parent=new Map();function root(i){if(!parent.has(i))parent.set(i,i);while(parent.get(i)!==i)i=parent.get(i);return i}
   for(let {c} of R){let I=c.map(Math.abs);if(!I.length)continue;let j=root(I[0]);for(let i of I)parent.set(root(i),j)}
   let groups=new Map();for(let i of parent.keys()){let j=root(i);if(!groups.has(j))groups.set(j,[]);groups.get(j).push(i)}
   for(let I of groups.values())if(I.length<=5){let S=new Set(I),C=R.filter(r=>S.has(Math.abs(r.c[0])));if(seq(2**I.length).every(x=>C.some(r=>r.c.every(l=>Number(l>0)!==(x>>I.indexOf(Math.abs(l))&1))))){
     local++;function go(j){let c=G.findIndex(c=>c.every(falseLit));if(c>=0)return c;ck(j<I.length,"small leaf");return split(I[j],()=>go(j+1),()=>go(j+1))}return go(0)
   }}throw Error("unjustified closed leaf")
  }
  function go(id){calls++;let R=residual(),bad=R.find(r=>!r.c.length);if(bad)return bad.i;let u=R.find(r=>r.c.length===1);
   if(u){let l=u.c[0],i=Math.abs(l);units++;return l>0?split(i,()=>u.i,()=>go(id)):split(i,()=>go(id),()=>u.i)}
   let z=audit.nodes[id];ck(z,"missing node");
   if(z.state==="closed")return solveSmall(R);
   ck(z.state==="split"&&z.children.length===2,"unpaid leaf");
   let i=z.split-1; // original x vars in guarded pair have 1-based labels 2..m+1.
   const child=b=>z.children.find(j=>audit.nodes[j].branch===b);
   if(i<1||i>m){skipped++;return go(child(z.split===1?1:0))}
   if(A.has(i)){skipped++;return go(child(A.get(i)))}
   return split(i,()=>go(child(0)),()=>go(child(1)))
  }
  let last=go(audit.root);ck(!rows[last].c.length,"empty root");
  // Independent literal resolution checker, with no search-trace access.
  for(let i=G.length;i<rows.length;i++){let z=rows[i];ck(z.a<i&&z.b<i&&rows[z.a].c.includes(z.p)&&rows[z.b].c.includes(-z.p));ck(JSON.stringify(z.c)===JSON.stringify(norm(rows[z.a].c.filter(l=>l!==z.p).concat(rows[z.b].c.filter(l=>l!==-z.p)))),"resolution check")}
  return {steps:rows.length-G.length,calls,units,local,skipped,empty:last}
 }
 return {guard,php,extract}
}
function campaign(K,M,G){
 const ck=(x,m)=>{if(!x)throw Error(m||"check")},seq=n=>Array.from({length:n},(_,i)=>i);let cases=[],proved=0,refused=0,modelChecks=0;
 // Each G has no witness (PHP by pigeon count); the full guarded source
 // has its all-zero anchor. SAT controls have a free clone bit.
 for(let h of [1,2,3,4,5,6]){
  let {G:F,m}=G.php(h),z=G.guard(F,m),p=z.p,n=z.n,L=BigInt(n+1),a={nodes:[]},B=new M.Work(10000000),q;
  try{q=K.adaptiveObserve(z.F,n,1,p,[],8192,B,false,a)}catch(e){if(!(e instanceof M.Refusal))throw e;q=null}
  ck(z.F.every(c=>c.some(l=>l<0)),"anchor");
  if(m<=12){let count=0;for(let x=0;x<2**n;x++){modelChecks++;if(M.valid(z.F,BigInt(x)))count++}ck(count===1)}
  let proof=null;if(q&&q.choose.includes(0)){ck(q.choose.length===1,"only zero");proof=G.extract(F,m,a);proved++}else refused++;
  let bypass=K.portfolio(z.F,n,1,new M.Work(10000000),true,true);ck(bypass.status==='WITNESS'&&bypass.witness==='0'&&M.valid(z.F,0n)&&bypass.steps===0);cases.push({h,m,variables:n,clauses:z.F.length,bypassWork:bypass.work,status:proof?"ADMITTED":"UNKNOWN",work:B.cap-B.left,choices:q?.choose??[],nodes:a.nodes.length,live:a.nodes.filter(x=>x.state==="live").length,proof});
 }
 for(let F of [[[1]],[[1],[-1]],[[1,2],[-1,2],[1,-2],[-1,-2]],[]]){
  let m=F.flat().reduce((a,b)=>Math.max(a,Math.abs(b)),1),z=G.guard(F,m),q=K.values(z.F,z.n,1,z.p,[]),count=seq(2**z.n).filter(x=>M.valid(z.F,BigInt(x))).length;
  ck(count===1||count>=3);let psi=BigInt(count*(2-count));ck(q.den===1n&&q.v[0]===2n*psi&&q.v[1]===-psi&&q.v[2]===-psi);let a={nodes:[]},B=new M.Work(10000000),r=K.adaptiveObserve(z.F,z.n,1,z.p,[],1024,B,false,a);ck(r.choose.length&&r.choose.includes(0)===(count===1));if(count===1){G.extract(F,m,a);proved++}
 }
 let zero=K.portfolio([[1]],1,1,new M.Work(0),true,true);ck(zero.status==='UNKNOWN');let notZero=K.portfolio([[1]],1,8,new M.Work(100000),true,true);ck(notZero.status!=='WITNESS'||M.valid([[1]],BigInt(notZero.witness)));return {cases,proved,refused,modelChecks,zeroBudget:zero.status}
}
module.exports=guardKernel();
module.exports.campaign=campaign;
if(require.main===module)console.log(JSON.stringify(campaign(require('./check_pnp_section94_weighted_sector_20261202.js'),require('./check_pnp_mixed_source_certificate_20261129.js'),module.exports),null,2));
