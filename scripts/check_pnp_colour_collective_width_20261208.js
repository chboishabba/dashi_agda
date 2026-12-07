// Johl Brown / DASHI. Exact false-twin colour support quotient and uncompressed collective boundary obstruction. Classical neighbourhood diversity and graphic matroid rank.
function twinAcquire(){
 const ck=(b,m)=>{if(!b)throw Error(m)};
 function quotient(n,E){
  ck(Number.isSafeInteger(n)&&n>=1&&Array.isArray(E),"source");
  const N=Array.from({length:n},()=>new Set());
  for(let e of E){ck(Array.isArray(e)&&e.length===2&&e.every(v=>Number.isSafeInteger(v)&&v>=0&&v<n)&&e[0]!==e[1],"edge");let [u,v]=e;N[u].add(v);N[v].add(u)}
  let groups=[],by=new Map(),owner=[];
  for(let v=0;v<n;v++){let key=[...N[v]].sort((a,b)=>a-b).join(",");if(!by.has(key)){by.set(key,groups.length);groups.push([])}let i=by.get(key);groups[i].push(v);owner[v]=i}
  let Q=[],seen=new Set();for(let [u,v] of E){let i=owner[u],j=owner[v];ck(i!==j,"independent class");let a=Math.min(i,j),b=Math.max(i,j),k=a+","+b;if(!seen.has(k)){seen.add(k);Q.push([a,b])}}
  // independently validate exact complete/empty interclass incidence
  for(let i=0;i<groups.length;i++)for(let j=i;j<groups.length;j++){let edge=seen.has(i+","+j);for(let u of groups[i])for(let v of groups[j])ck(N[u].has(v)===edge,"quotient incidence")}
  return {groups,owner,Q};
 }
 const pop=k=>Number(Boolean(k&1))+Number(Boolean(k&2))+Number(Boolean(k&4));
 const onto=(s,k)=>k===1?1n:k===2?2n**BigInt(s)-2n:3n**BigInt(s)-3n*2n**BigInt(s)+3n;
 function acquire(n,E,cap){
  ck(Number.isSafeInteger(cap)&&cap>=0,"cap");
  let work=0;const pay=k=>{if(k>cap-work)throw 0;work+=k};let q;
  try{
   // Precharge dense incidence validation and sort/key overhead conservatively
   // as abstract item operations, not elapsed machine instructions.
   pay(1+n*n+n*(E.length+1)+E.length);q=quotient(n,E);
   const {groups,owner,Q}=q,k=groups.length,adj=Array.from({length:k},()=>[]);
   Q.forEach(([u,v])=>{adj[u].push(v);adj[v].push(u)});
   let masks=Array(k).fill(0),count=0n,model=null,leaves=0;
   const weights=groups.map(g=>{pay(1+g.length);return Array.from({length:8},(_,m)=>m?onto(g.length,pop(m)):0n)});
   function go(i,w){pay(1);if(i===k){count+=w;leaves++;if(!model)model=owner.map(j=>[0,1,2].find(a=>masks[j]&(1<<a)));return}
    for(let m=1;m<8;m++){pay(1+adj[i].length);if(!weights[i][m]||adj[i].some(j=>j<i&&(m&masks[j])))continue;masks[i]=m;go(i+1,w*weights[i][m]);masks[i]=0}
   }
   go(0,1n);if(model)ck(E.every(([u,v])=>model[u]!==model[v]),"original witness");
   return {status:count?"WITNESS":"EMPTY",count:String(count),model,work,classes:k,leaves};
  }catch(e){if(e!==0)throw e;return {status:"UNKNOWN",work,classes:q?.groups.length}}
 }
 // Balanced edge cut: exact graphic rank and collective span intersection.
 function rank(n,E){let p=Array.from({length:n},(_,i)=>i);const root=i=>{while(i!==p[i])i=p[i];return i};let r=0;for(let [u,v] of E){let a=root(u),b=root(v);if(a!==b){p[a]=b;r++}}return r}
 function cut(n,A,B){return rank(n,A)+rank(n,B)-rank(n,[...A,...B])}
 function bip(k){return Array.from({length:k*k},(_,i)=>[Math.floor(i/k),k+i%k])}
 function campaign(){
  let graphs=0,points=0,balancedCuts=0,minima=[];
  for(let n=1;n<=5;n++){let P=[];for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)P.push([u,v]);
   for(let s=0;s<2**P.length;s++){let E=P.filter((_,i)=>s>>i&1),N=0;for(let j=0;j<3**n;j++){let z=j,x=Array.from({length:n},()=>{let a=z%3;z=Math.floor(z/3);return a});N+=Number(E.every(([u,v])=>x[u]!==x[v]));points++}let a=acquire(n,E,1000000);ck(BigInt(a.count)===BigInt(N),"exact quotient count");graphs++}
  }
  for(let k=2;k<=4;k++){let E=bip(k),m=E.length,lo=Infinity;for(let s=0;s<2**m;s++){let A=[],B=[];E.forEach((e,i)=>(s>>i&1?A:B).push(e));if(3*A.length<m||3*B.length<m)continue;let w=cut(2*k,A,B);ck(4*(rank(2*k,A)+1)**2>=16*A.length&&4*(rank(2*k,B)+1)**2>=16*B.length,"rank edge envelope");ck(4*(w+1)>=k,"width lower bound");lo=Math.min(lo,w);balancedCuts++}minima.push({k,min:lo})}
  let family=[];for(let k of [4,8,16,32,64,128]){let E=bip(k),a=acquire(2*k,E,100000000);ck(a.classes===2&&BigInt(a.count)===6n*2n**BigInt(k)-6n,"closed bipartite count");family.push({k,vertices:2*k,edges:E.length,widthLower:Math.max(0,Math.ceil(k/4-1)),count:a.count,work:a.work,classes:a.classes,leaves:a.leaves})}
  ck(acquire(8,bip(4),0).status==="UNKNOWN","cap");
  return {graphs,points,balancedCuts,minima,family,status:"PASS"}
 }
 return {quotient,acquire,rank,cut,bip,campaign}
}
if(typeof module!=="undefined"){module.exports=twinAcquire();if(require.main===module)console.log(JSON.stringify(module.exports.campaign(),null,2));}
