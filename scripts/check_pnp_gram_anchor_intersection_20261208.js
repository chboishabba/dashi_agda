'use strict';
// Johl Brown / DASHI, ChatGPT-assisted. §116: necessary anchor-image intersection, exact signed witness preservation. Logical counters only; no default receiver change.
function anchorContract(H,n,caps={}){
 const mod=x=>(x%3+3)%3, stop={},limit=caps.work??30000000,cellLimit=caps.cells??5000000;
 let work=0,cells=0,trace=[];
 const pay=(w,c=0)=>{if(!Number.isSafeInteger(w)||!Number.isSafeInteger(c)||w<0||c<0||w>limit-work||c>cellLimit-cells)throw stop;work+=w;cells+=c};
 const result=(status,more={})=>({status,work,cells,trace,...more});
 function rr(A,d){
  pay((A.length+1)*(d+1),(A.length+1)*(d+1));
  A=A.map(r=>r.map(mod));const p=[];
  for(let j=0;j<d&&p.length<A.length;j++){
   let i=p.length;while(i<A.length&&!A[i][j]){pay(1);i++}pay(1);if(i===A.length)continue;
   let h=p.length;[A[h],A[i]]=[A[i],A[h]];let s=A[h][j];pay(d);A[h]=A[h].map(x=>mod(s*x));
   for(let i=0;i<A.length;i++){pay(1);if(i!==h&&A[i][j]){let a=A[i][j];pay(d);A[i]=A[i].map((x,l)=>mod(x-a*A[h][l]))}}
   p.push(j)
  }return {A,p};
 }
 function nullBasis(A,d){
  let R=rr(A,d),P=new Set(R.p),f=Array.from({length:d},(_,j)=>j).filter(j=>!P.has(j));pay((d+1)*(f.length+1),(d+1)*(f.length+1));
  return f.map(j=>{let v=Array(d).fill(0);v[j]=1;R.p.forEach((a,i)=>v[a]=mod(-R.A[i][j]));return v})
 }
 function dot(a,b){pay(a.length+1);return mod(a.reduce((s,x,i)=>mod(s+x*b[i]),0))}
 function mv(A,x){pay(A.length,A.length);return A.map(a=>dot(a,x))}
 function transpose(C,d){pay((C.length+1)*(d+1),(C.length+1)*(d+1));return Array.from({length:d},(_,i)=>C.map(v=>v[i]))}
 try{
  if(!Number.isSafeInteger(n)||n<0||!H.every(r=>r.length===n&&r.every(x=>[0,1,2].includes(x))))throw Error("source");
  if(n===0)return result("WITNESS",{word:[]});
  let B=transpose(nullBasis(H,n),n);
  while(true){
   let k=B[0].length;pay(n*(k+1));if(!k||B.some(r=>r.every(x=>!x)))return result("EMPTY",{reason:"zero coordinate"});
   const keys=[];pay(k*(k+1),k*(k+1));for(let i=0;i<k;i++)for(let j=i;j<k;j++)keys.push([i,j]);
   const m=keys.length;pay(n*(m+1),n*(m+1));
   let A=B.map(b=>[...keys.map(([i,j])=>mod(b[i]*b[j]*(i===j?1:2))),1]),R=rr(A,m+1);
   if(R.p.includes(m))return result("EMPTY",{reason:"diagonal inconsistency"});
   let x=Array(m).fill(0);R.p.forEach((j,i)=>x[j]=R.A[i][m]);
   const D=nullBasis(A.map(a=>a.slice(0,m)),m);
   function column(v,a){pay(m+k,k);let c=Array(k).fill(0);keys.forEach(([i,j],l)=>{c[i]=mod(c[i]+v[l]*a[j]);if(i!==j)c[j]=mod(c[j]+v[l]*a[i])});return c}
   let constraints=[],minRank=k;
   for(const a of B){
    let C=[x,...D].map(v=>column(v,a)),word=mv(B,C[0]);
    if(word.every(Boolean)){if(!H.every(r=>dot(r,word)===0))throw Error("source replay");return result("WITNESS",{word})}
    let Q=nullBasis(C,k);minRank=Math.min(minRank,k-Q.length);constraints.push(...Q);
   }
   const T=nullBasis(constraints,k),q=T.length;trace.push({k,gramFree:D.length,minRank,q});
   if(q===k)return result("UNKNOWN",{basis:B,reason:"anchor fixed point"});
   if(q===0)return result("EMPTY",{reason:"joint anchor image zero"});
   pay(n*q,n*q);B=B.map(b=>T.map(t=>dot(b,t)));
  }
 }catch(e){if(e!==stop)throw e;return result("UNKNOWN",{reason:"budget"})}
}

function cnfAnchor(n,F,K,caps={}){
 const work=caps.work??30000000,cells=caps.cells??5000000,S=K.compile(n,F,work);
 if(S.status!=="SYSTEM")return {status:"UNKNOWN",reason:"compile",work:S.work,cells:0};
 const C=K.codeRows(S,cells);
 if(!C)return {status:"UNKNOWN",reason:"source inventory",work:S.work,cells:0};
 const inventory=(C.m+1)*(C.H.length+1);
 if(inventory>work-S.work)return {status:"UNKNOWN",reason:"source work",work:S.work,cells:inventory};
 const a=anchorContract(C.H,C.m,{work:work-S.work-inventory,cells:cells-inventory});a.work+=S.work+inventory;a.cells+=inventory;
 if(a.status==="WITNESS"){
  const charge=1+S.variables+12*S.gates.length+F.reduce((s,c)=>s+c.length+1,0)+S.rows.reduce((s,r)=>s+r.terms.length+1,0);
  if(charge>work-a.work||S.variables>cells-a.cells)return {...a,status:"UNKNOWN",word:undefined,reason:"replay budget"};
  a.work+=charge;a.cells+=S.variables;
  const z=K.codeReopen(S,a.word),bits=z.slice(0,n);
  if(!K.originalWitness(S,bits)||!K.lift(S,bits).every((v,i)=>v===z[i]))throw Error("CNF replay");a.model=bits;
 }return a
}

function campaign(K){
 const Ls=[[[1,0,2,0,1],[1,2,0,2,1],[1,2,2,2,2],[0,1,2,2,1],[1,1,2,0,2],[1,0,1,2,1],[1,2,1,0,0]],[[1,0,2,2,1],[1,2,0,2,0],[0,2,2,2,2],[2,1,0,2,1],[1,1,1,2,1]]];
 let fixtures=Ls.map(L=>anchorContract(L.map((r,i)=>[...r,...L.map((_,j)=>i===j?2:0)]),5+L.length));
 if(fixtures[0].status!=="EMPTY"||fixtures[1].status==="EMPTY")throw Error("fixture");
 let stats={};if(K){const C=Array.from({length:8},(_,i)=>[1,2,3].map((v,j)=>(i>>j&1)?-v:v));for(let m=0;m<256;m++){let F=C.filter((_,i)=>m>>i&1),a=cnfAnchor(3,F,K);let want=Array.from({length:8},(_,j)=>[j&1,j>>1&1,j>>2&1]).some(b=>F.every(c=>c.some(l=>b[Math.abs(l)-1]===Number(l>0))));if(a.status!=="UNKNOWN"&&(a.status==="WITNESS")!==want)throw Error("CNF oracle");stats[a.status]=(stats[a.status]??0)+1;}}
 return {fixtures,stats}
}
module.exports={anchorContract,cnfAnchor,campaign};
if(require.main===module)console.log(JSON.stringify(campaign(require('./check_pnp_f3_functional_motif_20261208.js')),null,2));
