'use strict';
// Johl Brown / DASHI, ChatGPT assisted. Sparse row-span moment identities, original signed relative quotient; logical meters only. Classical polynomial calculus and sparse Gaussian elimination.
function momentCuts(n,rows,caps={}){
 const mod=x=>(x%3+3)%3,stop={},limit=caps.work??3e7,mem=caps.cells??5e6;
 let work=0,cells=0,generated=0,peak=0,cert=[],known=new Set(),mode=caps.mode??"local";
 const pay=(w,c=0)=>{if(!Number.isSafeInteger(w)||!Number.isSafeInteger(c)||w<0||c<0||w>limit-work||c>mem-cells)throw stop;work+=w;cells+=c};
 const done=(status,more={})=>({status,work,cells,generated,peak,cert,...more});
 function put(M,k,v){pay(1);let a=mod((M.get(k)??0)+v);if(a){if(!M.has(k))pay(0,1);M.set(k,a)}else M.delete(k)}
 const key=(i,j)=>Math.min(i,j)*n+Math.max(i,j),ends=k=>[Math.floor(k/n),k%n];
 function norm(row){let a=row[0]?.[1]??1;return row.map(([i,b])=>[i,mod(a*b)])}
 function rowKey(row){let k=row.map(([i,a])=>i+":"+a).join(",");pay(1+k.length);return k}
 function proof(A,C,a){
  const R=new Map();for(const [k,b] of A){if(k===-1)put(R,a,b);else {let [i,j]=ends(k);if(i!==a&&j!==a)return;put(R,i===a?j:i,b)}}
  let row=[...R].sort((a,b)=>{pay(1);return a[0]-b[0]});if(!row.length)return;
  let s=row[0][1];row=norm(row);let k=rowKey(row);if(known.has(k))return;
  pay(1+C.size+row.length,1+3*C.size+2*row.length);known.add(k);
  cert.push({anchor:a,row,terms:[...C].map(([k,b])=>[Math.floor(k/n),k%n,mod(s*b)])});
 }
 try{
  if(!Number.isSafeInteger(n)||n<0||!Number.isSafeInteger(n*n)||!Number.isSafeInteger(n*rows.length)||!["local","full"].includes(mode))throw Error("source");
  for(let row of rows){let last=-1;pay(1+row.length);for(const [i,b] of row){if(!Number.isSafeInteger(i)||i<=last||i>=n||i<0||(b!==1&&b!==2))throw Error("row");last=i}known.add(rowKey(norm(row)))}
  function sweep(anchor){
   const E=new Map();
   const priority=k=>k===-1?2*n*n:anchor!==null&&ends(k).includes(anchor)?n*n+k:k;
   function ingest(r,j){
    pay(1);generated++;let A=new Map(),C=new Map();put(C,r*n+j,1);
    for(const [i,a] of rows[r])put(A,i===j?-1:key(i,j),a);
    while(A.size){
     let k=null;for(let v of A.keys()){pay(1);if(k===null||priority(v)<priority(k))k=v}
     let b=A.get(k);if(E.has(k)){let e=E.get(k);for(let [v,c] of e.A)put(A,v,-b*c);for(let [v,c] of e.C)put(C,v,-b*c);continue}
     if(k===-1){pay(1+C.size,1+3*C.size);return {terms:[...C].map(([v,c])=>[Math.floor(v/n),v%n,mod(b*c)])}}
     for(let [v,c] of A){pay(1);A.set(v,mod(b*c))}for(let [v,c] of C){pay(1);C.set(v,mod(b*c))}
     E.set(k,{A,C});pay(1,1);peak=Math.max(peak,E.size);break;
    }
    return null
   }
   for(let r=0;r<rows.length;r++)for(let [j] of rows[r]){let bad=ingest(r,j);if(bad)return bad}
   if(mode==="full"&&anchor!==null)for(let r=0;r<rows.length;r++){const local=new Set(rows[r].map(t=>t[0]));pay(1+local.size);for(let j=0;j<n;j++){pay(1);if(local.has(j))continue;let bad=ingest(r,j);if(bad)return bad}}
   // Back eliminate so a forced star entry is not hidden behind earlier pivots.
   let order=[...E.keys()].sort((a,b)=>{pay(1);return priority(b)-priority(a)});
   for(let k of order){let e=E.get(k);for(let j of [...e.A.keys()]){pay(1);if(j===k||!E.has(j))continue;let b=e.A.get(j)??0;if(!b)continue;let f=E.get(j);for(let [v,c] of f.A)put(e.A,v,-b*c);for(let [v,c] of f.C)put(e.C,v,-b*c)}
    if(anchor!==null)proof(e.A,e.C,anchor);else {let pair=[...e.A.keys()].find(k=>k!==-1);if(pair!==undefined)for(let a of ends(pair))proof(e.A,e.C,a)}
   }return null
  }
  let bad=sweep(null);if(bad)return done("EMPTY",{contradiction:bad});
  if(mode==="full"){const anchors=caps.anchors??Array.from({length:n},(_,i)=>i);for(let a of anchors){if(!Number.isInteger(a)||a<0||a>=n)throw Error("anchor");bad=sweep(a);if(bad)return done("EMPTY",{contradiction:bad})}}
  return done("RESIDUAL")
 }catch(e){if(e!==stop)throw e;return done("UNKNOWN")}
}

function replayMoments(n,rows,receipt,caps={}){
 const mod=x=>(x%3+3)%3,stop={},bad={},limit=caps.work??3e7,mem=caps.cells??5e6;let work=0,cells=0;
 const pay=(w,c=0)=>{if(!Number.isSafeInteger(w)||!Number.isSafeInteger(c)||w<0||c<0||w>limit-work||c>mem-cells)throw stop;work+=w;cells+=c},ck=b=>{if(!b)throw bad};
 const done=(status,more={})=>({status,work,cells,...more});
 function put(A,i,j,b){let k=i===j?"d":Math.min(i,j)+","+Math.max(i,j);pay(1+k.length);let a=mod((A.get(k)??0)+b);if(a){if(!A.has(k))pay(0,1+k.length);A.set(k,a)}else A.delete(k)}
 function combine(terms){ck(Array.isArray(terms)&&terms.length>0);let A=new Map(),seen=new Set();for(let t of terms){pay(1);ck(Array.isArray(t)&&t.length===3);let [r,j,b]=t,k=r+","+j;ck(Number.isInteger(r)&&r>=0&&r<rows.length&&Number.isInteger(j)&&j>=0&&j<n&&(b===1||b===2)&&!seen.has(k));seen.add(k);for(let [i,a] of rows[r])put(A,i,j,a*b)}return A}
 try{
  ck(Number.isSafeInteger(n)&&n>=0&&Array.isArray(rows)&&Array.isArray(receipt.cert));
  for(let r of rows){let last=-1;for(let [i,a] of r){pay(1);ck(Number.isInteger(i)&&i>last&&i<n&&(a===1||a===2));last=i}}
  let cuts=[];for(let c of receipt.cert){let a=c.anchor;ck(Number.isInteger(a)&&a>=0&&a<n&&Array.isArray(c.row)&&c.row.length>0);let A=combine(c.terms),last=-1;
   for(let [i,b] of c.row){ck(Number.isInteger(i)&&i>last&&i<n&&(b===1||b===2));last=i;put(A,i,a,-b)}ck(A.size===0);pay(1+c.row.length,1+2*c.row.length);cuts.push(c.row)}
  if(receipt.status==="EMPTY"){let A=combine(receipt.contradiction.terms);ck(A.size===1&&A.get("d")===1);return done("VERIFIED_EMPTY",{cuts})}
  ck(receipt.status==="RESIDUAL"||receipt.status==="UNKNOWN");return done("VERIFIED_RESIDUAL",{cuts})
 }catch(e){if(e===stop)return done("UNKNOWN");if(e===bad||e instanceof TypeError)return done("REJECTED");throw e}
}

function signedQuotient(n,rows,cuts,K,caps={}){
 const mod=x=>(x%3+3)%3,stop={},limit=caps.work??3e7,mem=caps.cells??5e6;let work=0,cells=0;
 const pay=(w,c=0)=>{if(!Number.isSafeInteger(w)||!Number.isSafeInteger(c)||w<0||c<0||w>limit-work||c>mem-cells)throw stop;work+=w;cells+=c};
 const done=(status,more={})=>({status,work,cells,...more});
 try{
  pay(1+n,3*n);let par=Array.from({length:n},(_,i)=>i),sign=Array(n).fill(1),size=Array(n).fill(1),merges=0;
  function find(i){let a=1;while(par[i]!==i){pay(1);a=mod(a*sign[i]);i=par[i]}return [i,a]}
  for(let r of [...rows,...cuts]){pay(1+r.length);if(r.length===1)return done("EMPTY",{reason:"singleton consequence",merges});if(r.length!==2)continue;
   let [[i,a],[j,b]]=r,[u,s]=find(i),[v,t]=find(j),rel=mod(-a*b*s*t);
   if(u===v){if(rel!==1)return done("EMPTY",{reason:"relative cycle",merges});continue}
   if(size[u]<size[v])[u,v]=[v,u];par[v]=u;sign[v]=rel;size[u]+=size[v];merges++;
  }
  let ids=new Map(),owner=Array.from({length:n},(_,i)=>{pay(1);let [u,s]=find(i);if(!ids.has(u))ids.set(u,ids.size);return [ids.get(u),s]});pay(0,2*n);
  let R=[],seen=new Set();for(let r of [...rows,...cuts]){let M=new Map();for(let [i,a] of r){pay(1);let [j,s]=owner[i],v=mod((M.get(j)??0)+a*s);if(v){if(!M.has(j))pay(0,1);M.set(j,v)}else M.delete(j)}let z=[...M].sort((a,b)=>{pay(1);return a[0]-b[0]});if(!z.length)continue;if(z.length===1)return done("EMPTY",{reason:"quotient singleton",merges});let s=z[0][1];z=z.map(([i,a])=>[i,mod(a*s)]);let key=z.map(t=>t.join(":")).join(",");pay(1+key.length);if(!seen.has(key)){pay(0,1+2*z.length+key.length);seen.add(key);R.push(z)}}
  const q=K.hyperfabricAcquire(ids.size,R,{...caps,goal:"witness",width:caps.width??8,work:limit-work,cells:mem-cells});pay(q.work,q.cells);
  if(q.status!=="WITNESS")return done(q.status,{merges,dimension:ids.size,reason:"signed delegate"});
  let word=owner.map(([i,s])=>mod(s*q.word[i]));pay(n,n);for(let r of [...rows,...cuts]){pay(1+r.length);if(mod(r.reduce((s,[i,a])=>s+a*word[i],0)))throw Error("source replay")}
  if(!word.every(x=>x===1||x===2))throw Error("support");return done("WITNESS",{word,merges,dimension:ids.size})
 }catch(e){if(e!==stop)throw e;return done("UNKNOWN")}
}

function portfolio(n,F,K,P,Q,R,caps={}){
 const mod=x=>(x%3+3)%3,limit=caps.work??3e7,mem=caps.cells??5e6;let work=0,cells=0,route="source",a,v,q;
 const pay=(w,c)=>{if(!Number.isSafeInteger(w)||!Number.isSafeInteger(c)||w<0||c<0||w>limit-work||c>mem-cells)return false;work+=w;cells+=c;return true};
 const done=(status,more={})=>({status,work,cells,route,contraction:a?.status,verification:v?.status,cuts:v?.cuts?.length??0,merges:q?.merges??0,...more});
 let S=K.compile(n,F,limit);if(!pay(S.work,0)||S.status!=="SYSTEM")return done("UNKNOWN");
 let rows=[];for(let r of S.rows){if(!pay(2+r.terms.length,2+2*r.terms.length))return done("UNKNOWN");let a=r.terms.map(t=>t.slice()),h=mod(-r.target-a.reduce((s,[,b])=>s+b,0));if(h)a.push([S.variables,h]);rows.push(a)}
 let m=S.variables+1,share=caps.preShare??0.25;
 a=(caps.mode==='triad'?triadCuts:momentCuts)(m,rows,{...caps,mode:caps.mode??"local",work:Math.floor((limit-work)*share),cells:Math.floor((mem-cells)*share)});if(!pay(a.work,a.cells))throw Error("moment charge");
 v=replayMoments(m,rows,a,{work:Math.floor((limit-work)*share),cells:Math.floor((mem-cells)*share)});if(!pay(v.work,v.cells))throw Error("replay charge");
 if(v.status==="VERIFIED_EMPTY"){route="sparse-moment-certificate";return done("EMPTY",{certificate:a})}
 function finish(word){let charge=1+S.variables+12*S.gates.length+F.reduce((s,r)=>s+1+r.length,0)+S.rows.reduce((s,r)=>s+1+r.terms.length,0);if(!pay(charge,S.variables))return done("UNKNOWN");let x=K.codeReopen(S,word),model=x.slice(0,n);if(!K.originalWitness(S,model)||!K.lift(S,model).every((v,i)=>v===x[i]))throw Error("literal replay");return done("WITNESS",{model})}
 if(v.status==="VERIFIED_RESIDUAL"&&v.cuts.length){route="sparse-moment-quotient";q=signedQuotient(m,rows,v.cuts,K,{...caps,work:Math.floor((limit-work)/2),cells:Math.floor((mem-cells)/2)});if(!pay(q.work,q.cells))throw Error("quotient charge");if(q.status==="WITNESS")return finish(q.word);if(q.status==="EMPTY")return done("EMPTY",{negative:"semantic quotient, not terminal receipt"})}
 route="original-signed-fallback";let z=K.hyperfabricSource(S,{...caps,width:caps.width??8,goal:"witness",work:limit-work,cells:mem-cells});if(z.work===undefined)return done("UNKNOWN");if(!pay(z.work,z.cells??0))throw Error("fallback charge");return done(z.status,z.status==="WITNESS"?{model:z.model}:{})
}

function campaign(K,G){
 const caps={work:3e7,cells:5e6,width:8},L=[[1,0,2,0,1],[1,2,0,2,1],[1,2,2,2,2],[0,1,2,2,1],[1,1,2,0,2],[1,0,1,2,1],[1,2,1,0,0]],dense=L.map((r,i)=>[...r,...L.map((_,j)=>i===j?2:0)]),H=dense.map(r=>r.flatMap((b,i)=>b?[[i,b]]:[]));
 let local=momentCuts(12,H,caps),full=momentCuts(12,H,{...caps,mode:"full"}),verify=replayMoments(12,H,full,caps);
 if(verify.status==="REJECTED")throw Error("fixture");let q=signedQuotient(12,H,verify.cuts,K,caps);if(verify.status!=="VERIFIED_EMPTY"&&q.status!=="EMPTY")throw Error("negative fixture");
 let seed=369118,rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n,stats={systems:0,points:0,cuts:0,empty:0,quotientEmpty:0,witness:0,unknown:0,full:0};
 for(let n=1;n<=8;n++)for(let t=0;t<50;t++){let H=Array.from({length:rnd(7)},()=>Array.from({length:n},(_,i)=>[i,rnd(3)]).filter(x=>x[1])),a=momentCuts(n,H,{...caps,mode:t%2?"full":"local"}),v=replayMoments(n,H,a,caps);if(v.status==="REJECTED"||v.status==="UNKNOWN")throw Error("replay");let want=false;const sat=(R,x)=>R.every(r=>r.reduce((s,[i,b])=>s+b*x[i],0)%3===0);
  for(let j=0;j<2**n;j++){stats.points++;let x=Array.from({length:n},(_,i)=>1+(j>>i&1));if(sat(H,x))want=true;if(v.status!=="VERIFIED_EMPTY"&&sat(H,x)!==sat([...H,...v.cuts],x))throw Error("cut preservation")}
  if(v.status==="VERIFIED_EMPTY"){if(want)throw Error("false empty");stats.empty++}else{let q=signedQuotient(n,H,v.cuts,K,caps);if(q.status!=="UNKNOWN"&&(q.status==="WITNESS")!==want)throw Error("quotient oracle");stats[q.status==="WITNESS"?"witness":q.status==="EMPTY"?"quotientEmpty":"unknown"]++}
  stats.cuts+=v.cuts.length;stats.systems++;stats.full+=t%2;
 }
 const C=Array.from({length:8},(_,i)=>[1,2,3].map((v,j)=>i>>j&1?-v:v));let cnf={cases:0,work:0,baseWork:0,cells:0,baseCells:0,routes:{},cuts:0,merges:0};
 for(let mask=0;mask<256;mask++){let F=C.filter((_,i)=>mask>>i&1),a=portfolio(3,F,K,null,null,null,caps),S=K.compile(3,F,caps.work),b=K.hyperfabricSource(S,{...caps,work:caps.work-S.work,goal:"witness"}),want=Array.from({length:8},(_,j)=>[j&1,j>>1&1,j>>2&1]).some(x=>K.originalWitness(S,x));if(a.status!==(want?"WITNESS":"EMPTY"))throw Error("CNF");cnf.cases++;cnf.work+=a.work;cnf.baseWork+=b.work+S.work;cnf.cells+=a.cells;cnf.baseCells+=b.cells;cnf.routes[a.route]=(cnf.routes[a.route]??0)+1;cnf.cuts+=a.cuts;cnf.merges+=a.merges}
 const tamper=JSON.parse(JSON.stringify(full));if(tamper.cert.length)tamper.cert[0].terms[0][2]=3-tamper.cert[0].terms[0][2];else tamper.contradiction.terms[0][2]=3-tamper.contradiction.terms[0][2];if(replayMoments(12,H,tamper,caps).status!=="REJECTED")throw Error("tamper");
 return {stats,cnf,fixture:{local:{status:local.status,work:local.work,cuts:local.cert.length},full:{status:full.status,work:full.work,cuts:full.cert.length},verify:verify.status,replayWork:verify.work,quotient:q.status},tamper:"REJECTED"}
}
function triadCuts(n,rows,caps={}){
 const mod=x=>(x%3+3)%3,limit=caps.work??3e7,mem=caps.cells??5e6,stop={};let work=0,cells=0,cert=[],known=new Set();
 const pay=(w,c=0)=>{if(w>limit-work||c>mem-cells)throw stop;work+=w;cells+=c};
 const done=status=>({status,work,cells,cert,generated:0,peak:0});
 try{
  if(!Number.isSafeInteger(n)||n<0||!Number.isSafeInteger(limit)||limit<0||!Number.isSafeInteger(mem)||mem<0)throw Error("caps");
  pay(1+n+rows.length);
  for(let r=0;r<rows.length;r++){let row=rows[r],last=-1;pay(1+row.length);for(let [i,a] of row){if(!Number.isInteger(i)||i<=last||i>=n||(a!==1&&a!==2))throw Error("source");last=i}
   if(row.length!==3)continue;let [[i,a],[j,b],[k,c]]=row;
   for(let [v,s,w,t] of [[j,b,k,c],[k,c,j,b]]){let cut=[[i,1],[v,mod(-a*s)]],key=cut.map(z=>z.join(":")).join(",");pay(1+key.length);if(known.has(key))continue;
    pay(6,1+key.length+4+9);known.add(key);cert.push({anchor:i,row:cut,terms:[[r,i,a],[r,v,s],[r,w,mod(-t)]]});
   }
  }return done("RESIDUAL")
 }catch(e){if(e!==stop)throw e;return done("UNKNOWN")}
}
function debtCampaign(G,K){
 const C=Array.from({length:8},(_,i)=>[1,2,3].map((v,j)=>i>>j&1?-v:v)),caps={work:3e7,cells:5e6,width:8,mode:"triad"};let stats={cases:0,points:0,witness:0,empty:0,unknown:0,baseUnknown:0,work:0,baseWork:0,seedChecks:0};
 for(let mask=0;mask<256;mask++){let F=C.filter((_,i)=>mask>>i&1),Q=[...F.map(c=>[-4,...c]),[4]],S=K.compile(4,Q,caps.work),a=G.portfolio(4,Q,K,null,null,null,caps),b=K.hyperfabricSource(S,{...caps,work:caps.work-S.work,goal:"witness"});let yes=false;
  for(let i=0;i<8;i++){let x=[i&1,i>>1&1,i>>2&1];let want=F.every(c=>c.some(l=>x[Math.abs(l)-1]===Number(l>0)));yes||=want;stats.points++;let defect=Q.filter(c=>!c.some(l=>[...x,0][Math.abs(l)-1]===Number(l>0))).length;if(defect!==1||K.originalWitness(S,[...x,1])!==want)throw Error("debt");stats.seedChecks++}
  if(a.status!=="UNKNOWN"&&(a.status==="WITNESS")!==yes)throw Error("debt decision");
  if(a.status==="WITNESS"&&(a.model[3]!==1||!F.every(c=>c.some(l=>a.model[Math.abs(l)-1]===Number(l>0)))))throw Error("debt pull");
  stats.cases++;stats[a.status.toLowerCase()]++;stats.baseUnknown+=+(b.status==="UNKNOWN");stats.work+=a.work;stats.baseWork+=b.work+S.work;
 }return stats
}
module.exports={momentCuts,replayMoments,signedQuotient,portfolio,campaign,triadCuts,debtCampaign};
if(require.main===module)console.log(JSON.stringify(campaign(require('./check_pnp_f3_functional_motif_20261208.js')),null,2));
