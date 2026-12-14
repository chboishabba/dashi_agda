'use strict';
// Johl Brown / DASHI, ChatGPT-assisted. Original signed capacity extension of propagated affine dual and existing joint matching/exterior dual owners. Classical primal simplex (numerical proposal only), fractional packing, clique inequalities. Exact integer original-source verification is authoritative. No total C1 or clock claim.
const P=require('./check_pnp_bidi_propagated_affine_dual_20261214.js');
function packing(n,C,pins,bank,limit=30000000,options={}){
 const m=C.length,stop=Symbol(),EPS=1e-9,W=1+Math.ceil(m/32);let work=0,pivots=0,cliques=0,passes=0,oddCuts=0;
 const pay=(v=1)=>{if(v>limit-work)throw stop;work+=v},out=(status,e={})=>({status,work,pivots,cliques,passes,oddCuts,...e}),ck=(v,s)=>{if(!v)throw Error(s)};
 try{
  pay(n+m);if(n%3||C.some(c=>c.length!==3))return out("OPEN");
  const P=new Set(pins),B=new Set(bank),free=bank.filter(j=>!P.has(j)),N=free.length,k=n/3,Paid=new Set(pins.flatMap(j=>C[j])),post=Array.from({length:n},()=>[]),allPost=Array.from({length:n},()=>[]),bits=C.map(c=>c.reduce((s,r)=>s|(1n<<BigInt(r)),0n));
  for(let j=0;j<m;j++)for(let r of C[j]){pay();allPost[r].push(j)}
  for(let a=0;a<N;a++)for(let r of C[free[a]]){pay();ck(!Paid.has(r),"closure not disjoint");post[r].push(a)}
  let constraints=[];for(let r=0;r<n;r++){pay();if(!Paid.has(r))constraints.push({row:r,local:post[r]})}
  function certify(y){
   for(let scale of [1,6,60,1000,1000000]){
    let weight=y.map(x=>Math.max(0,Math.ceil(x*scale-1e-7))),terms=[],coef=Array(m).fill(0),bound=0;pay(y.length+m);
    for(let i=0;i<constraints.length;i++){pay();let w=weight[i];if(!w)continue;let q=constraints[i],cols;
     if(q.row!==undefined){cols=allPost[q.row];terms.push({row:q.row,w})}
     else if(q.rows){let R=new Set(q.rows);cols=[];for(let j=0;j<m;j++){pay();if(C[j].filter(r=>R.has(r)).length>=2)cols.push(j)}terms.push({rows:q.rows,w})}
     else{cols=q.local.map(a=>free[a]);let set=new Set(cols);
      for(let j=0;j<m;j++){pay();if(set.has(j))continue;let ok=true;for(let h of cols){pay(W);if(!(bits[j]&bits[h])){ok=false;break}}if(ok){cols.push(j);set.add(j)}}
      terms.push({cols:cols.slice().sort((a,b)=>a-b),w});
     }
     bound+=w*(q.cap??1);for(let j of cols){pay();coef[j]+=w}
    }
    let valid=true;for(let j of free){pay();if(coef[j]<scale){valid=false;break}}if(!valid)continue;
    let extra=0,minus=[];for(let j=0;j<m;j++){pay();if(coef[j]>=scale)continue;if(!B.has(j))minus.push(j);else if(P.has(j))extra+=scale-coef[j];else throw Error("free deficit")}
    if(Number.isSafeInteger(bound+extra)&&bound+extra<k*scale)return {scale,terms,bound,extra,minus};
   }return null;
  }
  let state=null;
  function lp(){
   passes++;let M=constraints.length,L=N+1,tab,basic,non;
   if(options.warm&&state){
    ({tab,basic,non}=state);let obj=tab.pop();
    for(let i=basic.length;i<M;i++){
     let q=constraints[i],set=new Set(q.local),row=new Float64Array(L);pay(L);row[N]=q.cap??1;
     for(let j=0;j<N;j++){pay();row[j]=Number(set.has(non[j]))}
     for(let h=0;h<basic.length;h++){pay();if(!set.has(basic[h]))continue;pay(L);for(let j=0;j<N;j++)row[j]-=tab[h][j];row[N]-=tab[h][N]}
     tab.push(row);basic.push(N+i);
    }tab.push(obj);
   }else{
    tab=Array.from({length:M+1},()=>new Float64Array(L));basic=Array(M);non=Array.from({length:N},(_,i)=>i);
    pay((M+1)*L);for(let i=0;i<M;i++){basic[i]=N+i;tab[i][N]=constraints[i].cap??1;for(let a of constraints[i].local){pay();tab[i][a]=1}}tab[M].fill(-1,0,N);
   }
   function pivot(r,c){
    let R=tab[r],iv=1/R[c];pivots++;if(pivots>5000)return false;
    for(let i=0;i<=M;i++){pay();if(i===r)continue;let T=tab[i],v=T[c]*iv;if(Math.abs(v)>1e-14){pay(L);for(let j=0;j<L;j++)if(j!==c)T[j]-=R[j]*v;T[c]=-v}else T[c]=0}
    pay(L);for(let j=0;j<L;j++)if(j!==c)R[j]*=iv;R[c]=iv;[basic[r],non[c]]=[non[c],basic[r]];return true;
   }
   // Added valid cuts leave the old objective dual-feasible; restore
   // primal feasibility by dual simplex, without redoing the old pivots.
   if(options.warm&&state)for(;;){
    let r=-1;for(let i=0;i<M;i++){pay();if(tab[i][N]<-EPS&&(r<0||basic[i]<basic[r]))r=i}
    if(r<0)break;let c=-1,best=Infinity;for(let j=0;j<N;j++){pay();if(tab[r][j]>=-EPS)continue;let v=tab[M][j]/-tab[r][j];if(v<best-EPS||Math.abs(v-best)<=EPS&&(c<0||non[j]<non[c])){best=v;c=j}}
    if(c<0||!pivot(r,c))return null;
   }
   for(;;){
    let c=-1;for(let j=0;j<N;j++){pay();if(tab[M][j]<-EPS&&(c<0||tab[M][j]<tab[M][c]-EPS||Math.abs(tab[M][j]-tab[M][c])<=EPS&&non[j]<non[c]))c=j}
    if(c<0){let y=Array(M).fill(0),x=Array(N).fill(0);for(let j=0;j<N;j++){pay();if(non[j]>=N)y[non[j]-N]=tab[M][j]}if(options.primal||options.parityRounds){pay(M+N);for(let i=0;i<M;i++)if(basic[i]<N)x[basic[i]]=tab[i][N]}state={tab,basic,non};return {value:tab[M][N],y,x}}
    let r=-1,ratio=Infinity;for(let i=0;i<M;i++){pay();let a=tab[i][c];if(a<=EPS)continue;let t=tab[i][N]/a;if(t<ratio-EPS||Math.abs(t-ratio)<=EPS&&(r<0||basic[i]<basic[r])){r=i;ratio=t}}
    if(r<0||!pivot(r,c))return null;
   }
  }
  function accept(z,kind){
   if(!z)return null;
   if(options.primal||options.parityRounds){let chosen=pins.concat(free.filter((_,a)=>z.x[a]>.5)),a=Array(n).fill(0);pay(n+N+chosen.length);for(let j of chosen)for(let r of C[j]){pay();a[r]++}if(a.every(v=>v===1))return out("WITNESS",{chosen})}
   if(z.value<k-P.size-EPS){let q=certify(z.y);if(q)return out("CORE",{certificate:{scale:q.scale,terms:q.terms},minus:q.minus,kind,fractional:z.value})}
   return null;
  }
  let usedOdd=new Set();
  function oddSeparator(x){
   // Odd row subset R: summing exact integer rows and dividing by
   // two yields sum_j floor(|A_j intersect R|/2) x_j <= floor(|R|/2).
   // Search the GF(2) normal of heavy fractional support first.
   let unpaid=0n;for(let r=0;r<n;r++){pay();if(!Paid.has(r))unpaid|=1n<<BigInt(r)}
   let base=new Map(),W2=1+Math.ceil(n/32);
   const pc=v=>{let q=0;while(v){pay(W2);v&=v-1n;q^=1}return q};
   function insert(v,b){while(v){pay(W2);let h=v&-v,q=base.get(h);if(!q){base.set(h,{v,b});return true}v^=q.v;b^=q.b}return b===0}
   if(!insert(unpaid,1))return null;
   let order=free.map((_,i)=>i).filter(i=>x[i]>EPS).sort((a,b)=>{pay();return x[b]-x[a]||a-b}),failed=false;
   for(let i of order){pay();if(!insert(bits[free[i]],0)){failed=true;break}}
   // The first incompatible heavy-support equation is not inserted.
   let piv=[...base.keys()].sort((a,b)=>{pay(W2);return a>b?-1:a<b?1:0}),fs=[];
   for(let v=unpaid;v;v&=v-1n){pay(W2);let h=v&-v;if(!base.has(h))fs.push(h)}
   let best=null;
   for(let seed of [0n,...fs.slice(0,15)]){
    let mask=seed;for(let h of piv){let q=base.get(h);if(pc(q.v&mask)!==q.b)mask|=h}
    let key=mask.toString();if(usedOdd.has(key))continue;let rows=[];for(let v=mask;v;v&=v-1n){pay(W2);rows.push((v&-v).toString(2).length-1)}
    if(rows.length%2!==1||rows.length<3)continue;
    let R=new Set(rows),local=[],value=0;for(let i=0;i<N;i++){pay();if(C[free[i]].filter(r=>R.has(r)).length>=2){local.push(i);value+=x[i]}}
    let cap=(rows.length-1)/2,violation=value-cap;if(violation>EPS&&(!best||violation>best.violation))best={rows,local,cap,violation,key,failed};
   }
   return best;
  }
  let z=lp(),answer=accept(z,"row");if(answer)return answer;
  for(let t=0;t<(options.parityRounds??0)&&z&&z.value>=k-P.size-EPS;t++){
   let q=oddSeparator(z.x);if(!q)break;usedOdd.add(q.key);constraints.push(q);oddCuts++;
   z=lp();answer=accept(z,"parity");if(answer)return answer;
  }
  if(options.cliques===false)return out("OPEN");
  let adj=Array(N).fill(0n),bit=a=>1n<<BigInt(a),idx=x=>x.toString(2).length-1;
  for(let a=0;a<N;a++)for(let r of C[free[a]])for(let b of post[r]){pay(W);if(a!==b)adj[a]|=bit(b)}
  let seen=new Set(),max=options.maxCliques??128;
  outer:for(let a=0;a<N;a++)for(let b=a+1;b<N;b++){pay(W);if(!(adj[a]&bit(b)))continue;
   for(let v=adj[a]&adj[b]&~((bit(b)<<1n)-1n);v;v&=v-1n){pay(W);let c=idx(v&-v);if(bits[free[a]]&bits[free[b]]&bits[free[c]])continue;
    let S=bit(a)|bit(b)|bit(c),avail=adj[a]&adj[b]&adj[c];while(avail){pay(W);let h=avail&-avail,t=idx(h);S|=h;avail&=adj[t]}
    let key=S.toString();if(seen.has(key))continue;seen.add(key);let local=[];for(let v=S;v;v&=v-1n){pay(W);local.push(idx(v&-v))}constraints.push({local});cliques++;if(cliques>=max)break outer;
   }
  }
  if(cliques){z=lp();answer=accept(z,"clique");if(answer)return answer}
  return out("OPEN");
 }catch(e){if(e===stop)return out("UNKNOWN");throw e}
}

function verify(n,C,pins,bank,z){
 if(z.kind!=="capacity")return P.verify(n,C,pins,bank,z);
 if(z.status!=="CORE"||n%3||C.some(c=>c.length!==3)||!z.certificate)return false;
 const m=C.length,B=new Set(bank),A=new Set(pins),plus=new Set(z.plus),minus=new Set(z.minus);
 if(plus.size!==z.plus.length||minus.size!==z.minus.length||z.plus.some(j=>!A.has(j))||z.minus.some(j=>!Number.isInteger(j)||j<0||j>=m||B.has(j)))return false;
 const {scale,terms}=z.certificate;if(!Number.isSafeInteger(scale)||scale<=0||!Array.isArray(terms))return false;
 let coeff=Array(m).fill(0),bound=0,post=Array.from({length:n},()=>[]),v=Array(m).fill(-1);
 for(let j=0;j<m;j++)for(let r of C[j])post[r].push(j);
 for(let t of terms){if(!Number.isSafeInteger(t.w)||t.w<=0)return false;let cols;
  if(t.row!==undefined){if(!Number.isInteger(t.row)||t.row<0||t.row>=n)return false;cols=post[t.row]}
  else if(t.rows){if(!Array.isArray(t.rows)||t.rows.length%2!==1||t.rows.length<3||new Set(t.rows).size!==t.rows.length||t.rows.some(r=>!Number.isInteger(r)||r<0||r>=n))return false;let R=new Set(t.rows);cols=C.map((_,j)=>j).filter(j=>C[j].filter(r=>R.has(r)).length>=2)}
  else{cols=t.cols;if(!Array.isArray(cols)||!cols.length||new Set(cols).size!==cols.length||cols.some(j=>!Number.isInteger(j)||j<0||j>=m))return false;for(let a=0;a<cols.length;a++)for(let b=0;b<a;b++)if(!C[cols[a]].some(r=>C[cols[b]].includes(r)))return false}
  bound+=t.w*(t.rows?(t.rows.length-1)/2:1);for(let j of cols)coeff[j]+=t.w;
 }
 if(!Number.isSafeInteger(bound)||!coeff.every(Number.isSafeInteger)||!Number.isSafeInteger(n/3*scale))return false;
 for(let j of plus)v[j]=1;for(let j of minus)v[j]=0;
 let change=true;while(change){change=false;for(let row of post){let one=row.filter(j=>v[j]===1),live=row.filter(j=>v[j]!==0);if(one.length>1||!live.length)return true;if(one.length){for(let j of row)if(v[j]===-1){v[j]=0;change=true}}else if(live.length===1){v[live[0]]=1;change=true}}}
 let extra=0;for(let j=0;j<m;j++)if(v[j]!==0)extra+=Math.max(0,scale-coeff[j]);
 return Number.isSafeInteger(bound+extra)&&bound+extra<n/3*scale;
}

function query(n,C,pins,bank,limit=30000000,options={}){let meta=null;let z=P.query(n,C,pins,bank,limit,false,false,(n,C,p,b,cap)=>{meta=packing(n,C,p,b,cap,options);return meta});return options.trace&&meta?{...z,capacityStats:{status:meta.status,pivots:meta.pivots,oddCuts:meta.oddCuts,passes:meta.passes,cliques:meta.cliques,work:meta.work}}:z}

function campaign(){
 const ck=(v,s)=>{if(!v)throw Error(s)};let seed=369611,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,queries:0,subsets:0,unit:0,capacity:0,witness:0,open:0,openUnsat:0,globalChecks:0,caps:0};
 let star=[];for(let i=1;i<6;i++)for(let j=i+1;j<6;j++)star.push([0,i,j]);star[0]=[3,4,5];let bank=star.map((_,i)=>i),fixture=query(6,star,[],bank);
 ck(fixture.kind==="capacity"&&fixture.capacityKind==="row"&&verify(6,star,[],bank,fixture)&&!fixture.plus.length&&!fixture.minus.length,"old counterexample row proof");
 let pasch=[[0,1,2],[0,3,4],[1,3,5],[2,4,5]],pb=[0,1,2,3],pf=query(6,pasch,[],pb);
 ck(query(6,pasch,[],pb,30000000,{cliques:false}).status==="OPEN"&&pf.kind==="capacity"&&pf.capacityKind==="clique"&&verify(6,pasch,[],pb,pf),"fractionally feasible clique proof");
 for(let t=0;t<400;t++){let n=3*(2+rnd(3)),C=[];for(let j=0;j<4+rnd(10);j++){let a=new Set();while(a.size<3)a.add(rnd(n));C.push([...a])}if(t%4===0)for(let r=0;r<n;r+=3)C.push([r,r+1,r+2]);let m=C.length,Y=[];
  for(let x=0;x<2**m;x++){T.subsets++;let y=[],a=Array(n).fill(0);for(let j=0;j<m;j++)if(x>>j&1){y.push(j);for(let r of C[j])a[r]++}if(a.every(v=>v===1))Y.push(y)}
  for(let k=0;k<4;k++){let B=C.map((_,j)=>j).filter(()=>rnd(4)!==0),pins=B.filter(()=>rnd(5)===0),z=query(n,C,pins,B),yes=Y.some(y=>pins.every(j=>y.includes(j))&&y.every(j=>B.includes(j)));T.queries++;ck(z.status!=="UNKNOWN"&&verify(n,C,pins,B,z),"original capacity proof");if(z.status==="CORE"){ck(!yes,"false core");T[z.kind]++;for(let y of Y){T.globalChecks++;ck(!z.plus.every(j=>y.includes(j))||z.minus.some(j=>y.includes(j)),"global signed implication")}}else if(z.status==="WITNESS"){ck(yes,"false witness");T.witness++}else{T.open++;if(!yes)T.openUnsat++}ck(query(n,C,pins,B,z.work-1).status==="UNKNOWN","cap");T.caps++}
  T.sources++;
 }return {T,fixture,pasch:pf};
}
function replay(sources,ret,prior,K,limit=30000000,options={}){
 let out=[],ck=(v,s)=>{if(!v)throw Error(s)};
 for(let {seed,n,C} of sources){let hash=2166136261;for(let a of C)for(let r of a)hash=Math.imul(hash^r,16777619)>>>0;ck(hash===[1802515415,2953556593][seed-369],"original fingerprint");
  let carriers=ret.find(x=>x.seed===seed).closure.queue.map(x=>x.P),initial=[...new Set(carriers.flat())],p=prior.find(x=>x.seed===seed),T={seed,fingerprint:hash,queries:0,row:0,clique:0,parity:0,unit:0,witness:0,open:0,capped:0,work:0,oldWork:0,oddCuts:0,queriesWithCuts:0,pivots:0,cores:[],controls:[],diagnostics:[]},index=0;
  for(let attempt of p.attempts){let P=carriers[attempt.i].slice(),B=new Set(initial);
   for(let h of attempt.trail){ck(P.length===h.pins&&B.size===h.bank,"prior replay counts");
    if(h.status==="UNKNOWN"||(h.status==="CORE"&&T.controls.length<8)){
     let bank=[...B],z=K.query(n,C,P,bank,limit,options);ck(K.verify(n,C,P,bank,z),"capacity independent proof");
     let row={attempt:attempt.i,index,prior:h.status,status:z.status,kind:z.capacityKind??z.kind??null,work:z.work,width:z.plus?.length+z.minus?.length||0};
     if(h.status==="UNKNOWN"){T.queries++;T.work+=z.work;T.oldWork+=h.work;let s=z.capacityStats;if(s){T.oddCuts+=s.oddCuts;T.queriesWithCuts+=Number(s.oddCuts>0);T.pivots+=s.pivots;T.diagnostics.push({...row,...s,final:z.status})}if(z.status==="CORE"){T[z.capacityKind??z.kind]++;T.cores.push({...row,plus:z.plus,minus:z.minus,certificate:z.certificate})}else if(z.status==="WITNESS"){T.witness++;T.cores.push({...row,chosen:z.chosen})}else if(z.status==="OPEN")T.open++;else T.capped++}
     else {ck(z.status!=="WITNESS","prior contradiction");T.controls.push(row)}
    }
    for(let x of h.actions){if(x.kind==="release"){ck(P.includes(x.j),"release");P=P.filter(j=>j!==x.j)}else{ck(!B.has(x.j),"admit");B.add(x.j)}}index++;
   }ck(JSON.stringify(P)===JSON.stringify(attempt.pins)&&JSON.stringify([...B])===JSON.stringify(attempt.support),"final replay");
  }out.push(T);
 }return out;
}
function actual(limit=30000000,options={}){const G=require('./check_pnp_bidi_partition_synthesis_20261214.js'),ret=require('./receipts/pnp_collective_retained_escape_20261214.json').results,prior=require('./receipts/pnp_bidi_signed_original_core_20261214.json').results,sources=[];G.wideCampaign({},0,(n,C,_,o)=>{if(n===192&&C.length===576&&o.seed<=370)sources.push({n,C,seed:o.seed});return {}});return replay(sources,ret,prior,{query,verify},limit,options)}
function parityCampaign(K){
 let ck=(v,s)=>{if(!v)throw Error(s)},edges=[];for(let i=0;i<5;i++){edges.push([i,(i+1)%5],[i,i+5],[i+5,(i+2)%5+5])}let C=Array.from({length:10},()=>[]);edges.forEach(([a,b],r)=>{C[a].push(r);C[b].push(r)});let bank=C.map((_,j)=>j),opt={parityRounds:8,primal:true,warm:true,cliques:false},base=K.query(15,C,[],bank),z=K.query(15,C,[],bank,3e7,opt),cold=K.query(15,C,[],bank,3e7,{...opt,warm:false});
 ck(base.status==="OPEN"&&z.kind==="capacity"&&z.capacityKind==="parity"&&K.verify(15,C,[],bank,z)&&cold.kind==="capacity"&&K.verify(15,C,[],bank,cold),"Petersen odd parity control");
 let seed=369172,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,queries:0,subsets:0,cores:0,unit:0,row:0,parity:0,witness:0,open:0,openUnsat:0,caps:0,globalChecks:0,warmWork:0,coldWork:0};
 for(let t=0;t<300;t++){let n=3*(2+rnd(3)),C=[];for(let j=0;j<5+rnd(9);j++){let a=new Set();while(a.size<3)a.add(rnd(n));C.push([...a])}if(t%3===0)for(let r=0;r<n;r+=3)C.push([r,r+1,r+2]);let m=C.length,Y=[];
 for(let x=0;x<2**m;x++){T.subsets++;let y=[],a=Array(n).fill(0);for(let j=0;j<m;j++)if(x>>j&1){y.push(j);for(let r of C[j])a[r]++}if(a.every(v=>v===1))Y.push(y)}
 for(let k=0;k<3;k++){let B=C.map((_,j)=>j).filter(()=>rnd(5)!==0),P=B.filter(()=>rnd(7)===0),z=K.query(n,C,P,B,3e7,opt),q=K.query(n,C,P,B,3e7,{...opt,warm:false}),yes=Y.some(y=>P.every(j=>y.includes(j))&&y.every(j=>B.includes(j)));T.queries++;ck(z.status!=="UNKNOWN"&&q.status!=="UNKNOWN"&&K.verify(n,C,P,B,z)&&K.verify(n,C,P,B,q),"proof");T.warmWork+=z.work;T.coldWork+=q.work;
 for(let r of [z,q]){if(r.status==="CORE")ck(!yes,"false core");if(r.status==="WITNESS")ck(yes,"false witness")}
 if(z.status==="CORE"){T.cores++;T[z.capacityKind??z.kind]++;for(let y of Y){T.globalChecks++;ck(!z.plus.every(j=>y.includes(j))||z.minus.some(j=>y.includes(j)),"global")}}else if(z.status==="WITNESS")T.witness++;else{T.open++;if(!yes)T.openUnsat++}
 ck(K.query(n,C,P,B,z.work-1,opt).status==="UNKNOWN","cap");T.caps++;
 }T.sources++}
 return {fixture:{n:15,C,base,warm:z,cold},T};
}
module.exports={packing,verify,query,campaign,replay,actual,parityCampaign};if(require.main===module)console.log(JSON.stringify(process.argv.includes('--actual-parity')?actual(30000000,{parityRounds:8,primal:true,warm:true,cliques:false,trace:true}):process.argv.includes('--actual')?actual():process.argv.includes('--parity')?parityCampaign({query,verify}):campaign()));

