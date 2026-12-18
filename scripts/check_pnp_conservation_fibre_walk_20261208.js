'use strict';
// Johl Brown / DASHI, ChatGPT assisted. §119 original signed exact-one extraction, §57 signed make/break walk; classical finite-domain encoding and unit propagation.
function fibreWalk(K,n,Q,cap,opts={}){
 const B=new K.Work(cap),ck=(b,m)=>{if(!b)throw Error(m)},stats={groups:0,covered:0,pins:0,domainCuts:0,steps:0,probes:0,restarts:0,best:null,deltaChecks:0},done=(status,extra={})=>({status,work:cap-B.left,stats,...extra});
 try{
  const original=Q.F, F=original.slice(),fix=new Int8Array(n+1).fill(-1),owner=new Int32Array(n+1).fill(-1),phase=new Int8Array(n+1),blocks=[];
  B.pay(1+n);
  if(opts.interval){
   const {x,A,S}=opts.interval,all=(1n<<BigInt(n))-1n;
   ck([x,A,S].every(v=>typeof v==="bigint"&&v>=0n&&v<=all)&&(A&S)===A,"interval");
   for(let v=1;v<=n;v++){B.pay(n+1);let b=1n<<BigInt(v-1);if((A&b)||!(S&b)){let value=Boolean((x^A)&b);F.push([value?v:-v])}}
  }
  let H=[];for(let c of F){B.pay(1+c.length*c.length);ck(c.every(l=>Number.isSafeInteger(l)&&l&&Math.abs(l)<=n),"literal");let a=[...new Set(c)];if(!a.some(l=>a.includes(-l)))H.push(a)}
  // Unit propagation before exact-one extraction, including the original repair unit.
  for(;;){let changed=false,G=[];for(let c of H){B.pay(1+c.length);let a=[],pass=false;for(let l of c){let v=fix[Math.abs(l)];if(v<0)a.push(l);else if(v===Number(l>0))pass=true}if(pass)continue;if(!a.length)return done("UNKNOWN",{reason:"unit conflict"});if(a.length===1){let l=a[0],v=Math.abs(l),b=Number(l>0);if(fix[v]>=0&&fix[v]!==b)return done("UNKNOWN",{reason:"unit conflict"});if(fix[v]<0){fix[v]=b;stats.pins++;changed=true}}G.push(a)}H=G;if(!changed)break}
  const key=c=>c.slice().sort((a,b)=>a-b).join(","),D=new Map();
  for(let j=0;j<H.length;j++){B.pay(1+H[j].length**2);D.set(key(H[j]),j)}
  // Existing §119 signed exact-one criterion: positive scope and every complement pair.
  for(let j=0;j<H.length;j++){let c=H[j];B.pay(1+c.length);if(c.length<2||c.length>8||c.some(l=>owner[Math.abs(l)]>=0))continue;let yes=true;
   for(let i=0;i<c.length;i++)for(let k=i+1;k<c.length;k++){B.pay(1);if(!D.has(key([-c[i],-c[k]])))yes=false}
   if(!yes)continue;let g=blocks.length;blocks.push({lits:c.slice(),domain:Array.from({length:c.length},(_,i)=>i),single:false});for(let l of c){owner[Math.abs(l)]=g;phase[Math.abs(l)]=Number(l>0)}stats.groups++;stats.covered+=c.length
  }
  for(let v=1;v<=n;v++){B.pay();if(fix[v]<0&&owner[v]<0){owner[v]=blocks.length;phase[v]=1;blocks.push({lits:[v],domain:[0,1],single:true})}}
  // Each original clause is an OR of unary predicates on the disjoint block domains.
  let rows=[],occ=blocks.map(()=>[]);
  for(let j=0;j<H.length;j++){let c=H[j],M=new Map();B.pay(1+c.length);
   for(let l of c){let v=Math.abs(l),g=owner[v],b=blocks[g],mask=0;ck(g>=0,"unfixed");for(let a of b.domain){B.pay();let val=b.single?a:Number((Math.abs(b.lits[a])===v)===Boolean(phase[v]));if(val===Number(l>0))mask|=1<<a}M.set(g,(M.get(g)??0)|mask)}
   if([...M].some(([g,s])=>s===(1<<blocks[g].domain.length)-1))continue;
   let row=[...M].filter(([g,s])=>s!==0);if(!row.length)return done("UNKNOWN",{reason:"empty fibre clause"});let i=rows.length;rows.push(row);for(let [g,s] of row){B.pay();occ[g].push([i,s])}
  }
  // Exact domain pruning: if only one block can still satisfy a clause,
  // that block must select one of its satisfying values.
  let dom=blocks.map(b=>(1<<b.domain.length)-1),queue=rows.map((_,i)=>i),pending=new Uint8Array(rows.length).fill(1);
  for(let p=0;p<queue.length;p++){let i=queue[p];pending[i]=0;let only=-1,mask=0,num=0;for(let [g,s] of rows[i]){B.pay();if(dom[g]&s){only=g;mask=s;num++}}if(!num)return done("UNKNOWN",{reason:"domain conflict"});if(num===1){let d=dom[only]&mask;if(d!==dom[only]){stats.domainCuts++;dom[only]=d;for(let [j] of occ[only]){B.pay();if(!pending[j]){pending[j]=1;queue.push(j)}}}}}
  let values=dom.map((d,g)=>blocks[g].domain.filter(a=>d>>a&1)),state=440369;for(let c of F)for(let l of c){B.pay();state=(Math.imul(state^l,1664525)+1013904223)>>>0}
  const rnd=k=>{B.pay();state=(Math.imul(state,1664525)+1013904223)>>>0;return Math.floor(state/4294967296*k)};
  const limit=16*(blocks.length+rows.length+1);
  for(let r=0;r<8;r++){stats.restarts++;B.pay(1+blocks.length+rows.length);let x=values.map(a=>r===0?a[0]:r===1?a.at(-1):a[rnd(a.length)]),counts=new Int32Array(rows.length),bad=[],idx=new Int32Array(rows.length).fill(-1);
   const add=j=>{idx[j]=bad.length;bad.push(j)},del=j=>{let i=idx[j],t=bad.pop();if(i<bad.length){bad[i]=t;idx[t]=i}idx[j]=-1};
   for(let j=0;j<rows.length;j++){for(let [g,s] of rows[j]){B.pay();counts[j]+=s>>x[g]&1}if(!counts[j])add(j)}
   for(let t=0;t<=limit;t++){B.pay();stats.best=Math.min(stats.best??bad.length,bad.length);if(!bad.length){let y=0n;for(let v=1;v<=n;v++){B.pay(n+1);let g=owner[v],val=fix[v];if(val<0){let b=blocks[g];val=b.single?x[g]:Number((Math.abs(b.lits[x[g]])===v)===Boolean(phase[v]))}if(val)y|=1n<<BigInt(v-1)}B.pay(1+n+F.reduce((a,c)=>a+1+c.length,0));ck(K.valid(F,y),"original witness");
      if(opts.interval){let {x,A,S}=opts.interval,Y=x^y;ck((Y&A)===A&&(Y&S)===Y,"interval witness")}
      return done("WITNESS",{witness:String(y)})}if(t===limit)break;
    let choices=[],best=[],score=Infinity;for(let [g,s] of rows[bad[rnd(bad.length)]])for(let a of values[g]){B.pay();if(!(s>>a&1))continue;let delta=0;stats.probes++;for(let [j,b] of occ[g]){B.pay();let k=counts[j]+(b>>a&1)-(b>>x[g]&1);delta+=Number(k===0)-Number(counts[j]===0)}let z={g,a,delta};choices.push(z);if(delta<score){score=delta;best=[z]}else if(delta===score)best.push(z)}
    ck(choices.length>0,"domain closure");let z=score>=0&&rnd(10)<4?choices[rnd(choices.length)]:best[rnd(best.length)],before=bad.length;
    for(let [j,b] of occ[z.g]){B.pay();let old=counts[j],k=old+(b>>z.a&1)-(b>>x[z.g]&1);counts[j]=k;if(!old&&k)del(j);if(old&&!k)add(j)}x[z.g]=z.a;stats.steps++;ck(bad.length-before===z.delta,"block delta");stats.deltaChecks++;
    if(opts.audit)for(let j=0;j<rows.length;j++){let c=0;for(let [g,s] of rows[j]){B.pay();c+=s>>x[g]&1}ck(c===counts[j]&&(idx[j]>=0)===(c===0),"independent delta")}
   }
  }return done("UNKNOWN",{reason:"walk exhausted"})
 }catch(e){if(e instanceof K.Refusal||e instanceof RangeError)return done("UNKNOWN",{reason:"budget"});throw e}
}

function campaign(K){
 const ck=(b,m)=>{if(!b)throw Error(m)},bit=v=>1n<<BigInt(v-1);let seed=127369,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n},controls=0,positive=0,delta=0,rows=[];
 // Match §127 random stream exactly before regenerating planted controls.
 for(let n=1;n<=8;n++)for(let j=0;j<100;j++){let F=Array.from({length:1+rnd(5*n)},()=>Array.from({length:rnd(5)},()=> (rnd(2)?1:-1)*(1+rnd(n)))),x=BigInt(rnd(2**n)),Q=K.productiveSource(n,F,x,new K.Work(10000000));if(!Q.defect)continue;let z=fibreWalk(K,n,Q,1000000,{audit:true});if(z.status==="WITNESS"){ck(K.valid(Q.F,BigInt(z.witness)),"small original");positive++}delta+=z.stats.deltaChecks;controls++}
 for(let k of [8,16,32,64,96])for(let t=0;t<4;t++){let n=3*k+1,F=[[n]],y=bit(n);for(let i=0;i<k;i++){let a=3*i+1,b=a+1,c=a+2;y|=bit(a+rnd(3));F.push([-n,a,b,c],[-a,-b],[-a,-c],[-b,-c])}for(let j=0;j<4*k;j++){let c=[];while(c.length<3){let v=1+rnd(n-1);if(!c.some(l=>Math.abs(l)===v))c.push(rnd(2)?v:-v)}if(c.some(l=>l<0)&&K.valid([c],y))F.push(c)}
  let Q=K.productiveSource(n,F,0n,new K.Work(10000000)),z=fibreWalk(K,n,Q,1000000);ck(K.valid(F,y)&&Q.defect===1,"planted");if(z.status==="WITNESS")ck(K.valid(F,BigInt(z.witness)),"original");rows.push({k,t,n,F,plant:String(y),result:z})
 }return {controls,positive,delta,rows}
}
function intervalCampaign(K){
 const ck=(b,m)=>{if(!b)throw Error(m)},bit=v=>1n<<BigInt(v-1);let seed=128369,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n},cases=0,inhabited=0,witnesses=0,delta=0,points=0,rows=[];
 for(let n=1;n<=8;n++)for(let t=0;t<80;t++){
  let F=Array.from({length:1+rnd(5*n)},()=>Array.from({length:rnd(5)},()=> (rnd(2)?1:-1)*(1+rnd(n)))),x=BigInt(rnd(2**n)),S=BigInt(rnd(2**n)),A=BigInt(rnd(2**n))&S,Q=K.productiveSource(n,F,x,new K.Work(10000000));if(!Q.defect)continue;
  let exists=false;for(let y=0n;y<1n<<BigInt(n);y++){let Y=x^y;points++;if((Y&A)===A&&(Y&S)===Y&&K.valid(Q.F,y))exists=true}
  let z=fibreWalk(K,n,Q,1000000,{interval:{x,A,S},audit:true});if(z.status==="WITNESS"){let y=BigInt(z.witness),Y=x^y;ck(exists&&K.valid(Q.F,y)&&(Y&A)===A&&(Y&S)===Y,"interval replay");witnesses++}inhabited+=Number(exists);delta+=z.stats.deltaChecks;cases++
 }
 // Independent signed exact-one scopes with planted crossed clauses, not
 // the §127 triplet distribution. Signed gauges and widths 2..5.
 for(let k of [24,64,96])for(let t=0;t<4;t++){
  let F=[],n=1,x=0n,y=1n,scopes=[];for(let i=0;i<k;i++){let c=Array.from({length:2+rnd(4)},()=>{let v=++n;return rnd(2)?v:-v});let j=rnd(c.length);for(let l of c)if((l>0)===(l===c[j]))y|=bit(Math.abs(l));F.push([-1,...c]);for(let a=0;a<c.length;a++)for(let b=a+1;b<c.length;b++)F.push([-1,-c[a],-c[b]]);scopes.push(c)}
  for(let i=0;i<5*k;i++){let c=[];while(c.length<3){let v=2+rnd(n-1);if(!c.some(l=>Math.abs(l)===v))c.push(rnd(2)?v:-v)}if(K.valid([c],y))F.push([-1,...c])}
  F.unshift([1]);let Q=K.productiveSource(n,F,x,new K.Work(10000000));ck(Q.defect===1&&K.valid(F,y),"plant");let S=(1n<<BigInt(n))-1n,A=0n;
  for(let i=2;i<=n;i++)if(rnd(8)===0){if(y&bit(i))A|=bit(i);else S^=bit(i)}
  let z=fibreWalk(K,n,Q,1000000,{interval:{x,A,S}});if(z.status==="WITNESS"){let v=BigInt(z.witness);ck(K.valid(F,v)&&(v&A)===A&&(v&S)===v,"original interval")}
  rows.push({k,t,n,clauses:F.length,F,plant:String(y),A:String(A),S:String(S),result:z})
 }return {cases,inhabited,witnesses,delta,points,rows}
}
module.exports={fibreWalk,campaign,intervalCampaign};
if(require.main===module)console.log(JSON.stringify((process.argv.includes('--interval')?intervalCampaign:campaign)(require('./check_pnp_mixed_source_certificate_20261129.js')),null,2));
