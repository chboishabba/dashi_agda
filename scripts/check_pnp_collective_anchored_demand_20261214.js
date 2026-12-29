'use strict';
// Johl Brown / DASHI, agent-assisted. Original row-anchored owner demand with mandatory blocker union. Scoped only.
const G=require('./check_pnp_bidi_partition_synthesis_20261214.js'),old=require('./receipts/pnp_collective_owner_escape_20261214.json').results;
function anchored(n,C,P,L,cap=10000000,mode='base'){
 let work=0,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;work+=v},metrics={nodes:0,checks:0,memo:0,deadRows:0,mandatoryPrunes:0,maxRemoved:0,bestDebt:null,jointChecks:0,jointPrunes:0,jointBranches:0,terminalCalls:0,terminalOwnerSets:0,terminalNodes:0,terminalChecks:0,ownerNodes:0,ownerMemo:0,ownerBranches:0,ownerEmpty:0,transportUpdates:0,transportRowChecks:0,transportDomainScans:0,transportCoreHits:0,transportCoreStored:0,transportCoreChecks:0,transportCoreEvictions:0,forcedOwners:0,forcedOwnerRounds:0,forcedOwnerPrunes:0,bitDomainRows:0,bitDomainTests:0,unitBatches:0,unitColumns:0,unitConflicts:0,unitBudgetPrunes:0,pairRows:0,pairPrunes:0,pairTests:0,pairForwardPrunes:0,antiRows:0,antiJoins:0,antiDominance:0,antiPrunes:0,antiPeak:0,antiForwardPrunes:0,pullRows:0,pullGroups:0,pullPrunes:0,pullPeak:0,pullForwardPrunes:0,closedCalls:0,closedOwnerSets:0,closedDead:0,closedFillNodes:0};
 const bit=i=>1n<<BigInt(i),pop=x=>{let k=0;for(;x;x&=x-1n){pay();k++}return k};
 try{
  if(!Number.isSafeInteger(cap)||cap<0||!Number.isInteger(L)||L<0||P.length!==n/3-1)throw Error("parameters");
  let owner=new Int32Array(n).fill(-1),pm=[],mask=[],block=[],post=Array.from({length:n},()=>[]),S=new Set(P),full=bit(n)-1n,occ=0n;pay(n+C.length+P.length);
  for(let i=0;i<P.length;i++){let a=0n;for(let r of C[P[i]]){pay();if(owner[r]>=0)throw Error("overlap");owner[r]=i;a|=bit(r)}pm[i]=a;occ|=a}
  const H=full^occ;
  for(let j=0;j<C.length;j++){let a=0n,b=0n;for(let r of C[j]){pay();a|=bit(r);if(owner[r]>=0)b|=bit(owner[r]);if(!S.has(j))post[r].push(j)}mask[j]=a;block[j]=b}
  const seen=new Set(),path=[];
  // Fixed source/packing session: original-ID posting bitsets and owner incidence.
  const useTransport=mode==="transport"||mode==="transportCore"||mode==="propagate"||mode==="bitDomain"||mode==="unitBatch"||mode==="pairDomain"||mode==="anti2"||mode==="anti3"||mode==="anti4"||mode==="pairPull3"||mode==="closedPair";
  let classes=[0n,0n,0n,0n],avail=0n,pbits=[],obits=[],collision=[],ids=new Map(),cores=new Map();
  if(useTransport){
   pbits=Array(n).fill(0n);obits=Array(P.length).fill(0n);pay(n+P.length);
   for(let j=0;j<C.length;j++){pay();if(S.has(j))continue;let v=bit(j);ids.set(v,j);avail|=v;classes[pop(block[j])]|=v;
    for(let r of C[j]){pay();pbits[r]|=v}
    for(let b=block[j];b;b&=b-1n){pay();obits[(b&-b).toString(2).length-1]|=v}
   }
   for(let j=0;j<C.length;j++){pay();let m=0n;for(let r of C[j]){pay();m|=pbits[r]}collision[j]=m}
  }
  // The exact set of possible remaining owner sets of size <=2,
  // with singleton/empty addresses included. Used only as a necessary
  // projection of the original compatible target, never as a witness.
  let pairMasks=[],pairIDs=new Map(),pairUniverse=0n,singleUniverse=0n,ownerIndex=new Map(),pairByBit=new Map();
  if(mode==="pairDomain"||mode==="pairPull3"||mode==="closedPair"){
   pairMasks=Array(P.length).fill(0n);let p=0;pay(P.length);
   function add(E){pay();let b=bit(p++);pairIDs.set(E,b);if(mode==='closedPair'){pay();pairByBit.set(b,E)}pairUniverse|=b;if(!E||(E&(E-1n))===0n)singleUniverse|=b;for(let a=E;a;a&=a-1n){pay();pairMasks[ownerIndex.get(a&-a)]|=b}}
   for(let i=0;i<P.length;i++){pay();ownerIndex.set(bit(i),i)}
   add(0n);for(let i=0;i<P.length;i++){add(bit(i));for(let j=i+1;j<P.length;j++)add(bit(i)|bit(j))}
  }
  function extension(E,b){pay();if(b===0)return E?0n:pairIDs.get(0n);if(!E)return b===1?singleUniverse:pairUniverse;if((E&(E-1n))===0n)return pairMasks[ownerIndex.get(E)]&(b===1?singleUniverse:pairUniverse);return b===1?0n:(pairIDs.get(E)??0n)}
  function update(K,E){let T=K;
   for(let b=E;b;b&=b-1n){pay(4);metrics.transportUpdates++;let a=obits[(b&-b).toString(2).length-1];T=[(T[0]&~a)|(T[1]&a),(T[1]&~a)|(T[2]&a),(T[2]&~a)|(T[3]&a),T[3]&~a]}
   return T
  }
  // A core is a row set plus the exact surviving relevant posting
  // masks at discovery. It is reusable at the same R,b if these rows
  // are unpaid and their relevant availability only shrank.
  function remember(R,Q,rows){
   if(mode!=="transportCore")return;
   let k=R.toString(),list=cores.get(k);if(!list){pay();if(cores.size>=1024){cores.delete(cores.keys().next().value);metrics.transportCoreEvictions++}list=[];cores.set(k,list)}
   pay(rows.length+1);if(list.length>=4){list.shift();metrics.transportCoreEvictions++}list.push({Q,rows});metrics.transportCoreStored++
  }
  function known(R,Q,A){
   if(mode!=="transportCore")return false;
   pay();let list=cores.get(R.toString());if(!list)return false;
   for(let c of list){pay();metrics.transportCoreChecks++;if((Q&c.Q)!==c.Q)continue;let ok=true;for(let q of c.rows){pay();if((A&q.relevant&~q.live)!==0n){ok=false;break}}if(ok){metrics.transportCoreHits++;return true}}
   return false
  }

  function go(I,R,F,rc,K,A){
   pay();metrics.nodes++;metrics.maxRemoved=Math.max(metrics.maxRemoved,rc);let unpaid=F&~I,debt=rc-path.length;metrics.bestDebt=metrics.bestDebt===null?debt:Math.min(metrics.bestDebt,debt);
   if(!unpaid){let chosen=P.filter((_,i)=>!(R&bit(i))).concat(path),rows=new Uint8Array(n);pay(P.length+n);for(let j of chosen)for(let r of C[j]){pay();rows[r]++}if(chosen.length!==n/3||!rows.every(x=>x===1))throw Error("original gain replay");return {chosen,removed:P.filter((_,i)=>R&bit(i)),added:path.slice()}}
   if(seen.has(I)){metrics.memo++;return null}
   if(mode==="propagate"||mode==="bitDomain"||mode==="unitBatch"||mode==="pairDomain"||mode==="anti2"||mode==="anti3"||mode==="anti4"||mode==="pairPull3"||mode==="closedPair"){
    // Forced removal is a source obligation, not a selected column.
    // Keep R in the key once its membership need not be determined by I.
    const key=I.toString()+":"+R.toString();
    if(seen.has(key)){metrics.memo++;return null}
    let choice=null;
    while(true){
     let eligible=K[0],budget=L-rc;for(let i=1;i<=Math.min(3,budget);i++){pay();eligible|=K[i]}
     eligible&=A;let mandatory=0n,best=null,sz=Infinity,forced=0n,joint=null,anti=null,pull=null;
     for(let a=F&~I;a;a&=a-1n){
      pay();metrics.bitDomainRows++;let r=(a&-a).toString(2).length-1,v=pbits[r]&eligible;
      if(!v){metrics.deadRows++;seen.add(key);return null}
      if(mode==='unitBatch'){pay();if((v&(v-1n))===0n)forced|=v}
      if((mode==="pairDomain"||mode==="pairPull3"||mode==="closedPair")&&budget>0&&budget<=2&&!(v&K[0])){
       pay();metrics.pairRows++;let possible=0n;
       for(let z=v;z;z&=z-1n){pay();metrics.pairTests++;let j=ids.get(z&-z);possible|=extension(block[j]&~R,budget)}
       joint=joint===null?possible:joint&possible;if(!joint){metrics.pairPrunes++;seen.add(key);return null}
      }
      if((mode==="anti2"||mode==="anti3"||mode==="anti4")&&budget>0&&budget<=Number(mode.slice(-1))&&!(v&K[0])){
       metrics.antiRows++;let D=[];
       function insert(A,e){pay();for(let x of A){pay();metrics.antiDominance++;if((x&e)===x)return}let w=0;for(let x of A){pay();metrics.antiDominance++;if((x&e)!==e)A[w++]=x}A.length=w;A.push(e)}
       for(let z=v;z;z&=z-1n){pay();insert(D,block[ids.get(z&-z)]&~R)}
       let T=[];for(let x of anti??[0n])for(let y of D){pay();metrics.antiJoins++;let e=x|y;if(pop(e)<=budget)insert(T,e)}
       anti=T;metrics.antiPeak=Math.max(metrics.antiPeak,T.length);if(!T.length){metrics.antiPrunes++;seen.add(key);return null}
      }
      if(mode==="pairPull3"&&budget===3&&!(v&K[0])){
       metrics.pullRows++;let D=new Set();for(let z=v;z;z&=z-1n){pay();D.add(block[ids.get(z&-z)]&~R)}
       if(pull===null){pull=[];for(let E of D){pay();let b=3-pop(E);pull.push({E,b,X:extension(0n,b)})}metrics.pullPeak=Math.max(metrics.pullPeak,pull.length)}
       else{let next=[];for(let g of pull){pay();metrics.pullGroups++;let X=0n;for(let E of D){pay();let q=E&~g.E;if(!q){X=g.X;break}X|=extension(q,g.b)}X&=g.X;if(X)next.push({...g,X})}pull=next}
       if(!pull.length){metrics.pullPrunes++;seen.add(key);return null}
      }
      // An extra owner of the first posting is mandatory exactly if
      // every surviving posting belongs to its original incidence mask.
      let j=ids.get(v&-v);
      for(let b=block[j]&~R;b;b&=b-1n){pay();metrics.bitDomainTests++;let e=b&-b;if((v&~obits[e.toString(2).length-1])===0n)mandatory|=e}
      let size=0;for(let q=v;q&&size<sz;q&=q-1n){pay();size++}
      if(size<sz){best=v;sz=size}
     }
     let k=pop(mandatory);if(rc+k>L){metrics.mandatoryPrunes++;metrics.forcedOwnerPrunes++;seen.add(key);return null}
     if(mode==="unitBatch"&&forced){
      let X=I,E=mandatory,V=A,added=[];
      for(let v=forced;v;v&=v-1n){pay();let j=ids.get(v&-v);if(X&mask[j]){metrics.unitConflicts++;seen.add(key);return null}X|=mask[j];E|=block[j]&~R;V&=~collision[j];added.push(j)}
      let c=pop(E);if(rc+c>L){metrics.unitBudgetPrunes++;seen.add(key);return null}
      let G=F;for(let b=E;b;b&=b-1n){pay();G|=pm[(b&-b).toString(2).length-1]}
      metrics.unitBatches++;metrics.unitColumns+=added.length;pay(added.length);path.push(...added);
      let z=go(X,R|E,G,rc+c,update(K,E),V);path.length-=added.length;
      if(z)return z;seen.add(key);return null
     }
     if(mode==="closedPair"&&joint!==null){
      metrics.closedCalls++;let tested=new Set();
      // Every genuine full target induces an owner address surviving
      // the joint unpaid-row projection. Reopen that address exactly.
      for(let a=joint;a;a&=a-1n){
       pay();let E=pairByBit.get(a&-a)&~R;if(tested.has(E))continue;tested.add(E);metrics.closedOwnerSets++;
       let M=F&~I;for(let b=E;b;b&=b-1n){pay();M|=pm[(b&-b).toString(2).length-1]}
       let bank=A&update(K,E)[0],ok=true;
       for(let v=M;v;v&=v-1n){pay();let r=(v&-v).toString(2).length-1;if(!(pbits[r]&bank)){ok=false;break}}
       if(!ok){metrics.closedDead++;continue}
       let failed=new Set(),added=[];
       function fill(N,live){
        pay();metrics.closedFillNodes++;if(!N)return added.slice();if(failed.has(N))return null;
        let best=0n,sz=Infinity;for(let a=N;a;a&=a-1n){pay();let r=(a&-a).toString(2).length-1,v=pbits[r]&live,k=0;for(let q=v;q&&k<sz;q&=q-1n){pay();k++}if(!k){failed.add(N);return null}if(k<sz){best=v;sz=k}if(sz===1)break}
        for(let a=best;a;a&=a-1n){pay();let j=ids.get(a&-a);if((mask[j]&N)!==mask[j])throw Error("closed pair footprint");added.push(j);let q=fill(N^mask[j],live&~collision[j]);added.pop();if(q)return q}failed.add(N);return null
       }
       let q=fill(M,bank);if(q){let rr=R|E,chosen=P.filter((_,i)=>!(rr&bit(i))).concat(path,q),rows=new Uint8Array(n);pay(P.length+n);for(let j of chosen)for(let r of C[j]){pay();rows[r]++}if(chosen.length!==n/3||!rows.every(x=>x===1))throw Error("closed pair replay");return {chosen,removed:P.filter((_,i)=>rr&bit(i)),added:path.concat(q)}}
      }
      seen.add(key);return null
     }
     if((mode==="pairDomain"||mode==="pairPull3"||mode==="closedPair")&&joint!==null){let v=0n;for(let a=best;a;a&=a-1n){pay();let j=ids.get(a&-a);if(extension(block[j]&~R,budget)&joint)v|=a&-a;else metrics.pairForwardPrunes++}if(!v){metrics.pairPrunes++;seen.add(key);return null}best=v}
     if(anti!==null){let v=0n;for(let a=best;a;a&=a-1n){pay();let e=block[ids.get(a&-a)]&~R,ok=false;for(let x of anti){pay();if(pop(x|e)<=budget){ok=true;break}}if(ok)v|=a&-a;else metrics.antiForwardPrunes++}if(!v){metrics.antiPrunes++;seen.add(key);return null}best=v}
     if(pull!==null){let v=0n;for(let a=best;a;a&=a-1n){pay();let E=block[ids.get(a&-a)]&~R,ok=false;for(let g of pull){pay();if(extension(E&~g.E,g.b)&g.X){ok=true;break}}if(ok)v|=a&-a;else metrics.pullForwardPrunes++}if(!v){metrics.pullPrunes++;seen.add(key);return null}best=v}
     if((mode!=="propagate"&&mode!=="unitBatch")||!k){choice=best;break}
     metrics.forcedOwnerRounds++;metrics.forcedOwners+=k;rc+=k;R|=mandatory;K=update(K,mandatory);
     for(let b=mandatory;b;b&=b-1n){pay();F|=pm[(b&-b).toString(2).length-1]}
     metrics.maxRemoved=Math.max(metrics.maxRemoved,rc);
    }
    // Same exact original posting decision, ordered by incremental owner cost.
    let opts=[];for(let v=choice;v;v&=v-1n){pay();let j=ids.get(v&-v),extra=block[j]&~R,k=pop(extra);opts.push({j,extra,k})}
    opts.sort((a,b)=>a.k-b.k||a.j-b.j);
    for(let {j,extra,k} of opts){pay();let G=F;for(let b=extra;b;b&=b-1n){pay();G|=pm[(b&-b).toString(2).length-1]}path.push(j);let z=go(I|mask[j],R|extra,G,rc+k,update(K,extra),A&~collision[j]);path.pop();if(z)return z}
    seen.add(key);return null
   }
   if(useTransport&&L-rc<=1){
    metrics.terminalCalls++;
    if(known(R,unpaid,A)){seen.add(I);return null}
    let budget=L-rc,eligible=K[0]|(budget?K[1]:0n),candidates=0n,required=null,explain=[],Q=0n;
    for(let a=unpaid;a;a&=a-1n){
     pay();metrics.transportRowChecks++;let r=(a&-a).toString(2).length-1,rel=pbits[r]&eligible,live=rel&A;
     if(live&K[0]){if(required===null&&budget)for(let v=live&K[1];v;v&=v-1n){pay();metrics.transportDomainScans++;candidates|=block[ids.get(v&-v)]&~R}continue}
     let extra=0n;for(let v=live;v;v&=v-1n){pay();metrics.transportDomainScans++;extra|=block[ids.get(v&-v)]&~R}
     if(required===null||((required&extra)!==required)){explain.push({relevant:rel,live});Q|=a}
     required=required===null?extra:required&extra;
     if(!required){remember(R,Q,explain);seen.add(I);return null}
    }
    if(required!==null)candidates=required;
    // All rows have local support. Reuse exact original free-region
    // completion with the globally transported available-column bank.
    function finish(M,E){
     metrics.terminalOwnerSets++;const fixed=E?update(K,E)[0]:K[0],bank=A&fixed,bad=new Set(),added=[];
     function fill(N,available){
      pay();metrics.terminalNodes++;if(!N)return added.slice();if(bad.has(N))return null;
      let best=null,sz=Infinity;
      for(let a=N;a;a&=a-1n){pay();let r=(a&-a).toString(2).length-1,v=pbits[r]&available,k=pop(v);if(!k){bad.add(N);return null}if(k<sz){best=v;sz=k}if(sz===1)break}
      for(let v=best;v;v&=v-1n){pay();let j=ids.get(v&-v);if((mask[j]&N)!==mask[j])throw Error("fixed available footprint");added.push(j);let q=fill(N^mask[j],available&~collision[j]);added.pop();if(q)return q}
      bad.add(N);return null
     }
     let q=fill(M,bank);if(!q)return null;
     let rr=R|E,chosen=P.filter((_,i)=>!(rr&bit(i))).concat(path,q),rows=new Uint8Array(n);pay(P.length+n);
     for(let j of chosen)for(let r of C[j]){pay();rows[r]++}if(chosen.length!==n/3||!rows.every(x=>x===1))throw Error("transport replay");
     return {chosen,removed:P.filter((_,i)=>rr&bit(i)),added:path.concat(q)}
    }
    if(required===null){let q=finish(unpaid,0n);if(q)return q}
    for(let a=candidates;a;a&=a-1n){pay();let e=a&-a,q=finish(unpaid|pm[e.toString(2).length-1],e);if(q)return q}
    seen.add(I);return null
   }
   if(mode==="owner2"&&L-rc<=2){
    metrics.terminalCalls++;
    const failed=new Set(),budget=L-rc;
    function own(E,M,ec){
     pay();metrics.ownerNodes++;if(failed.has(E)){metrics.ownerMemo++;return null}
     let choices=null,all=new Set();
     for(let a=M;a;a&=a-1n){pay();let r=(a&-a).toString(2).length-1,zero=false,opts=new Set();
      for(let j of post[r]){pay();metrics.terminalChecks++;if(mask[j]&I)continue;let x=block[j]&~(R|E);
       if(!x){zero=true;continue}let k=pop(x);if(ec+k<=budget){opts.add(x);all.add(x)}}
      if(!zero){if(!opts.size){metrics.ownerEmpty++;failed.add(E);return null}if(choices===null||opts.size<choices.size)choices=opts}
     }
     if(choices===null){
      metrics.terminalOwnerSets++;
      let added=[],bad=new Set();
      function fill(N){
       pay();metrics.terminalNodes++;if(!N)return added.slice();if(bad.has(N))return null;let best=null;
       for(let a=N;a;a&=a-1n){pay();let r=(a&-a).toString(2).length-1,opts=[];for(let j of post[r]){pay();metrics.terminalChecks++;if((mask[j]&N)===mask[j])opts.push(j)}if(!opts.length){bad.add(N);return null}if(best===null||opts.length<best.length)best=opts;if(best.length===1)break}
       for(let j of best){pay();added.push(j);let q=fill(N^mask[j]);added.pop();if(q)return q}bad.add(N);return null
      }
      let q=fill(M);if(q){let rr=R|E,chosen=P.filter((_,i)=>!(rr&bit(i))).concat(path,q),rows=new Uint8Array(n);pay(P.length+n);for(let j of chosen)for(let r of C[j]){pay();rows[r]++}if(chosen.length!==n/3||!rows.every(x=>x===1))throw Error("owner replay");return {chosen,removed:P.filter((_,i)=>rr&bit(i)),added:path.concat(q)}}
      choices=all;
     }
     for(let x of choices){pay();metrics.ownerBranches++;let N=M;for(let a=x;a;a&=a-1n){pay();N|=pm[(a&-a).toString(2).length-1]}let q=own(E|x,N,ec+pop(x));if(q)return q}
     failed.add(E);return null
    }
    let q=own(0n,unpaid,0);if(q)return q;seen.add(I);return null
   }
   if(mode==="terminal"&&L-rc<=1){
    metrics.terminalCalls++;
    // The paid owner boundary is fixed or has one additional owner.
    // Build the actual residual posting bank once, then solve exact
    // disjoint completion on each necessary owner candidate.
    let candidates=0n,required=null;
    for(let a=unpaid;a;a&=a-1n){pay();let r=(a&-a).toString(2).length-1,extraSet=0n,zero=false;
     for(let j of post[r]){pay();metrics.terminalChecks++;if(mask[j]&I)continue;let x=block[j]&~R;if(!x)zero=true;else if(L>rc&&(x&(x-1n))===0n)extraSet|=x}
     if(!zero){required=required===null?extraSet:required&extraSet;if(!required){seen.add(I);return null}}
     candidates|=extraSet
    }
    if(required!==null)candidates=required;
    function finish(M,E){
     metrics.terminalOwnerSets++;let bank=Array.from({length:n},()=>[]),fail=new Set();pay(n);
     // Only complete columns contained in the remaining free region.
     for(let a=M;a;a&=a-1n){pay();let r=(a&-a).toString(2).length-1;
      for(let j of post[r]){pay();metrics.terminalChecks++;if((mask[j]&M)===mask[j])bank[r].push(j)}if(!bank[r].length)return null
     }
     let added=[];
     function fill(M){
      pay();metrics.terminalNodes++;if(!M)return added.slice();if(fail.has(M))return null;
      let opts=null;
      for(let a=M;a;a&=a-1n){pay();let r=(a&-a).toString(2).length-1,local=[];for(let j of bank[r]){pay();if((mask[j]&M)===mask[j])local.push(j)}if(!local.length){fail.add(M);return null}if(opts===null||local.length<opts.length)opts=local;if(opts.length===1)break}
      for(let j of opts){pay();added.push(j);let q=fill(M^mask[j]);added.pop();if(q)return q}fail.add(M);return null
     }
     let q=fill(M);if(!q)return null;
     let rr=R|E,chosen=P.filter((_,i)=>!(rr&bit(i))).concat(path,q),rows=new Uint8Array(n);pay(P.length+n);
     for(let j of chosen)for(let r of C[j]){pay();rows[r]++}if(chosen.length!==n/3||!rows.every(x=>x===1))throw Error("terminal replay");
     return {chosen,removed:P.filter((_,i)=>rr&bit(i)),added:path.concat(q)}
    }
    if(required===null){let q=finish(unpaid,0n);if(q)return q}
    for(let a=candidates;a;a&=a-1n){pay();let e=a&-a,q=finish(unpaid|pm[e.toString(2).length-1],e);if(q)return q}
    seen.add(I);return null
   }
   // Every unpaid row must have an admissible original posting. Intersect
   // the new blocker requirements for each row; their union is necessary.
   let options=null,mandatory=0n,domains=[];
   for(let a=unpaid;a;a&=a-1n){pay();let r=(a&-a).toString(2).length-1,opts=[],common=null;
    for(let j of post[r]){pay();metrics.checks++;if(mask[j]&I)continue;let extra=block[j]&~R,k=pop(extra);if(rc+k>L)continue;opts.push({j,extra,k});common=common===null?extra:common&extra}
    if(!opts.length){metrics.deadRows++;seen.add(I);return null}
    mandatory|=common;domains.push({r,opts});if(options===null||opts.length<options.length)options=opts;
   }
   if(rc+pop(mandatory)>L){metrics.mandatoryPrunes++;seen.add(I);return null}
   // Joint backward demand over a small source-owned row window. Each
   // transition retains the actual disjoint footprint and union of blockers.
   // For every first posting, require compatible joint payment of the
   // selected window; retain its minimum union as an admissible lower bound.
   if((mode==="joint2"||mode==="joint3")&&domains.length>1&&L-rc<=3&&options.length>1){
    let sorted=domains.slice().sort((a,b)=>a.opts.length-b.opts.length||a.r-b.r);
    let W=sorted.slice(0,Math.min(mode==="joint3"?3:2,sorted.length));
    let viable=[];
    for(let first of W[0].opts){
     pay();let best=Infinity;
     function join(i,J,B){
      pay();metrics.jointChecks++;
      let k=pop(B|mandatory);if(rc+k>L||k>=best)return;
      while(i<W.length&&(J&bit(W[i].r)))i++;
      if(i===W.length){best=k;return}
      for(let q of W[i].opts){pay();if(J&mask[q.j])continue;join(i+1,J|mask[q.j],B|q.extra)}
     }
     join(1,mask[first.j],first.extra);
     if(best<Infinity)viable.push({...first,joint:best});else metrics.jointBranches++;
    }
    if(!viable.length){metrics.jointPrunes++;seen.add(I);return null}
    options=viable;
   }
   options.sort((a,b)=>(a.joint??a.k)-(b.joint??b.k)||a.k-b.k||a.j-b.j);
   for(let {j,extra,k} of options){pay();let G=F;for(let b=extra;b;b&=b-1n){pay();G|=pm[(b&-b).toString(2).length-1]}path.push(j);let z=go(I|mask[j],R|extra,G,rc+k,useTransport?update(K,extra):undefined,useTransport?A&~collision[j]:undefined);path.pop();if(z)return z}
   seen.add(I);return null
  }
  let z=go(0n,0n,H,0,classes,avail);return {status:z?"WITNESS":"SCOPED_REFUSED",work,...metrics,...z}
 }catch(e){if(e===stop)return {status:"UNKNOWN",work,...metrics};throw e}
}
function campaign(mode='base'){let s=369225,rnd=n=>{s=(Math.imul(s,1664525)+1013904223)>>>0;return(s>>>8)%n},T={fixtures:0,subsets:0,queries:0,positive:0,negative:0,caps:0,mandatoryPrunes:0};
 for(let t=0;t<450;t++){let n=3*(2+rnd(4)),P=Array.from({length:n/3-1},(_,i)=>i),C=P.map(i=>[3*i,3*i+1,3*i+2]);for(let i=0;i<3+rnd(10);i++){let a=new Set();while(a.size<3)a.add(rnd(n));C.push([...a])}if(t%4===0)C.push([n-3,n-2,n-1]);
 let best=Infinity;for(let a=0;a<2**C.length;a++){T.subsets++;let Y=C.flatMap((_,j)=>a>>j&1?[j]:[]);if(Y.length===n/3&&new Set(Y.flatMap(j=>C[j])).size===n)best=Math.min(best,P.filter(j=>!Y.includes(j)).length)}
 for(let L=0;L<=P.length;L++){let z=anchored(n,C,P,L,10000000,mode),yes=best<=L;if((z.status==="WITNESS")!==yes||z.status==="UNKNOWN")throw Error("gain oracle");if(anchored(n,C,P,L,z.work-1,mode).status!=="UNKNOWN")throw Error("cap");T.queries++;T.caps++;T.positive+=Number(yes);T.negative+=Number(!yes);T.mandatoryPrunes+=z.mandatoryPrunes}T.fixtures++
 }return T
}
function runActual(n,C,row,cap=25000000){
 let work=0,results=[],T={completed:0,unknown:0,nodes:0,checks:0,memo:0,mandatoryPrunes:0};
 // Round-robin wider owner budgets; use actual retained original states.
 for(let L of [4,6,8,12,63])for(let w of row.records){if(cap-work<1000)return {status:"UNKNOWN",work,T,results};let z=anchored(n,C,w.P,L,Math.min(L<=6?600000:1000000,cap-work));work+=z.work;T.nodes+=z.nodes;T.checks+=z.checks;T.memo+=z.memo;T.mandatoryPrunes+=z.mandatoryPrunes;T.completed+=Number(z.status==="SCOPED_REFUSED");T.unknown+=Number(z.status==="UNKNOWN");results.push({i:w.i,L,...z});if(z.status==="WITNESS")return {status:"WITNESS",work,T,results,chosen:z.chosen,predecessor:w.P}}
 return {status:"UNKNOWN",work,T,results}
}
function run(){let results=[];G.wideCampaign({},0,(n,C,_,o)=>{if(n===192&&C.length===576&&o.seed<=370)results.push({seed:o.seed,...runActual(n,C,old.find(x=>x.seed===o.seed))});return {}});return results}
module.exports={anchored,campaign,runActual,run};if(require.main===module)console.log(JSON.stringify({tests:campaign(),results:run()}));
