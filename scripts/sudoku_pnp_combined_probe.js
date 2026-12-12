// Independent BigInt regional transfer and semijoin campaign.
function combinedCampaign(){
 const quadratic=(()=>{
 const bit=i=>1n<<BigInt(i),high=x=>x.toString(2).length-1;
 function topology(n){let m=n*n,h=m*m,N=h*m,inc=Array.from({length:N},(_,i)=>{let r=Math.floor(i/h),c=Math.floor(i/m)%m,d=i%m;return [r*m+c,h+r*m+d,2*h+c*m+d,3*h+(Math.floor(r/n)*n+Math.floor(c/n))*m+d]}),rows=Array.from({length:4*h},()=>[]);inc.forEach((qs,i)=>qs.forEach(q=>rows[q].push(i)));return {n,m,h,N,inc,rows}}
 function root(t,clues){let {m,h,N,inc,rows}=t,l=Array(N).fill(true),u=Array(4*h).fill(true),fixed=[];function choose(i){if(!l[i])return false;fixed.push(i);for(let q of inc[i]){u[q]=false;for(let j of rows[q])l[j]=false}return true}for(let c=0;c<h;c++)if(clues[c]&&!choose(c*m+clues[c]-1))return null;while(true){let i=-1;for(let q=0;q<u.length;q++)if(u[q]){let a=rows[q].filter(i=>l[i]);if(!a.length)return null;if(a.length===1&&i<0)i=a[0]}if(i<0)break;choose(i)}return {l,u,fixed}}
 function echelon(rs){let b=new Map();for(let x of rs){while(x>1n){let p=high(x);if(b.has(p))x^=b.get(p);else{b.set(p,x);break}}if(x===1n)return null}return b}
 function chart(b,d){let a=[],f=0;for(let i=1;i<=d;i++){if(!b.has(i)){a.push(bit(++f));continue}let r=b.get(i),v=r&1n;for(let j=1;j<i;j++)if(r&bit(j))v^=a[j-1];a.push(v)}if(f!==d-b.size)throw Error("chart rank");return [a,f]}
 function contract(t,s){if(!s)return {dead:true,rootDead:true};let ids=s.l.flatMap((v,i)=>v?[i]:[]),ix=new Map(ids.map((v,i)=>[v,i])),fib=t.rows.filter((_,q)=>s.u[q]).map(r=>r.filter(i=>s.l[i]).map(i=>ix.get(i))),lin=fib.map(r=>r.reduce((a,i)=>a^bit(i+1),1n)),b=echelon(lin);
 if(!b)return {dead:true,affineDead:true};let [a,d]=chart(b,ids.length),initial=d,stats=[],original=s.l.slice(),finalBasis=null,multiply=null;
 for(let round=0;round<=ids.length;round++){
 const pair=(i,j)=>d+1+(j-1)*(j-2)/2+i-1;
 function mul(x,y){let z=0n;for(let i=0;i<=d;i++)if(x&bit(i))for(let j=0;j<=d;j++)if(y&bit(j)){let p=i===0?j:j===0||i===j?i:pair(Math.min(i,j),Math.max(i,j));z^=bit(p)}return z}
 let eq=[];for(let r of fib)for(let i=0;i<r.length;i++)for(let j=i+1;j<r.length;j++)eq.push(mul(a[r[i]],a[r[j]]));
 let b=echelon(eq);if(!b)return {dead:true,quadraticDead:true,initial,stats};let ls=[...b].filter(([p])=>p<=d).map(([p,r])=>r);stats.push({free:d,liftRank:b.size,linear:ls.length,rows:eq.length});
 if(!ls.length){finalBasis=b;multiply=mul;break;}let [c,e]=chart(echelon(ls),d);if(e>=d)throw Error("non-descent");a=a.map(v=>{let z=v&1n;for(let i=1;i<=d;i++)if(v&bit(i))z^=c[i-1];return z});d=e;
 }
 const zeros=[],ones=[];for(let j=0;j<ids.length;j++){if(a[j]===0n)zeros.push(ids[j]);else if(a[j]===1n)ones.push(ids[j]);}
 const l=original.slice();for(let i of zeros)l[i]=false;for(let i of ones){if(!l[i])return {dead:true,quadraticDead:true,initial,stats};for(let q of t.inc[i])for(let j of t.rows[q])if(j!==i)l[j]=false;}
 const groups=Array.from({length:t.m},()=>[]);for(let j=0;j<ids.length;j++)if(l[ids[j]])groups[Math.floor((t.inc[ids[j]][3]-3*t.h)/t.m)].push(j);
 function implied(x){while(x){let p=high(x);if(!finalBasis.has(p))return false;x^=finalBasis.get(p)}return true}
 let rules=[],queries=0;for(let g of groups)for(let j=0;j<g.length;j++)for(let k=j+1;k<g.length;k++){let p=g[j],q=g[k],i=ids[p],z=ids[q];if(t.inc[i].some(v=>t.inc[z].includes(v)))continue;queries++;let prod=multiply(a[p],a[q]);if(implied(prod)){rules.push([i,z,false]);continue}if(implied(prod^a[p]))rules.push([i,z,true]);if(implied(prod^a[q]))rules.push([z,i,true])}
 return {dead:false,initial,final:d,stats,zeros,ones,removed:ids.filter(i=>!l[i]),l,fixed:s.fixed,rules,queries}
 }

return {contract};})();
 const cap=x=>Math.min(x,2),bit=q=>1n<<BigInt(q);
 function topo(n){const m=n*n,h=m*m;const inc=Array.from({length:h*m},(_,i)=>{const r=Math.floor(i/h),c=Math.floor(i/m)%m,d=i%m;return [r*m+c,h+r*m+d,2*h+c*m+d,3*h+(Math.floor(r/n)*n+Math.floor(c/n))*m+d]});const rows=Array.from({length:4*h},()=>[]);inc.forEach((qs,i)=>qs.forEach(q=>rows[q].push(i)));return {n,m,h,inc,rows}}
 function solve(t,clues,reverse=false){const {n,m,h,inc,rows}=t;let l=Array(inc.length).fill(true),u=Array(rows.length).fill(true),fixed=[];function choose(i){if(!l[i])return false;fixed.push(i);for(const q of inc[i]){u[q]=false;for(const j of rows[q])l[j]=false}return true}for(let i=0;i<h;i++)if(clues[i]&&!choose(i*m+clues[i]-1))return {count:0,support:0n};while(true){let i=-1;for(let q=0;q<u.length;q++)if(u[q]){let a=rows[q].filter(i=>l[i]);if(!a.length)return {count:0,support:0n};if(a.length===1&&i<0)i=a[0]}if(i<0)break;choose(i)}
 const original=quadratic.contract(t,{l,u,fixed});
 if(original.dead)return {count:0,support:0n};
 l=original.l;
 const rules=original.rules;
 const stats={trans:0,lineChecks:0,products:0,joins:0,removed:0,filterSlots:0,passes:0,wakes:0,pushes:0,projectionSlots:0,zeroes:0,rank:[],initial:[],filtered:[],bands:[],gramFiltered:0},boxes=[];
 for(let b=0;b<n;b++)for(let c=0;c<n;c++){
 let cells=Array.from({length:m},(_,i)=>(b*n+Math.floor(i/n))*m+c*n+i%n).filter(q=>u[q]);if(reverse)cells.reverse();
 let dp=new Map([[0n,[1,0n]]]),last=new Map(),basis=new Map();
 let opts=cells.map((q,k)=>{const terms=rows[q].filter(i=>l[i]).map(i=>{for(let j of inc[i].slice(1))last.set(j,k);return [i,inc[i].slice(1).reduce((s,j)=>s|bit(j),0n)]});for(let [,v] of terms){let x=v^terms[0][1];while(x){let p=x.toString(2).length-1;if(basis.has(p))x^=basis.get(p);else{basis.set(p,x);break}}}return terms});
 let required=[];for(let q=3*h+(b*n+c)*m;q<3*h+(b*n+c+1)*m;q++)if(u[q])required.push(q);
 if(required.some(q=>!last.has(q)))dp.clear();
 for(let k=0;k<cells.length;k++){let expire=0n;for(let q of required)if(last.get(q)===k)expire|=bit(q);let next=new Map();for(let [key,[cnt,sup]] of dp)for(let [i,v] of opts[k]){stats.trans++;if(key&v)continue;let z=key|v;if((z&expire)!==expire)continue;z&=~expire;let old=next.get(z);if(old){old[0]=cap(old[0]+cnt);old[1]|=sup|bit(i)}else next.set(z,[cnt,sup|bit(i)])}dp=next}
 const mask=(1n<<BigInt(2*h))-1n;const boxId=b*n+c,localRules=rules.filter(([i])=>Math.floor((inc[i][3]-3*h)/m)===boxId);
 const before=dp.size;const table=[...dp].filter(([_,[,sup]])=>localRules.every(([i,j,p])=>!(sup&bit(i))||Boolean(sup&bit(j))===p)).map(([key,v])=>({r:key&mask,c:key&~mask,v}));
 stats.gramFiltered+=before-table.length;boxes.push(table);stats.rank.push(basis.size);stats.initial.push(table.length);
 }
 function target(dir,g){let full=0n;for(let q=(dir==='r'?h:2*h)+g*n*m;q<(dir==='r'?h:2*h)+(g+1)*n*m;q++)if(u[q])full|=bit(q);return full}
 function tuples(sets,full,accept){if(sets.some(s=>!s.size))return;let p=sets.map((_,i)=>i).sort((a,b)=>sets[a].size-sets[b].size);if(n===2){for(let a of sets[p[0]]){stats.lineChecks++;if(a&~full)continue;let b=full^a;if(sets[p[1]].has(b))accept([[p[0],a],[p[1],b]])}}else{for(let a of sets[p[0]])for(let b of sets[p[1]]){stats.lineChecks++;if(a&b||(a|b)&~full)continue;let c=full^(a|b);if(sets[p[2]].has(c))accept([[p[0],a],[p[1],b],[p[2],c]])}}}
 if(reverse){while(true){let changed=0;stats.passes++;for(let dir of ['r','c'])for(let g=0;g<n;g++){let ids=Array.from({length:n},(_,k)=>dir==='r'?g*n+k:k*n+g);let sets=ids.map(i=>{stats.filterSlots+=boxes[i].length;return new Set(boxes[i].map(v=>v[dir]))}),ok=ids.map(()=>new Set());tuples(sets,target(dir,g),keys=>{for(const [i,k] of keys)ok[i].add(k)});for(let j=0;j<n;j++){let i=ids[j],old=boxes[i].length;stats.filterSlots+=old;boxes[i]=boxes[i].filter(x=>ok[j].has(x[dir]));changed+=old-boxes[i].length}}stats.removed+=changed;if(!changed)break}}else{
 const counts=boxes.map(box=>{let a=[new Map(),new Map()];for(let x of box){for(let [j,k] of [x.r,x.c].entries()){a[j].set(k,(a[j].get(k)||0)+1);stats.projectionSlots++}}return a});
 const queue=Array.from({length:2*n},(_,i)=>i),queued=Array(2*n).fill(true);stats.pushes+=queue.length;
 while(queue.length){let line=queue.shift();queued[line]=false;stats.wakes++;let axis=Math.floor(line/n),g=line%n,dir=axis?"c":"r",ids=Array.from({length:n},(_,k)=>axis?k*n+g:g*n+k);
 let sets=ids.map(i=>{stats.projectionSlots+=counts[i][axis].size;return new Set(counts[i][axis].keys())}),ok=ids.map(()=>new Set());
 tuples(sets,target(dir,g),keys=>{for(let [j,k] of keys){stats.projectionSlots++;ok[j].add(k)}});
 for(let j=0;j<n;j++){let i=ids[j],kept=[];stats.filterSlots+=boxes[i].length;for(let x of boxes[i]){if(ok[j].has(x[dir])){kept.push(x);continue}stats.removed++;let gone=[false,false];for(let [k,key] of [x.r,x.c].entries()){stats.projectionSlots++;let v=counts[i][k].get(key);if(!v)throw Error("stale key count");if(v===1){counts[i][k].delete(key);gone[k]=true;stats.zeroes++}else counts[i][k].set(key,v-1)}
 if(gone[1-axis]){let other=axis?Math.floor(i/n):n+i%n;if(!queued[other]){queued[other]=true;queue.push(other);stats.pushes++}}}boxes[i]=kept}
 }
 for(let i=0;i<boxes.length;i++)for(let a=0;a<2;a++){let c=new Map();for(let x of boxes[i]){let k=a?x.c:x.r;c.set(k,(c.get(k)||0)+1)}if(c.size!==counts[i][a].size||[...c].some(([k,v])=>counts[i][a].get(k)!==v))throw Error("projection parity")}
 }
 stats.filtered=boxes.map(a=>a.length);
 let bands=[];for(let b=0;b<n;b++){let gs=boxes.slice(b*n,(b+1)*n).map(box=>{let g=new Map();for(let x of box){stats.filterSlots++;if(!g.has(x.r))g.set(x.r,[]);g.get(x.r).push(x)}return g});let out=new Map();tuples(gs.map(g=>new Set(g.keys())),target('r',b),keys=>{let a=keys.map(([i,k])=>gs[i].get(k));function add(x){stats.products++;let key=x.reduce((z,v)=>z|v.c,0n),count=x.reduce((z,v)=>cap(z*v.v[0]),1),sup=x.reduce((z,v)=>z|v.v[1],0n);let old=out.get(key);if(old){old[0]=cap(old[0]+count);old[1]|=sup}else out.set(key,[count,sup])}if(n===2){for(let x of a[0])for(let y of a[1])add([x,y])}else{for(let x of a[0])for(let y of a[1])for(let z of a[2])add([x,y,z])}});bands.push(out);stats.bands.push(out.size)}
 let full=0n;for(let q=2*h;q<3*h;q++)if(u[q])full|=bit(q);let count=0,support=0n;let old=stats.lineChecks;tuples(bands.map(b=>new Set(b.keys())),full,keys=>{let v=keys.map(([i,k])=>bands[i].get(k));count=cap(count+v.reduce((z,x)=>cap(z*x[0]),1));for(let x of v)support|=x[1]});stats.joins=stats.lineChecks-old;stats.lineChecks=old;if(count)for(let i of fixed)support|=bit(i);return {count,support,stats,bands}
 }
 const ps=[];function perm(a){if(a.length===4){ps.push(a);return}for(let i=1;i<=4;i++)if(!a.includes(i))perm([...a,i])}perm([]);const boards=[];for(let a of ps)for(let b of ps)for(let c of ps)for(let d of ps){const v=[...a,...b,...c,...d];if([0,1,2,3].every(i=>new Set([v[i],v[i+4],v[i+8],v[i+12]]).size===4)&&[0,2,8,10].every(i=>new Set([v[i],v[i+1],v[i+4],v[i+5]]).size===4))boards.push(v)}if(boards.length!==288)throw Error("oracle");let seed=369;function rng(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed}
 let t=topo(2),counts=[0,0,0],total={trans:0,lineChecks:0,products:0,joins:0,removed:0,filterSlots:0,wakes:0,pushes:0,projectionSlots:0,zeroes:0,gramFiltered:0},sweep={lineChecks:0,filterSlots:0,passes:0};function check(a,b){if(a.count!==b.count||a.support!==b.support)throw Error("reverse result");if(a.bands)for(let i=0;i<a.bands.length;i++){if(a.bands[i].size!==b.bands[i].size)throw Error("reverse size");for(let [k,[c,s]] of a.bands[i]){let x=b.bands[i].get(k);if(!x||x[0]!==c||x[1]!==s)throw Error("reverse coefficient")}}}
 for(let k=0;k<512;k++){let clues=boards[k%288].map(d=>rng()%100<k%80?d:0);if(k%5===0)clues[k%16]=k%4+1;if(k%11===0)clues[rng()%16]=1+rng()%4;let expected=boards.filter(b=>clues.every((d,i)=>!d||d===b[i])),sup=0n;for(let b of expected)b.forEach((d,i)=>sup|=bit(4*i+d-1));let a=solve(t,clues),b=solve(t,clues,true);check(a,b);if(a.count!==cap(expected.length)||a.support!==sup)throw Error("oracle mismatch "+k);counts[a.count]++;if(a.stats){for(let k in total)total[k]+=a.stats[k];for(let k in sweep)sweep[k]+=b.stats[k]}}
 let clues=[..."100007090030020008009600500005300900010080002600004000300000010040000007007000300"].map(Number),a=solve(topo(3),clues),b=solve(topo(3),clues,true);check(a,b);if(a.count!==1||a.support.toString(2).replace(/0/g,"").length!==81)throw Error("hard");
 return {oracle:{cases:512,counts,...total,sweep},hard:{count:a.count,support:81,forward:a.stats,reverse:b.stats}}
}
console.log(JSON.stringify(combinedCampaign(),null,2));
