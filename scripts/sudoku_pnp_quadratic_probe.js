// Independent BigInt affine/Boolean quadratic row-span campaign.
function quadraticCampaign(){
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
 const ps=[];function perm(a){if(a.length===4){ps.push(a);return}for(let i=1;i<=4;i++)if(!a.includes(i))perm([...a,i])}perm([]);const boards=[];for(let a of ps)for(let b of ps)for(let c of ps)for(let d of ps){let v=[...a,...b,...c,...d];if([0,1,2,3].every(i=>new Set([v[i],v[i+4],v[i+8],v[i+12]]).size===4)&&[0,2,8,10].every(i=>new Set([v[i],v[i+1],v[i+4],v[i+5]]).size===4))boards.push(v)}if(boards.length!==288)throw Error("oracle");
 let seed=369;function rng(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed}let t=topology(2),stats={cases:512,rootDead:0,affineDead:0,quadraticDead:0,productive:0,removed:0,linear:0,initialFree:0,finalFree:0,originalModels:0,pairQueries:0,pairExclusions:0,pairImplications:0};
 for(let k=0;k<512;k++){let clues=boards[k%288].map(d=>rng()%100<k%80?d:0);if(k%5===0)clues[k%16]=k%4+1;if(k%11===0)clues[rng()%16]=1+rng()%4;let expected=boards.filter(b=>clues.every((d,i)=>!d||d===b[i])),r=contract(t,root(t,clues));stats.originalModels+=expected.length;
 if(r.dead){if(expected.length)throw Error("false contradiction "+k);if(r.rootDead)stats.rootDead++;else if(r.affineDead)stats.affineDead++;else stats.quadraticDead++;continue}
 const f=new Set(r.fixed);for(let b of expected)for(let i=0;i<b.length;i++){let id=4*i+b[i]-1;if(!f.has(id)&&!r.l[id])throw Error("lost model "+k);}
 for(let b of expected)for(let i of r.ones)if(b[Math.floor(i/4)]!==i%4+1)throw Error("false forced one");
 for(let b of expected){let selected=new Set(b.map((d,i)=>4*i+d-1));for(let [i,j,implies] of r.rules)if(selected.has(i)&&selected.has(j)!==implies)throw Error("false pair rule "+k)}
 stats.pairQueries+=r.queries;stats.pairExclusions+=r.rules.filter(x=>!x[2]).length;stats.pairImplications+=r.rules.filter(x=>x[2]).length;
 if(r.removed.length)stats.productive++;stats.removed+=r.removed.length;stats.linear+=r.stats.reduce((s,x)=>s+x.linear,0);stats.initialFree+=r.initial;stats.finalFree+=r.final;
 }
 let hard=topology(3),clues=[..."100007090030020008009600500005300900010080002600004000300000010040000007007000300"].map(Number),s=root(hard,clues),r=contract(hard,s);
 // Independent complete count-to-two search is an oracle only, not the new producer.
 function oracle(l,u){let best=null;for(let q=0;q<u.length;q++)if(u[q]){let a=hard.rows[q].filter(i=>l[i]);if(!a.length)return [];if(best===null||a.length<best.length)best=a}if(best===null)return [[]];let out=[];for(let i of best){let z=l.slice(),v=u.slice();for(let q of hard.inc[i]){v[q]=false;for(let j of hard.rows[q])z[j]=false}for(let a of oracle(z,v)){out.push([i,...a]);if(out.length===2)return out}}return out}
 let before=oracle(s.l,s.u),after=oracle(r.l,s.u);let canonical=x=>JSON.stringify(x.map(a=>a.sort((a,b)=>a-b)).sort());if(before.length!==1||canonical(before)!==canonical(after))throw Error("hard oracle");let local=[];for(let b=0;b<9;b++){let br=Math.floor(b/3),bc=b%3,cells=Array.from({length:9},(_,i)=>(br*3+Math.floor(i/3))*9+bc*3+i%3).filter(q=>s.u[q]),rules=r.rules.filter(([i])=>Math.floor((hard.inc[i][3]-243)/9)===b),chosen=[],before=0,after=0;
 function visit(k,used){if(k===cells.length){before++;let set=new Set(chosen);if(rules.every(([i,j,p])=>!set.has(i)||set.has(j)===p))after++;return}for(let i of hard.rows[cells[k]])if(r.l[i]&&hard.inc[i].every(q=>!used.has(q))){chosen.push(i);let next=new Set(used);for(let q of hard.inc[i])next.add(q);visit(k+1,next);chosen.pop()}}visit(0,new Set());local.push({before,after})}
 let selected=new Set(after[0]);if(r.rules.some(([i,j,p])=>selected.has(i)&&selected.has(j)!==p))throw Error("hard rule");
 return {small:stats,hard:{pairQueries:r.queries,pairExclusions:r.rules.filter(x=>!x[2]).length,pairImplications:r.rules.filter(x=>x[2]).length,local,live:s.l.filter(Boolean).length,initial:r.initial,final:r.final,stats:r.stats,zero:r.zeros,one:r.ones,removed:r.removed,oracleCount:after.length}}
}
console.log(JSON.stringify(quadraticCampaign(),null,2));
