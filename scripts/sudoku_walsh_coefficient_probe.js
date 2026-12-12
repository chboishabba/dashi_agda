// Exact BigInt signed character sums; bounded rank, no assignment traversal.
function walsh(n,clues,cap=18){
 const m=n*n,h=m*m,N=h*m,inc=Array.from({length:N},(_,i)=>{const r=Math.floor(i/h),c=Math.floor(i/m)%m,d=i%m;return [r*m+c,h+r*m+d,2*h+c*m+d,3*h+(Math.floor(r/n)*n+Math.floor(c/n))*m+d]}),rows=Array.from({length:4*h},()=>[]);
 inc.forEach((qs,i)=>qs.forEach(q=>rows[q].push(i)));
 const l=Array(N).fill(true),u=Array(4*h).fill(true),fixed=[];
 const bit=i=>1n<<BigInt(i);
 function select(i){if(!l[i])return false;fixed.push(i);for(const q of inc[i]){u[q]=false;for(const j of rows[q])l[j]=false}return true}
 for(let c=0;c<h;c++)if(clues[c]&&!select(c*m+clues[c]-1))return {count:0n,support:0n,rank:0,frequencies:0};
 while(true){let force=-1;for(let q=0;q<u.length;q++)if(u[q]){const a=rows[q].filter(i=>l[i]);if(a.length===0)return {count:0n,support:0n,rank:0,frequencies:0};if(a.length===1&&force<0)force=a[0]}if(force<0)break;select(force)}
 let target=0n,base=0n;for(let q=h;q<4*h;q++)if(u[q])target|=bit(q);
 const basis=new Map(),groups=[];
 function reduce(x){let c=0n;while(x){const k=x.toString(2).length-1,b=basis.get(k);if(!b)return [x,c];x^=b.v;c^=bit(b.i)}return [0n,c]}
 for(let q=0;q<h;q++)if(u[q]){const terms=rows[q].filter(i=>l[i]).map(i=>[i,inc[i].slice(1).reduce((v,j)=>v|bit(j),0n)]);if(!terms.length)return {count:0n,support:0n,rank:0,frequencies:0};const first=terms[0][1];base^=first;const diff=terms.map(([i,v])=>[i,v^first]);groups.push(diff);for(const [,v] of diff){const [x]=reduce(v);if(x)basis.set(x.toString(2).length-1,{v:x,i:basis.size})}}
 const [remainder,beta]=reduce(target^base),rank=basis.size;
 if(remainder)return {count:0n,support:0n,rank,frequencies:0};
 if(rank>cap)return {rank,refused:true};
 const gs=groups.map(g=>g.map(([i,v])=>[i,Number(reduce(v)[1])]));
 function sign(x){x^=x>>>16;x^=x>>>8;x^=x>>>4;return (0x6996>>(x&15))&1?-1n:1n}
 let total=0n,marks=Array(N).fill(0n),L=1<<rank;
 for(let w=0;w<L;w++){
  const factors=gs.map(g=>g.reduce((v,[,a])=>v+sign(w&a),0n)),pre=[1n],post=Array(gs.length+1).fill(1n);
  for(let j=0;j<gs.length;j++)pre.push(pre[j]*factors[j]);for(let j=gs.length-1;j>=0;j--)post[j]=post[j+1]*factors[j];
  const s=sign(w&Number(beta));total+=s*pre[gs.length];
  for(let j=0;j<gs.length;j++){const v=s*pre[j]*post[j+1];if(v)for(const [i,a] of gs[j])marks[i]+=v*sign(w&a)}
 }
 const den=BigInt(L);if(total%den||total<0n)throw Error("bad total");let count=total/den,support=0n;for(let i=0;i<N;i++){if(marks[i]%den||marks[i]<0n||marks[i]>total)throw Error("bad marginal");if(marks[i])support|=bit(i)}if(count)for(const i of fixed)support|=bit(i);
 return {count,support,rank,frequencies:L};
}
function campaign(){
 const ps=[];function perm(a){if(a.length===4){ps.push(a);return}for(let i=1;i<=4;i++)if(!a.includes(i))perm([...a,i])}perm([]);const boards=[];for(const a of ps)for(const b of ps)for(const c of ps)for(const d of ps){const v=[...a,...b,...c,...d];if([0,1,2,3].every(i=>new Set([v[i],v[i+4],v[i+8],v[i+12]]).size===4)&&[0,2,8,10].every(i=>new Set([v[i],v[i+1],v[i+4],v[i+5]]).size===4))boards.push(v)}if(boards.length!==288)throw Error("oracle");
 let seed=369;function rng(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed}
 let paid=0,refused=0,frequencies=0,status=[0,0,0],maxRank=0;
 for(let k=0;k<128;k++){const clues=boards[k%288].map(d=>rng()%100<25+k%65?d:0);if(k%5===0)clues[k%16]=k%4+1;const e=boards.filter(b=>clues.every((d,i)=>!d||d===b[i]));let sup=0n;for(const b of e)b.forEach((d,i)=>sup|=1n<<BigInt(4*i+d-1));const r=walsh(2,clues,16);maxRank=Math.max(maxRank,r.rank);if(r.refused){refused++;continue}if(r.count!==BigInt(e.length)||r.support!==sup)throw Error("Walsh discrepancy "+k);paid++;frequencies+=r.frequencies;status[Math.min(2,e.length)]++}
 const collision=walsh(2,[..."1003200000000000"].map(Number));const hard=walsh(3,[..."100007090030020008009600500005300900010080002600004000300000010040000007007000300"].map(Number));const empty=walsh(2,Array(16).fill(0));
 return {cases:128,paid,refused,status,frequencies,maxRank,collision:{rank:collision.rank,count:String(collision.count),support:collision.support.toString(2).replace(/0/g,"").length,frequencies:collision.frequencies},hard,empty}
}
console.log(JSON.stringify(campaign(),null,2));
