"use strict";
// Hole-rooted original exchange. Only a replayed original witness is promoted.
function rooted(C,n,X,R,opts={}){
 const ck=(v,m)=>{if(!v)throw Error(m)},bit=i=>1n<<BigInt(i),ids=function*(b){while(b){let k=b&-b;yield k.toString(2).length-1;b^=k;}},pop=b=>{let n=0;while(b){b&=b-1n;n++;}return n;};
 const M=C.map(c=>c.reduce((a,r)=>a|bit(r),0n)),owner=Array(n).fill(-1),Xset=new Set(X),Rset=new Set(R),posts=Array.from({length:n},()=>[]),all=bit(n)-1n;
 let covered=0n;for(const j of X){ck(!(covered&M[j]),"incumbent");covered|=M[j];for(const r of C[j])owner[r]=j;}
 ck(X.length*3===n-3,"one deficit");
 const holes=all^covered,release=C.map(c=>c.reduce((a,r)=>owner[r]<0?a:a|bit(owner[r]),0n));
 for(let j=0;j<C.length;j++)if(!Xset.has(j))for(const r of C[j])posts[r].push(j);
 const T={nodes:0,choices:0,depthPrunes:0,emptyPrunes:0,maxDepth:0,rootHoles:[...ids(holes)],bestHoleCount:n,cap:opts.nodes??100000,depth:opts.depth??64};
 let found=null,open=false;
 const seed=opts.seed??369,hash=j=>Math.imul((j+1)^seed,0x9e3779b1)>>>0;
 function visit(U,paid,D,Y){
   if(T.nodes>=T.cap){open=true;return false;}
   T.nodes++;T.maxDepth=Math.max(T.maxDepth,Y.length);T.bestHoleCount=Math.min(T.bestHoleCount,pop(U));
   if(!U){const W=X.filter(j=>!(D&bit(j))).concat(Y);ck(W.length===n/3&&new Set(W.flatMap(j=>C[j])).size===n,"witness replay");found={W,Y:Y.slice(),released:[...ids(D)]};return true;}
   if(Y.length>=T.depth){T.depthPrunes++;return false;}
   let choices=null;
   for(const r of ids(U)){
     const p=[];
     for(const j of posts[r])if(!(M[j]&paid)){
       T.choices++;
       const d=release[j]&~D,add=pop(d);
       // At a full endpoint |Y|=|D|+1. This is a necessary depth bound.
       if(pop(D)+add+1>T.depth)continue;
       p.push({j,d,add});
     }
     if(!p.length){T.emptyPrunes++;return false;}
     if(choices===null||p.length<choices.length)choices=p;
     if(choices.length===1)break;
   }
   for(const q of choices){
     let rows=0n;for(const j of ids(q.d))rows|=M[j];q.next=(U|rows)&~(paid|M[q.j]);
     q.rank=(opts.preferR?Number(!Rset.has(q.j)):0);
   }
   choices.sort((a,b)=>a.add-b.add||pop(a.next)-pop(b.next)||a.rank-b.rank||hash(a.j)-hash(b.j));
   for(const q of choices){if(visit(q.next,paid|M[q.j],D|q.d,Y.concat(q.j)))return true;if(open)return false;}
   return false;
 }
 visit(holes,0n,0n,[]);
 return {status:found?"WITNESS":open?"UNKNOWN":"NO_TRADE_AT_DEPTH_UNVERIFIED",found,T};
}
module.exports={rooted};
