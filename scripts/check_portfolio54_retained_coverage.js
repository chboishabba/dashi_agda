"use strict";
// Portfolio 54: independent finite arithmetic and exact-cover comparator.
const assert=(p,m)=>{if(!p)throw Error(m)};
let seed=540369, rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
function campaign(){
 let thermal=0,strict=0,cover=0,tuples=0,removed=0,extra=0,refused=0,positive=0;
 // Uniform short law on 16 points in four retained fibres of size four.
 // r and f integer numerators; r represents likelihood scaled by its mean.
 for(let t=0;t<512;t++){
  let r=Array.from({length:16},()=>BigInt(1+rnd(31))),f=Array.from({length:16},()=>BigInt(rnd(41)-20)), R=r.reduce((a,b)=>a+b,0n);
  let x=r.map(v=>16n*v-R), F=f.reduce((a,b)=>a+b,0n), y=f.map(v=>16n*v-F);
  let X=[],Y=[];for(let i=0;i<16;i+=4){let a=x.slice(i,i+4).reduce((a,b)=>a+b,0n),b=y.slice(i,i+4).reduce((a,b)=>a+b,0n);for(let j=0;j<4;j++){X.push(a);Y.push(b)}}
  let dot=(a,b)=>a.reduce((s,v,i)=>s+v*b[i],0n), sub=(a,b)=>a.map((v,i)=>4n*v-b[i]), dx=sub(x,X),dy=sub(y,Y), xx=x.map(v=>4n*v), yy=y.map(v=>4n*v);
  assert(dot(xx,yy)===dot(X,Y)+dot(dx,dy),"signed split");assert(dot(xx,xx)===dot(X,X)+dot(dx,dx),"likelihood energy");assert(dot(yy,yy)===dot(Y,Y)+dot(dy,dy),"score energy");assert(dot(X,dy)===0n&&dot(dx,Y)===0n,"cross orthogonality");assert(dot(dx,dy)**2n<=dot(dx,dx)*dot(dy,dy),"residual CS");assert(dot(X,Y)**2n<=dot(X,X)*dot(Y,Y),"retained CS");assert(dot(dx,dx)<=dot(xx,xx),"improvement");thermal+=7;if(dot(X,X)>0n)strict++;
 }
 function close(D,missing,strong){
  D=D.map(g=>g.slice());let deleted=0,rounds=0;
  for(;;){rounds++;let E=D.map((g,i)=>g.filter(a=>{
   let available=a;
   for(let j=0;j<D.length;j++)if(j!==i){
    let live=D[j].filter(b=>(a&b)===0);if(!live.length)return false;
    for(let b of live)available|=b;
   }
   return !strong||(available&missing)===missing;
  }));
  let d=D.reduce((s,g,i)=>s+g.length-E[i].length,0);deleted+=d;D=E;if(!d||D.some(g=>!g.length))return {D,deleted,rounds};
  }
 }
 for(let t=0;t<800;t++){
  let R=3+rnd(5),G=2+rnd(4),U=(1<<R)-1,bank=rnd(1<<R),missing=U^bank;
  let D=Array.from({length:G},()=>Array.from({length:1+rnd(4)},()=>rnd(1<<R)).filter(a=>(a&bank)===0));
  let weak=close(D,missing,false),full=close(D,missing,true),sol=[];
  function visit(i,b,choice){if(i===G){tuples++;if(b===U)sol.push(choice);return}for(let a of D[i])if(!(b&a))visit(i+1,b|a,choice.concat(a))}
  visit(0,bank,[]);
  for(let s of sol){assert(s.every((a,i)=>full.D[i].includes(a)),"preservation");positive++}
  assert(!full.D.some(g=>!g.length)||!sol.length,"sound refusal");
  // On a nonempty weak fixed point stronger closure is a subset.
  if(!weak.D.some(g=>!g.length)){assert(full.D.every((g,i)=>g.every(a=>weak.D[i].includes(a))),"dominance");if(full.D.some(g=>!g.length))extra++;}
  if(full.D.some(g=>!g.length))refused++;removed+=full.deleted;cover++;
 }
 // Three owners, three rows: every pair can avoid overlap, no exact cover.
 let hole=close([[1,2],[1,2],[1,2]],3,true);assert(hole.D.every(g=>g.length===2),"pairwise obstruction must survive");
 // One available row is never supported when first choice pays row 0.
 let witness=close([[1,2],[1,4]],7,true);assert(witness.D.some(g=>!g.length),"row-union rejection");
 return {thermal,strict,cover,tuples,positive,removed,extra,refused,negative_controls:2};
}
if(typeof module!=="undefined")module.exports={campaign};
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(campaign()));
