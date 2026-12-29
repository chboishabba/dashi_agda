// §148: actual Cook prefix syntax, occurrence-output ABI, finite crossing
// replay controls. Classical crossing sequences; not universal S1.
"use strict";
const ck=(x,m)=>{if(!x)throw Error(m)};
const V=2,F=3,T=4,N=5,A=6,O=7;
function pin(i,b){const v=[V,...Array(i).fill(1),0];return [A,O,...v,b?F:T,O,N,...v,b?T:F]}
function chain(bits,offset){let z=[T];for(let i=bits.length-1;i>=0;i--)z=[A,...pin(offset+i,bits[i]),...z];return z}
function source(a,b){
 const m=a.length;ck(b.length===m&&m>0,"shape");const l=chain(a,0),r=chain(b,m),g=m*m;
 const tokens=[A,...l,...Array.from({length:g},()=>[A,T]).flat(),...r],bits=tokens.flatMap(t=>[t>>2&1,t>>1&1,t&1]);
 const start=3*(1+l.length),end=start+6*g,cuts=Array.from({length:end-start-1},(_,i)=>start+i);
 ck(bits.length===18*m*m+60*m+9,"grade");
 return {bits,cuts,start,end,word:[...a,...b].flatMap(x=>[x,x])}
}
// §149: syntactic occurrence orientation, with just two pinned IDs.
function occurrenceSource(a,b){
 const m=a.length;ck(m>0&&b.length===m,"shape");
 function block(bits){let z=[T];for(let i=bits.length-1;i>=0;i--)
  z=[A,O,T,...(bits[i]?[V,1,0]:[N,V,0]),...z];return z}
 const l=block(a),r=block(b),prefix=[A,...pin(0,0),A,...pin(1,1),A,...l];
 const tokens=[...prefix,...Array.from({length:m},()=>[A,T]).flat(),...r];
 const bits=tokens.flatMap(t=>[t>>2&1,t>>1&1,t&1]),start=3*prefix.length,end=start+6*m;
 ck(bits.length===42*m+81,"occurrence grade");
 return {bits,start,end,cuts:Array.from({length:end-start-1},(_,i)=>start+i),word:[0,0,1,1,...a,...b]}
}
// A single literal finite table for ALL m and both previous/new families
// restricted to variable names 0,1. Read original 3-bit token stream.
// Append one output per variable occurrence, irrespective of sign.
// Marker 3/4 restores the original last input bit; delimiter 5 separates
// the input and output. Head finally sits at first contiguous output bit.
function occurrenceUniform(){
 const rules=[],ids=new Map();
 function id(q){if(!ids.has(q)){ids.set(q,rules.length);rules.push([])}return ids.get(q)}
 id("init");const accept=id("accept");
 function edge(q,a,p,w,d){rules[id(q)][a]=[id(p),w,d]}
 for(let a of [0,1])edge("init",a,"init",a,1);
 edge("init",2,"back",5,-1);
 for(let a of [0,1])edge("back",a,"back",a,-1);
 edge("back",2,"read:",2,1);
 // Above transition preserves the left blank.
 for(let mode of ["read","var"])for(let prefix of ["","0","1","00","01","10","11"]){
  const q=mode+":"+prefix;
  for(let a of [0,1]){
   const p=prefix+a;
   if(p.length<3)edge(q,a,mode+":"+p,a,1);
   else{const t=parseInt(p,2);
    if(mode==="var"){if(t===0||t===1)edge(q,a,"append:"+t,3+a,1)}
    else edge(q,a,(t===V?"var":"read")+":",a,1)
   }
  }
 }
 edge("read:",5,"accept",5,1);
 for(let b of [0,1]){
  for(let a of [0,1,5])edge("append:"+b,a,"append:"+b,a,1);
  edge("append:"+b,2,"return",b,-1);
 }
 for(let a of [0,1,5])edge("return",a,"return",a,-1);
 for(let a of [3,4])edge("return",a,"read:",a-3,1);
 return {rules,accept}
}
function valid(bits,w){
 if(!w)return false;
 let p=0,k=0,ok=true,values=new Map();
 function tok(){ck(p+2<bits.length,"truncated");const t=4*bits[p]+2*bits[p+1]+bits[p+2];p+=3;return t}
 function expr(){
  const t=tok();if(t===F||t===T)return t===T;
  if(t===V){let i=0,z;while((z=tok())===1)i++;ck(z===0,"var");
   if(k>=w.length){ok=false;return false}
   const b=w[k++];if(values.has(i)&&values.get(i)!==b)ok=false;values.set(i,b);return !!b}
  if(t===N)return !expr();ck(t===A||t===O,"op");const a=expr(),b=expr();return t===A?a&&b:a||b
 }
 const z=expr();return z&&ok&&p===bits.length&&k===w.length
}
// Finite deterministic partial transition table, original symbols 0,1,
// blank 2. Trie fixture is intentionally nonuniform per finite m; after
// reading a source it returns the independently known unique word.
function fixture(pop,placement){
 const rules=[],trie=[new Map()],halt=()=>{rules.push([]);return rules.length-1};
 rules.push([]);const accept=halt();
 const newState=()=>{rules.push([]);return rules.length-1};
 for(const S of pop){let q=0;
  for(const bit of S.bits){if(!rules[q][bit])rules[q][bit]=[newState(),bit,1];q=rules[q][bit][0]}
  let h=S.bits.length,dest=placement==="left"?-S.word.length-1:placement==="middle"?S.start: h+1;
  function go(next,w,d){const r=newState();for(let a=0;a<3;a++)rules[next][a]=[r,w===null?a:w,d];return r}
  // Blank at the end: move from final input delimiter toward output home.
  const d=dest<h?-1:1;const first=newState();rules[q][2]=[first,2,d];q=first;h+=d;
  while(h!==dest){q=go(q,null,d);h+=d}
  for(const bit of S.word){q=go(q,bit,1);h++}
  q=go(q,2,-1);h--;
  while(h>dest){q=go(q,null,-1);h--}
  for(let a=0;a<3;a++)rules[q][a]=[accept,a,0]
 }
 return {rules,accept}
}
function execute(M,S,cap){
 let q=0,h=0,t=0,tape=new Map(S.bits.map((b,i)=>[i,b])),cross=new Map(S.cuts.map(c=>[c,[]]));
 const cell=()=>tape.get(h)??2;
 while(M.rules[q][cell()]&&t<cap){const [p,w,d]=M.rules[q][cell()];tape.set(h,w);const g=h+d,c=Math.min(h,g);if(d&&cross.has(c))cross.get(c).push(p);q=p;h=g;t++}
 let out=null;if(!M.rules[q][cell()]&&q===M.accept){out=[];for(let i=h;(tape.get(i)??2)!==2;i++)out.push(tape.get(i))}
 return {q,h,t,tape,cross,out}
}
// Reopen only one half from its original cells and the actual ordered
// entry-state word. No opposite cells, time stamps or host source access.
function half(M,S,c,right,word,cap){
 const inside=h=>right?h>c:h<=c,tape=new Map(S.bits.flatMap((b,i)=>inside(i)?[[i,b]]:[]));let q=0,h=0,i=0,t=0,local=0;
 if(right){if(!word.length)return {tape,halt:false};q=word[i++];h=c+1}
 while(t++<=cap){
  const a=tape.get(h)??2,r=M.rules[q][a];if(!r){ck(i===word.length,"unused entries");return {tape,halt:true,q,h,local}}
  const [p,w,d]=r;tape.set(h,w);const j=h+d;local++;
  if(!inside(j)){ck(word[i++]===p,"exit state");if(i===word.length)return {tape,halt:false,local};q=word[i++];h=right?c+1:c}
  else{q=p;h=j}
 }
 throw Error("half replay cap")
}
function campaign(){
 let cases=0,reopens=0,cutChecks=0,traceChecks=0,shortClockMisses=0,wordChecks=0,rows=[];
 for(let m=1;m<=3;m++){
  const pop=[];for(let x=0;x<1<<(2*m);x++){const bits=Array.from({length:2*m},(_,i)=>x>>i&1);pop.push(source(bits.slice(0,m),bits.slice(m)))}
  for(const S of pop)for(let x=0;x<1<<(2*m);x++){const w=Array.from({length:2*m},(_,i)=>x>>i&1).flatMap(b=>[b,b]);ck(valid(S.bits,w)===(w.join()===S.word.join()),"unique witness");wordChecks++}
  for(const place of ["left","middle","right"]){
   const M=fixture(pop,place),keys=new Map();let max=0,short=0,straddles=0;
   for(const S of pop){
    const z=execute(M,S,1000000);ck(valid(S.bits,z.out),"fixture output");max=Math.max(max,z.t);cases++;
    if(!valid(S.bits,execute(M,S,1+S.bits.length).out)){short++;shortClockMisses++}
    let crossing=0;for(const c of S.cuts){
     const w=z.cross.get(c);crossing+=w.length;cutChecks++;
     let straddle=z.h<=c&&c<z.h+S.word.length;
     if(straddle)straddles++;
     for(let right of [false,true]){
      const r=half(M,S,c,right,w,z.t+1);reopens++;
      const inside=i=>right?i>c:i<=c;
      for(const i of new Set([...z.tape.keys(),...r.tape.keys()]))if(inside(i))ck((z.tape.get(i)??2)===(r.tape.get(i)??2),"local tape");
      ck(r.halt===inside(z.h),"halt side");if(r.halt)ck(r.q===z.q&&r.h===z.h,"halt location");
      if(!straddle&&r.halt){const local=S.bits.filter((_,i)=>inside(i));const key=JSON.stringify([c,right,local,w]);
       if(keys.has(key))ck(keys.get(key)===z.out.join(),"same local source and entry states");else keys.set(key,z.out.join());traceChecks++;
      }
     }
    }ck(crossing<=z.t,"crossing cost");
   }
   rows.push({m,place,grade:pop[0].bits.length,cuts:pop[0].cuts.length,states:M.rules.length,inputs:pop.length,maxSteps:max,linearClockMisses:short,straddles})
  }
 }
 // Arithmetic chosen m makes all-success impossible for any fixed q,c.
 let bounds=0;for(let q of [1,2,3,8,64,1024])for(let c of [0,1,2,7,100]){
  const b=Math.ceil(Math.log2(q+2)),m=Math.max(8,4*b,60*b*c+1),K=6*m*m-1,r=Math.floor(m/(2*b));
  const lower=r*(7*K/8-4*m),N=18*m*m+60*m+9;
  ck(lower>c*(1+N),"explicit linear deadline");bounds++
 }
 return {cases,reopens,cutChecks,traceChecks,wordChecks,shortClockMisses,bounds,rows}
}
function occurrenceCampaign(){
 let cases=0,reopens=0,cutChecks=0,traceChecks=0,wordChecks=0,straddles=0,uniformCases=0,arith=0,rows=[];
 const U=occurrenceUniform();
 for(let m=1;m<=3;m++){
  const pop=[];for(let x=0;x<1<<(2*m);x++){const b=Array.from({length:2*m},(_,i)=>x>>i&1);pop.push(occurrenceSource(b.slice(0,m),b.slice(m)))}
  // Enumerate every possible Boolean output of the required length.
  for(const S of pop)for(let x=0;x<1<<S.word.length;x++){const w=Array.from({length:S.word.length},(_,i)=>x>>i&1);ck(valid(S.bits,w)===(w.join()===S.word.join()),"unique occurrence word");wordChecks++}
  for(const place of ["left","middle","right","uniform"]){
   const M=place==="uniform"?U:fixture(pop,place),keys=new Map();
   for(const S of pop){
    const z=execute(M,S,1000000);ck(valid(S.bits,z.out),"original output");cases++;
    for(const c of S.cuts){
     const w=z.cross.get(c);cutChecks++;const straddle=z.h<=c&&c<z.h+S.word.length;if(straddle)straddles++;
     for(let right of [false,true]){
      const r=half(M,S,c,right,w,z.t+1);reopens++;
      const inside=i=>right?i>c:i<=c;
      for(const i of new Set([...z.tape.keys(),...r.tape.keys()]))if(inside(i))ck((z.tape.get(i)??2)===(r.tape.get(i)??2),"local tape");
      ck(r.halt===inside(z.h),"halt side");if(r.halt)ck(r.q===z.q&&r.h===z.h,"halt location");
      if(!straddle&&r.halt){const local=S.bits.filter((_,i)=>inside(i)),key=JSON.stringify([c,right,local,w]);
       if(keys.has(key))ck(keys.get(key)===z.out.join(),"local receipt");else keys.set(key,z.out.join());traceChecks++;
      }
     }
    }
    ck(S.cuts.reduce((a,c)=>a+z.cross.get(c).length,0)<=z.t,"cost");
   }
  }
 }
 let seed=149;const rnd=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>16)&1};
 for(let m of [1,2,4,8,16,32,64,128]){
  let max=0,min=Infinity;
  for(let j=0;j<4;j++){
   const S=occurrenceSource(Array.from({length:m},rnd),Array.from({length:m},rnd)),n=S.bits.length,w=S.word.length;
   const bound=2*n+4+n+1+2*w*(n+w+2);
   const z=execute(U,S,bound);ck(valid(S.bits,z.out)&&z.t<=bound,"uniform quadratic upper");
   ck(z.h===n+1,"output home");max=Math.max(max,z.t);min=Math.min(min,z.t);uniformCases++;
  }
  rows.push({m,grade:42*m+81,states:U.rules.length,min,max})
 }
 for(let q of [1,2,3,8,64,1024])for(let c of [0,1,2,7,100]){
  const B=Math.ceil(Math.log2(q+2)),m=Math.max(8,4*B,108*B*c+1),K=6*m-1,r=Math.floor(m/(2*B)),n=42*m+81;
  ck(r*(7*K/8-2*m-4)>c*(1+n),"new linear deadline");arith++;
 }
 return {cases,reopens,cutChecks,traceChecks,wordChecks,straddles,uniformCases,arith,states:U.rules.length,rows}
}
module.exports={source,occurrenceSource,occurrenceUniform,valid,execute,half,campaign,occurrenceCampaign};
if(require.main===module)console.log(JSON.stringify({original:campaign(),occurrence:occurrenceCampaign()},null,2));
