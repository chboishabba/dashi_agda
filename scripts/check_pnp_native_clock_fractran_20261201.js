// Section84: signed-radix native clock and ordered FRACTRAN micro/macro transport.
// Independent executable mirror, not extracted Agda or physical bit-clock.
function kernel(){
 const ck=(x,m)=>{if(!x)throw Error(m||"check")};
 class Refusal extends Error{}
 class Meter{constructor(cap){ck(Number.isSafeInteger(cap)&&cap>=0);this.cap=cap;this.work=0;this.parts={}}
 pay(k,n=1){ck(Number.isSafeInteger(n)&&n>=0);if(n>this.cap-this.work)throw new Refusal(k);this.work+=n;this.parts[k]=(this.parts[k]??0)+n}}
 function encode(n){ck(typeof n==="bigint"&&n>=0n);let a=[];while(n){let r=n%3n;if(r===2n)r=-1n;a.push(Number(r));n=(n-r)/3n}return a}
 function value(a){let n=0n;for(let i=a.length-1;i>=0;i--)n=3n*n+BigInt(a[i]);return n}
 function digit(a,delta,B){
  ck(delta===1||delta===-1);ck(delta===1||a.length,"borrow zero");
  B.pay("digitCopy",a.length+1);let b=a.slice(),i=0,trace=[];
  while(delta){
   B.pay("digitLocal");let old=b[i]??0,z=old+delta,next=z>1?1:z< -1?-1:0,out=z-3*next;
   trace.push([i,old,delta,out,next]);b[i++]=out;delta=next;
  }
  while(b.length&&b.at(-1)===0){B.pay("digitTrim");b.pop()}
  return {word:b,trace};
 }
 const push=(x,tail)=>({x,tail}),sym=x=>x===2?0:x===0?-1:1,unsym=x=>x===0?2:x===-1?0:1;
 function compileTape(rows,B){
  ck(Array.isArray(rows));
  return rows.map(({read,table},i)=>{
   ck(typeof read==="boolean"&&table.length===3);
   return {read,table:table.map(R=>{ck(R.length===3);return R.map(([q,w,d])=>{
    ck(Number.isSafeInteger(q)&&q>=-2&&q<rows.length&&[0,1,2].includes(w)&&[-1,0,1].includes(d),"row");
    let a=q<0?null:encode(BigInt(q));B.pay("table",4+(a?.length??0));return {q:a,targetIndex:q,terminal:q<0?q:null,w:sym(w),d};
   })})};
  });
 }
 function fetch(rows,q,B){let a=q,walk=[];for(let i=0;i<rows.length;i++){
  B.pay("fetch");if(!a.length)return {row:rows[i],index:i,walk};
  let z=digit(a,-1,B);walk.push(z.trace);a=z.word;
 }throw Error("invalid address")}
 function tapeRun(rows,input,T,cap){
  let B=new Meter(cap),trace=[],P=null,s={q:[],l:null,a:0,r:null,p:0,h:0,terminal:null},time=0,reason=null;
  try{
   P=compileTape(rows,B);B.pay("input",input.length);ck(input.every(x=>x===0||x===1));
   for(;time<T&&s.terminal===null;time++){
    let F=fetch(P,s.q,B),x=F.row.read&&s.p<input.length?input[s.p]:2,R=F.row.table[unsym(s.a)][x];
    let p=s.p+Number(F.row.read&&s.p<input.length),h=s.h,l=s.l,a=R.w,r=s.r;
    B.pay("transition",1);B.pay("stalk",3);
    if(R.d===1){l=push(R.w,l);a=r?.x??0;r=r?.tail??null;h++}
    else if(R.d===-1&&l){r=push(R.w,r);a=l.x;l=l.tail;h--}
    // Left-boundary clamp is part of this source model, not the two-sided TM.
    let next={q:R.q,l,a,r,p,h,terminal:R.terminal};
    B.pay("trace",1+F.walk.reduce((u,v)=>u+v.length,0));
    trace.push({time,from:[time,s.h,s.p,F.index],to:[time+1,h,p,R.targetIndex],read:unsym(s.a),input:x,write:unsym(R.w),move:R.d,address:s.q,lookup:F.walk});
    s=next;
   }
  }catch(e){if(!(e instanceof Refusal))throw e;reason=e.message}
  return {status:reason?"UNKNOWN":s.terminal===null?"UNRESOLVED":"HALTED",reason,time,terminal:s.terminal,state:s,trace,work:B.work,parts:B.parts};
 }
 // CM2 finite program compilation. All control lanes distinct from counters.
 // Staged target avoids cancellation of a self-jump's control denominator.
 function compileFractions(program,B){
  let targets=[...new Set([0,...program.flatMap((a,i)=>{ck(a[0]==="i"||a[0]==="d");ck(a[1]===0||a[1]===1);if(a[0]==="d")ck(Number.isSafeInteger(a[2])&&a[2]>=0);return a[0]==="i"?[i,i+1]:[i,i+1,a[2]]})])].sort((a,b)=>a-b);
  let lane=new Map(targets.map((q,i)=>[q,2+i])),stage=new Map(targets.map((q,i)=>[q,2+targets.length+i])),rules=[];
  function emit(den,num,origin,phase,branch){B.pay("fractionCompile",1+den.length+num.length);ck(den.every(x=>!num.includes(x)));rules.push({den,num,origin,phase,branch})}
  for(let i=0;i<program.length;i++){
   let [op,c,j]=program[i],q=lane.get(i);
   if(op==="i")emit([q],[stage.get(i+1),c],i,"dispatch","inc");
   else{emit([q,c],[stage.get(j)],i,"dispatch","positive");emit([q],[stage.get(i+1)],i,"dispatch","zero")}
  }
  for(let q of targets)emit([stage.get(q)],[lane.get(q)],q,"commit","stage");
  return {program,targets,lane,stage,rules,size:2+2*targets.length};
 }
 function seed(P,q,a,b){ck(P.lane.has(q));let s=Array.from({length:P.size},()=>[]);s[0]=encode(a);s[1]=encode(b);s[P.lane.get(q)]=[1];return s}
 function micro(P,s,B){
  let blocked=[];
  for(let i=0;i<P.rules.length;i++){
   let R=P.rules[i],missing=[];B.pay("guardScan");
   for(let j of R.den){B.pay("zeroGuard");if(!s[j].length)missing.push(j)}
   if(missing.length){B.pay("trace",1+missing.length);blocked.push([i,missing]);continue}
   B.pay("laneCopy",s.length);let z=s.slice(),changes=[];
   for(let [lanes,d] of [[R.den,-1],[R.num,1]])for(let j of lanes){
    let t=digit(z[j],d,B);changes.push({lane:j,delta:d,before:z[j],after:t.word,digits:t.trace});z[j]=t.word;
   }
   B.pay("trace",1+changes.length);return {state:z,rule:i,blocked,changes};
  }
  return {state:null,blocked};
 }
 function fracRun(P,s,T,B){
  let trace=[],time=0,reason=null,halted=false,pending=null;
  try{for(;time<T;time++){
   let a=micro(P,s,B);if(!a.state){B.pay("trace",1);trace.push({time,phase:"halt",blocked:a.blocked});halted=true;break}
   pending={time,first:a};let b=micro(P,a.state,B);pending.second=b;ck(b.state&&P.rules[a.rule].phase==="dispatch"&&P.rules[b.rule].phase==="commit","macro phase");
   B.pay("trace",1);trace.push({time,phase:"macro",micro:[a,b]});s=b.state;pending=null;
  }}catch(e){if(!(e instanceof Refusal))throw e;reason=e.message}
  return {status:reason?"UNKNOWN":halted?"HALTED":"UNRESOLVED",reason,time,state:s,trace,pending,work:B.work,parts:B.parts};
 }
 function reopen(P,s){let q=P.targets.filter(q=>s[P.lane.get(q)].length);ck(q.length===1&&value(s[P.lane.get(q[0])])===1n&&P.targets.every(q=>!s[P.stage.get(q)].length),"boundary");return [q[0],value(s[0]),value(s[1])]}
 return {Meter,Refusal,encode,value,digit,compileTape,tapeRun,compileFractions,seed,micro,fracRun,reopen};
}
module.exports=kernel;
