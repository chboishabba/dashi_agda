// Johl Brown / DASHI, ChatGPT-assisted. Classical lexicographic perturbation and Elser–Sloane geometry retain credit.
function lexReceiver(data,receiver){
 const a=receiver(data),{q,sign,eq,dot,mv,M,roots,basis,rows,solve,plus,sub,mul,div,neg,scalarValid,vectorValid}=a;
 const ok=(b,s)=>{if(!b)throw Error(s)},I=Array.from({length:8},(_,i)=>i),J=Array.from({length:6},(_,i)=>i),z=q(0),one=q(1),four=q(4),zeros=()=>J.map(()=>z),constant=x=>J.map(j=>j===0?x:z),pa=(x,y)=>x.map((t,j)=>plus(t,y[j])),ps=(x,y)=>x.map((t,j)=>sub(t,y[j])),sc=(x,c)=>x.map(t=>mul(t,c)),sg=x=>x.map(sign).find(t=>t!==0)||0,abs=x=>sign(x)<0?neg(x):x;
 const rhs={zero:zeros(),add:pa,sub:ps,scale:sc,sign:sg},pd=(r,u)=>r.reduce((s,t,i)=>pa(s,sc(u[i],t)),zeros()),pm=(r,u)=>r.map(t=>pd(t,u)),peq=(a,b)=>a.every((t,j)=>eq(t,b[j])),vpeq=(a,b)=>a.every((t,i)=>peq(t,b[i]));
 const starBasis=I.slice(0,4).map(j=>M.map(r=>r[j]));
 ok(I.slice(0,4).every(i=>I.slice(0,4).every(j=>eq(M[i][j],i===j?q(5,-1,10):z))),"independent internal basis");
 const shifted=y=>y.map((t,i)=>[t,...starBasis.map(b=>b[i]),z]),slacks=u=>roots.map(r=>ps(constant(four),pd(r,u))),lift=(y,x)=>y.map((p,i)=>basis.reduce((s,b,j)=>pa(s,sc(x[j],b[i])),p));
 const normal=w=>I.map(i=>[...w].reduce((s,[j,c])=>plus(s,mul(c,roots[j][i])),z)),total=w=>[...w].reduce((s,[j,c])=>plus(s,c),z),gap=(y,w)=>ps(pd(normal(w),y),constant(mul(four,total(w))));
 function bound(p){const k=p.findIndex(t=>sign(t)!==0);ok(k>=0&&sign(p[k])>0,"positive polynomial required");const tail=p.slice(k+1).reduce((s,t)=>plus(s,abs(t)),z),half=q(1,0,2);if(!sign(tail))return half;const b=div(p[k],mul(q(2),tail));return sign(sub(b,half))<0?b:half}
 const min=(a,b)=>sign(sub(a,b))<=0?a:b,polyValid=p=>Array.isArray(p)&&p.length===6&&p.every(scalarValid);
 function verify(y,c){
  ok(vectorValid(y)&&c&&scalarValid(c.epsilon),"canonical input");const Y=shifted(y);ok(vpeq(pm(M,Y),Y),"internal input");let obligations;
  if(c.kind==="inside"){ok(Array.isArray(c.lift)&&c.lift.length===8&&c.lift.every(polyValid),"canonical lift");ok(vpeq(pm(M,c.lift),Y),"shifted lift");obligations=slacks(c.lift)}
  else{ok(c.kind==="outside"&&c.weights instanceof Map&&c.weights.size<=5&&[...c.weights].every(([i,t])=>Number.isInteger(i)&&i>=0&&i<240&&scalarValid(t)&&sign(t)>=0),"dual weights");const n=normal(c.weights);ok(sign(total(c.weights))>0&&mv(M,n).every((t,i)=>eq(t,n[i])),"dual normal");obligations=[gap(Y,c.weights)]}
  ok(obligations.every(t=>sg(t)>0),"strict lex certificate");const limit=obligations.reduce((b,p)=>min(b,bound(p)),q(1,0,2));ok(sign(c.epsilon)>0&&sign(sub(c.epsilon,limit))<=0,"safe epsilon");return true;
 }
 function classify(y){
  ok(vectorValid(y),"canonical input");const Y=shifted(y);ok(vpeq(pm(M,Y),Y),"internal input");const s=solve(rows.map((a,i)=>({a,b:ps(constant(four),pd(roots[i],Y))})),4,rhs);let c,obligations;
  if(s.bad){c={kind:"outside",weights:s.bad};obligations=[gap(Y,s.bad)]}
  else{let u=lift(Y,s.x),sl=slacks(u),active=[];sl.forEach((p,i)=>{ok(sg(p)>=0,"primal feasibility");if(!sg(p))active.push(i)});
   if(active.length){const d=solve(active.map(i=>({a:rows[i],b:q(-1)})),4);ok(!d.bad,"generic shift must have inward direction");const delta=basis.reduce((v,b,j)=>a.vadd(v,a.vs(b,d.x[j])),I.map(()=>z));u=u.map((p,i)=>p.map((t,j)=>j===5?plus(t,delta[i]):t))}
   c={kind:"inside",lift:u};obligations=slacks(u);
  }c.epsilon=obligations.reduce((b,p)=>min(b,bound(p)),q(1,0,2));verify(y,c);return c;
 }
 const evaluate=(p,t)=>p.reduceRight((s,c)=>plus(c,mul(t,s)),z),point=(y,t)=>shifted(y).map(p=>evaluate(p,t));
 function realize(y,c,t){verify(y,c);ok(scalarValid(t)&&sign(t)>0&&sign(sub(t,c.epsilon))<=0,"outside certified scale");const Y=point(y,t);if(c.kind==="inside"){const u=c.lift.map(p=>evaluate(p,t));ok(mv(M,u).every((x,i)=>eq(x,Y[i]))&&roots.every(r=>sign(sub(four,dot(r,u)))>0),"strict primal replay")}else ok(sign(evaluate(gap(shifted(y),c.weights),t))>0,"strict dual replay");return Y}
 const serialize=c=>({kind:c.kind,epsilon:c.epsilon.map(String),...(c.lift?{lift:c.lift.map(p=>p.map(t=>t.map(String)))}:{weights:[...c.weights].map(([i,t])=>[i,t.map(String)])})});
 return {classify,verify,realize,point,serialize,a,min};
}
function audit(data,old,receiver){
 const l=lexReceiver(data,receiver),{a,min}=l,{q}=a,ok=(b,s)=>{if(!b)throw Error(s)};let eps=q(1,0,2),cases=[];
 for(const t of old.receipts){const y=t.y.map(v=>q(...v)),c=l.classify(y);if(t.kind!=="boundary")ok(c.kind===(t.kind==="interior"?"inside":"outside"),"stable nonboundary");eps=min(eps,c.epsilon);cases.push({label:t.label,old:t.kind,y,c})}
 let counts={inside:0,outside:0},boundary={inside:0,outside:0},checks=0;
 for(const t of cases){counts[t.c.kind]++;if(t.old==="boundary")boundary[t.c.kind]++;for(const scale of [eps,a.div(eps,q(2))]){const Y=l.realize(t.y,t.c,scale),actual=a.classify(Y);ok(actual.kind===(t.c.kind==="inside"?"interior":"outside"),"independent scalar replay");checks++}}
 let corrupt=false;try{let t=cases.find(t=>t.c.kind==="inside");l.verify(t.y,{...t.c,epsilon:q(1)})}catch(e){corrupt=true}ok(corrupt,"unsafe scale refused");
 return {counts,boundary,commonEpsilon:eps.map(String),independentScalarChecks:checks,unsafeScaleRefused:corrupt,certificates:cases.map(t=>({label:t.label,old:t.old,...l.serialize(t.c)}))};
}
module.exports={lexReceiver,audit};
if(require.main===module){const fs=require('node:fs'),path=require('node:path'),read=p=>JSON.parse(fs.readFileSync(path.join(__dirname,'..',p),'utf8'));console.log(JSON.stringify(audit(read('outputs/e8_elser_sloane_window_exact_receipt.json'),read('Docs/receipts/E8LiteralWindowThreeWay20261207.json'),require('./e8_literal_window_receiver.cjs').receiver),null,2));}
