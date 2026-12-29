// Fair whole-failure scheduling and portable receipt replay.
const Mix=require('./check_pnp_mixed_source_certificate_20261129.js');
const K=require('./check_pnp_section103_full_circuit_hit_20261202.js')(Mix);
const ck=(x,m)=>{if(!x)throw Error(m||'terminal fair control')};
const cap=2000000, clone=z=>JSON.parse(JSON.stringify(z)), rows=[];
const good={step:(q,w,a)=>q===0?[a===0?1:-2,w,0,true]:[a===1?-1:-2,w,0,false]};
const accept={step:(q,w,a)=>[-1,w,0,false]},reject={step:(q,w,a)=>[-2,w,0,false]};
const timeout={step:(q,w,a)=>[0,w,-1,false]};
for(let [name,M,q,n,s,T] of [['correct',good,2,1,0,3],['high',accept,1,2,1,6],['low',reject,1,2,1,6],['timeout',timeout,1,2,1,6]]){
 const z=K.recoverFailure(M,q,n,s,T,cap);
 ck(z.status===(name==='correct'?'NO_FAILURE':'WITNESS'),name);
 const v=K.verifyFailure(M,q,n,s,T,clone(z),cap);ck(v.status==='VERIFIED',name+' replay');
 ck(K.verifyFailure(M,q,n,s,T,z,0).status==='UNKNOWN');
 rows.push({name,outcome:z.failure??z.status,work:z.work,replay:v.work});
}
const z=K.recoverFailure(good,2,1,0,3,cap);ck(z.receipt.lowWords.length===1);
let bad=clone(z);bad.receipt.lowWords=[];ck(K.verifyFailure(good,2,1,0,3,bad,cap).status==='REJECTED');
bad=clone(z);bad.receipt.lowWords.push(bad.receipt.lowWords[0]);ck(K.verifyFailure(good,2,1,0,3,bad,cap).status==='REJECTED');
bad=clone(z);bad.receipt.lowWords[0].out=0.5;ck(K.verifyFailure(good,2,1,0,3,bad,cap).status==='REJECTED');
bad=clone(z);bad.receipt.lowWords[0].word='0';ck(K.verifyFailure(good,2,1,0,3,bad,cap).status==='REJECTED');
const high=K.recoverFailure(accept,1,2,1,6,cap);
bad=clone(high);bad.word='10';ck(K.verifyFailure(accept,1,2,1,6,bad,cap).status==='REJECTED');
ck(K.verifyFailure(reject,1,2,1,6,high,cap).status==='REJECTED');
const low=K.recoverFailure(reject,1,2,1,6,cap);bad=clone(low);bad.gates[0][1]=0.5;ck(K.verifyFailure(reject,1,2,1,6,bad,cap).status==='REJECTED');
const M={step:(q,w,a)=>a===1?[-1,w,0,false]:[0,w,0,a!==2]};
const partial=K.recoverFailure(M,1,3,1,10,30000);ck(partial.status==='WITNESS'&&partial.failure==='timeout'&&partial.arms.low==='UNKNOWN');
ck(K.verifyFailure(M,1,3,1,10,partial,cap).status==='VERIFIED');
let rescue=null;
// This accepts all size<=1 circuits at n=2 and times out otherwise.
// The low-coverage proof is difficult; free-table timeout is a separate arm.
const L=new Set(['10','12','5','3','8','14']);
const M2={step:(q,w,a)=>{let p=q+1;if(a===2){let x=parseInt(p.toString(2).slice(1).split('').reverse().join('')||'0',2);return [L.has(String(x))?-1:q,w,0,false]}return p<16?[2*p+a-1,w,0,true]:[-2,w,0,false]}};
for(let c of [100000,300000,1000000,2000000,5000000]){
 const a=K.recoverFailure(M2,31,2,1,6,c,3,false),b=K.recoverFailure(M2,31,2,1,6,c);
 if(a.status==='UNKNOWN'&&b.status==='WITNESS'){ck(K.verifyFailure(M2,31,2,1,6,b,cap).status==='VERIFIED');rescue={cap:c,old:a,new:b};break}
}
console.log(JSON.stringify({rows,mutants:7,partial:{word:partial.word,arms:partial.arms,work:partial.work},rescue:rescue?{cap:rescue.cap,old:rescue.old.status,new:rescue.new.failure,arms:rescue.new.arms,work:rescue.new.work}:null}));
