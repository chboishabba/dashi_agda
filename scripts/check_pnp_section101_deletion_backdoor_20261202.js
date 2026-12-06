// Section101: matched deletion-backdoor preflight.
function compare(K,M){
 const ck=(x,m)=>{if(!x)throw Error(m||"deletion")},seq=n=>Array.from({length:n},(_,i)=>i);let seed=101370,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)},checks=0,rows=[];
 for(let n=1;n<=7;n++)for(let t=0;t<25;t++){let F=seq(rnd(2*n+1)).map(()=>{let I=new Set(),d=1+rnd(Math.min(3,n));while(I.size<d)I.add(1+rnd(n));return [...I].map(i=>rnd(2)?i:-i)});for(let r=0;r<=Math.min(n,3);r++){let a=K.solve(n,F,r,new M.Work(20000000)),b=K.solve(n,F,r,new M.Work(20000000),true);ck(a.status===b.status);if(b.status==="WITNESS")ck(M.valid(F,BigInt(b.witness)));checks++}}
 for(let n of [32,64,128,256]){let k=Math.floor(Math.log2(n))-2,F=[],x=seq(n).map(()=>rnd(2));for(let j=0;j<4*n;j++){let h=rnd(k),u=k+rnd(n-k),v=k+rnd(n-k);if(v===u)v=k+(v-k+1)%(n-k);let I=[h,u,v],c=I.map(i=>(rnd(2)?1:-1)*(i+1));if(c.every(l=>Number(l>0)!==x[Math.abs(l)-1]))c[1]=-c[1];F.push(c)}
 let a=K.solve(n,F,k,new M.Work(50000000)),b=K.solve(n,F,k,new M.Work(50000000),true);ck(b.status==="WITNESS"&&M.valid(F,BigInt(b.witness)),JSON.stringify({n,b}));rows.push({n,k,old:a.status,oldWork:a.work,new:b.status,newWork:b.work,deletion:b.stats.deletion})}
 return {checks,rows}
}
module.exports=compare;
if(require.main===module){let M=require('./check_pnp_mixed_source_certificate_20261129.js');console.log(JSON.stringify(compare(require('./check_pnp_section101_weak_backdoor_20261202.js')(M),M),null,2))}
