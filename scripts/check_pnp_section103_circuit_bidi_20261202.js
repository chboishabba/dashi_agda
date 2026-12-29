// Complete bounded-family representative ingress and original replay.
function campaign(K,M,tape,E){
 const seq=n=>Array.from({length:n},(_,i)=>i),ck=(x,m)=>{if(!x)throw Error(m||"BIDI")};let codes=0,mutants=0,rows=[];
 for(let n of [1,2,3])for(let s of [0,1,2]){
  let N=2**n,T=N+1,q=2,P={read:()=>true,step:(s,v,x)=>x===2?[s?-2:-1,v,0]:[s^x,x,0]},C=K.compile(P,q,n,s,T,new M.Work(100000000)),D=E.tables(n,s).D,hits=0;
  for(let [word,p] of D){let z=C.extend(C.encode(p)),d=C.decode(z.x);ck(String(word)===d.word&&E.replay(n,d)===word,"BIDI");ck(z.reject===(tape.run(P,word,N,T).rows.at(-1)[3]===-2));ck(M.valid(C.F,z.x)===z.reject);codes++;
   if(z.reject){hits++;let j=seq(C.nv).find(i=>i>0&&!C.inputs.includes(i+1));if(j!==undefined){ck(!M.valid(C.F,z.x^(1n<<BigInt(j))));mutants++}}
  }rows.push({n,s,functions:D.size,hits,variables:C.nv,clauses:C.F.length})
 }
 return {codes,mutants,rows}
}
module.exports=campaign;
if(require.main===module){let M=require('./check_pnp_mixed_source_certificate_20261129.js');console.log(JSON.stringify(campaign(require('./check_pnp_section103_full_circuit_hit_20261202.js')(M),M,require('./check_pnp_actual_tape_hyperfabric_20261130.js')(true),require('./check_pnp_mcsp_antichecker_reference_20261129.js')),null,2))}
