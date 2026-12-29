'use strict';
// Johl Brown / DASHI; ChatGPT-assisted. Partial positive discharge preserves
// every unresolved payment and consumes every independently completed child.
// Classical propositional resolution with original conflict clauses.
const W=require("./check_pnp_bidi_watched_requirements_20261214.js"),F=require("./check_pnp_bidi_boundary_fan_20261214.js");
const ck=(v,s)=>{if(!v)throw Error(s)},bit=j=>1n<<BigInt(j),ids=x=>{let a=[];for(;x;x&=x-1n)a.push((x&-x).toString(2).length-1);return a};
function partial(G,P,st,z,ref){
 let E=P.D.get(z.base),{X,A,V}=G.carrier(st);ck(typeof E==="bigint"&&!(E&X),"unpaid base");
 let original=ids(E&A);ck(JSON.stringify(original)===JSON.stringify(z.domain),"domain");
 let used=new Set,branches=[],independent=new Set(ids(E)),T={children:0,proofNodes:0,incidenceChecks:0};
 for(let c of z.children){if(c.status!=="CORE")continue;ck(original.includes(c.j)&&!used.has(c.j),"child identity");used.add(c.j);
  let child={index:st.index,pins:st.pins.concat(c.j),bank:st.bank},proof=F.unpack(c.compact),a={status:"CORE",ref:c.root,exterior:c.exterior,proof};
  let v=W.verify(G,P,child,a);ck(v,"independent child");T.incidenceChecks+=v.incidenceChecks??0;T.proofNodes+=proof.length;T.children++;
  let childRef=F.retain(G,P,child,a,c.prefix);ck(childRef===c.ref,"ref identity");
  let H=P.D.get(c.ref);ck(!(H&bit(c.j))&&independent.has(c.j),"pivot");independent.delete(c.j);
  for(let h of ids(H)){T.incidenceChecks++;if(!G.C[h].some(r=>G.C[c.j].includes(r)))independent.add(h)}
  branches.push({j:c.j,ref:c.ref});
 }
 let e=W.add(G,P,ref,z.base,branches);ck(e===G.cols([...independent]),"independent partial discharge");
 let remaining=original.filter(j=>!used.has(j));ck(!(e&X),"pins");
 ck((e&V)===G.cols(remaining),"exact remaining projected demand");
 W.dedup(P);return {index:st.index,ref,base:z.base,branches,remaining,exterior:ids(e),T};
}
function controls(){let seed=17319,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,queries:0,subsets:0,partial:0,completed:0,retained:0};
 for(let t=0;t<180;t++){let n=3*(2+rnd(2)),C=[];for(let j=0;j<6+rnd(7);j++){let a=new Set;while(a.size<3)a.add(rnd(n));C.push([...a])}if(t%2===0)for(let r=0;r<n;r+=3)C.push([r,r+1,r+2]);let G=W.geometry(n,C),P=W.base(G),Y=[];for(let x=0;x<2**C.length;x++){T.subsets++;let rows=Array(n).fill(0);for(let j=0;j<C.length;j++)if(x>>j&1)for(let r of C[j])rows[r]++;if(rows.every(v=>v===1))Y.push(x)}
 for(let k=0;k<4;k++){let bank=C.map((_,j)=>j).filter(()=>rnd(4)!==0),st={index:k,pins:[],bank},base="row:"+rnd(n),scratch={D:new Map(P.D),unique:P.unique.slice()},z=F.fan(G,scratch,st,base,50,{childCap:25,prefix:"c:"+t+":"+k+":"});if(z.status==="WITNESS")continue;
 let a=partial(G,P,st,z,"partial:"+k);ck(Y.every(x=>a.exterior.some(j=>x>>j&1)),"global requirement");T.queries++;T.retained+=a.T.children;if(a.remaining.length)T.partial++;else T.completed++
 }T.sources++}return T}
module.exports={partial,controls};if(require.main===module)console.log(JSON.stringify(controls()));
