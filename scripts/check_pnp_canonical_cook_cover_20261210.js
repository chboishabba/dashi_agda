"use strict";
// §158 strict canonical Cook triples -> source-owned exact cover -> fixed
// literal acquisition/publication. Standard local truth-table CSP encoding.
// Reuse actual Cook prefix grammar, §151 complementary edge rows and §158 tape.
// Preparation remains HOST work; no terminal SearchCode claim.
const C=require("./check_pnp_component_retirement_tape_20261210.js"),B=require("./check_pnp_binary_occurrence_tape_20261210.js");
const ck=(x,m)=>{if(!x)throw Error(m)},bit=i=>1n<<BigInt(i);
function parse(w){
 if(typeof w!=="string"||!/^[01]+$/.test(w)||w.length%3)return null;
 let at=0,nodes=[],occ=[];
 function token(){if(at>=w.length)throw "syntax";let t=parseInt(w.slice(at,at+3),2);at+=3;return t}
 function tree(){let t=token(),id=nodes.length,n={id,t,kids:[]};nodes.push(n);
  if(t===2){let j=0,u;while((u=token())===1)j++;if(u!==0)throw "syntax";n.label=j;occ.push(j)}
  else if(t===5)n.kids=[tree()];
  else if(t===6||t===7)n.kids=[tree(),tree()];
  else if(t!==3&&t!==4)throw "syntax";return id;
 }
 try{let root=tree();return at===w.length?{nodes,root,occ}:null}catch(e){if(e==="syntax")return null;throw e}
}
function encode(f){let t=f[0],s=t.toString(2).padStart(3,"0");if(t===2)return s+"001".repeat(f[1])+"000";return s+f.slice(1).map(encode).join("")}
function value(t,a,b){return t===3?0:t===4?1:t===5?1-a:t===6?a&b:t===7?a|b:a}
function evaluate(p,x){const go=i=>{let n=p.nodes[i];return n.t===2?Number(x.get(n.label)):value(n.t,...n.kids.map(go))};return go(p.root)}
function lower(w){
 const p=parse(w);if(!p)return {status:"MALFORMED"};
 const N=p.nodes.map(n=>({...n,ports:[]})),vars=new Map();
 for(const label of p.occ)if(!vars.has(label)){vars.set(label,N.length);N.push({id:N.length,t:8,label,kids:[],ports:[]})}
 const pin=N.length;N.push({id:pin,t:9,kids:[],ports:[]});
 let rows=N.length,edges=[];
 function edge(a,b,port){let r=rows;rows+=2;edges.push({a,b,port,r});N[a].ports.push({r,side:0,port});N[b].ports.push({r,side:1,port:-1})}
 for(const n of p.nodes){if(n.t===2)edge(n.id,vars.get(n.label),0);else n.kids.forEach((j,i)=>edge(n.id,j,i))}
 edge(pin,p.root,0);
 const cols=[],meta=[],trueCol=new Map();
 for(const n of N){let table=[];
  if(n.t===8)table=[[0,[]],[1,[]]];
  else if(n.t===9)table=[[1,[1]]];
  else if(n.t===2||n.t===5)for(let a=0;a<2;a++)table.push([value(n.t,a),[a]]);
  else if(n.t===3||n.t===4)table=[[value(n.t),[]]];
  else for(let a=0;a<2;a++)for(let b=0;b<2;b++)table.push([value(n.t,a,b),[a,b]]);
  for(const [out,args] of table){let mask=bit(n.id);for(const q of n.ports){const v=q.side?out:args[q.port];mask|=bit(q.r+(q.side?v:1-v))}
   if(n.t===8&&out===1)trueCol.set(n.label,cols.length);
   meta.push({node:n.id,out,args});cols.push(mask)
  }
 }
 const occurrenceColumns=p.occ.map(x=>trueCol.get(x)),ids=cols.map((_,i)=>i);
 let union=cols.reduce((a,b)=>a|b,0n),all=(1n<<BigInt(rows))-1n;
 return {status:union===all?"ADMITTED":"UNCOVERED",p,N,rows,cols,meta,edges,ids,occurrenceColumns};
}
function originalVerify(p,out){
 if(out.length!==p.occ.length||!/^[01]*$/.test(out))return false;const x=new Map();
 for(let i=0;i<p.occ.length;i++){let l=p.occ[i],v=Number(out[i]);if(x.has(l)&&x.get(l)!==v)return false;x.set(l,v)}
 return evaluate(p,x)===1
}
// Independent original assignment -> unique gate selection; verifies every
// edge and original owner, including unsatisfying assignments.
function lift(Q,x){
 const vals=new Map();function go(i){const n=Q.p.nodes[i],a=n.t===2?[Number(x.get(n.label))]:n.kids.map(go),v=value(n.t,...a);vals.set(i,[v,a]);return v}
 const root=go(Q.p.root);for(const n of Q.N)if(n.t===8)vals.set(n.id,[Number(x.get(n.label)),[]]);else if(n.t===9)vals.set(n.id,[1,[1]]);
 let mask=0n,overlap=false,selected=0n;
 for(let v=0;v<Q.meta.length;v++){let m=Q.meta[v],a=vals.get(m.node);if(a[0]===m.out&&a[1].join()===m.args.join()){if(mask&Q.cols[v])overlap=true;mask|=Q.cols[v];selected|=bit(v)}}
 ck((!overlap&&mask===(1n<<BigInt(Q.rows))-1n)===(root===1),"lift exact");return root?selected:null
}
function campaign(){
 const P=B.compile();let seed=1583,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 function gen(d){let t=d?2+rnd(6):2+rnd(3);return t===2?[2,rnd(4)]:t<=4?[t]:t===5?[5,gen(d-1)]:[t,gen(d-1),gen(d-1)]}
 let o={cases:0,positive:0,empty:0,uncovered:0,unknown:0,assignments:0,malformed:0,steps:0,acquisition:0,publication:0,exactCaps:0,coverBranches:0,coverBijections:0,controls:[]};
 const fixtures=[[3],[4],[2,0],[5,[2,0]],[6,[2,1],[5,[2,1]]],[7,[2,2],[5,[2,2]]],[6,[7,[2,1],[2,2]],[5,[2,1]]]];
 for(let i=0;i<120;i++)fixtures.push(gen(3));
 for(let i=0;i<24;i++){let a=[2,i%4],b=[2,(i+1)%4],c=[2,(i+2)%4];fixtures.push([i%2?6:7,[7,a,[5,b]],[6,c,[7,b,[5,a]]]])}
 for(let i=0;i<fixtures.length;i++){
  const w=encode(fixtures[i]),Q=lower(w);ck(Q.status!=="MALFORMED","roundtrip");const labels=[...new Set(Q.p.occ)];let sat=false,expected=new Set();
  for(let a=0;a<2**labels.length;a++){let x=new Map(labels.map((l,j)=>[l,(a>>j)&1]));let l=lift(Q,x);if(l!==null){sat=true;expected.add(String(l))}o.assignments++}
  // Independent complete owner enumeration on small instances:
  // branch on exactly one local table row, reject overlap immediately.
  if(Q.N.length<=13){
   let owner=Q.N.map(n=>Q.meta.map((m,v)=>m.node===n.id?v:-1).filter(v=>v>=0)),actual=new Set(),all=(1n<<BigInt(Q.rows))-1n;
   function go(i,seen,chosen){o.coverBranches++;if(i===owner.length){if(seen===all)actual.add(String(chosen));return}for(const v of owner[i])if(!(seen&Q.cols[v]))go(i+1,seen|Q.cols[v],chosen|bit(v))}
   go(0,0n,0n);ck(actual.size===expected.size&&[...actual].every(v=>expected.has(v)),"cover bijection");o.coverBijections++;
  }
  if(Q.status==="UNCOVERED"){ck(!sat,"uncovered source");o.uncovered++;continue}
  const R=C.prepare(Q.rows,Q.cols);C.audit(Q.rows,Q.cols,R);const T=B.prepare(R,Q.ids,Q.occurrenceColumns);B.audit(R,T,Q.ids,Q.occurrenceColumns);
  const n=Q.p.nodes.length;
  ck(Q.rows<=7*n&&Q.cols.length<=7*n&&T.A<=10*n&&T.tape.length<=128*n*n,"source size envelope");
  const z=B.run(P,T,2000000);if(z.status==="UNKNOWN"){o.unknown++;continue}
  ck((z.status==="WITNESS")===sat,"original formula decision");
  if(sat){ck(z.publication<=7680*n*n*n,"source publication envelope");ck(originalVerify(Q.p,z.out),"original occurrence verifier");o.positive++;o.acquisition+=z.acquisition;o.publication+=z.publication}else o.empty++;
  ck(B.run(P,T,z.steps-1).status==="UNKNOWN"&&B.run(P,T,z.steps).status===z.status,"exact cap");o.exactCaps++;o.cases++;o.steps+=z.steps;
  if(i<7)o.controls.push({w,rows:Q.rows,cols:Q.cols.length,...z});
  for(const bad of [w+"0",w+"01",w+"011"]){ck(parse(bad)===null,"strict tail");o.malformed++}
 }return o
}
module.exports={parse,encode,lower,originalVerify,lift,campaign};
if(require.main===module)console.log(JSON.stringify(campaign(),null,2));
