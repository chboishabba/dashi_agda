'use strict';
// Johl Brown / DASHI; ChatGPT-assisted. Exact boundary fan over a retained
// positive requirement. Branch refusal is reusable even when its parent is
// UNKNOWN. Classical positive resolution; source-global original IDs only.
const W=require("./check_pnp_bidi_watched_requirements_20261214.js");
const ck=(v,s)=>{if(!v)throw Error(s)},bit=j=>1n<<BigInt(j),ids=x=>{let a=[];for(;x;x&=x-1n)a.push((x&-x).toString(2).length-1);return a};
function compact(proof){
 const alphabet="0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz-_",external=[],ext=new Map(),local=new Map(proof.map((a,i)=>[a.ref,i])),buf=[];
 function varint(x){ck(Number.isSafeInteger(x)&&x>=0,"varint");while(x>=32){buf.push(alphabet[32+x%32]);x=Math.floor(x/32)}buf.push(alphabet[x])}
 function enc(r,i){if(local.has(r)){let j=local.get(r);ck(j<i,"topological");return 2*(i-j)}if(!ext.has(r)){ext.set(r,external.length);external.push(r)}return 2*ext.get(r)+1}
 let prev=-1;for(let i=0;i<proof.length;i++){let a=proof[i],id=Number(a.ref.slice(2));varint(id-prev);prev=id;varint(enc(a.base,i));varint(a.branches.length);for(let b of a.branches){varint(b.j);varint(enc(b.ref,i))}}
 return {format:"positive-watch-delta-v1",alphabet,external,count:proof.length,data:buf.join("")}
}
function unpack(c){
 ck(c.format==="positive-watch-delta-v1","format");let rows=[],cursor=0,last=-1;
 function read(){let x=0,f=1;while(cursor<c.data.length){let d=c.alphabet.indexOf(c.data[cursor++]);ck(d>=0,"alphabet");x+=(d%32)*f;ck(Number.isSafeInteger(x),"varint");if(d<32)return x;f*=32;ck(Number.isSafeInteger(f),"varint")}throw Error("truncated")}
 function dec(r,i){if(r%2){let x=c.external[(r-1)/2];ck(typeof x==="string","external");return x}let j=i-r/2;ck(j>=0&&j<i,"local");return rows[j].ref}
 for(let i=0;i<c.count;i++){last+=read();let ref="w:"+last,base=dec(read(),i),n=read(),branches=[];for(let k=0;k<n;k++)branches.push({j:read(),ref:dec(read(),i)});rows.push({ref,base,branches})}ck(cursor===c.data.length,"trailing");return rows
}
function retain(G,P,st,z,prefix){
 ck(W.verify(G,P,st,z),"child proof");let rn=r=>r.startsWith("w:")?prefix+r:r;
 for(let a of z.proof??[])W.add(G,P,rn(a.ref),rn(a.base),a.branches.map(b=>({j:b.j,ref:rn(b.ref)})));
 let ref=rn(z.ref);ck(P.D.get(ref)===G.cols(z.exterior),"retained ref");return ref
}
function fan(G,P,st,base,cap=10000000,opt={}){
 const {X,A,V}=G.carrier(st),E=P.D.get(base);ck(typeof E==="bigint"&&!(E&X),"unpaid global demand");
 const domain=ids(E&A),children=[],branches=[],T={searchWork:0,setupChecks:0,setupSortComparisons:0,setupWidthChecks:0,generatedProofBytes:0,generatedNodes:0,verifiedIncidences:0,proofNodes:0,compactBytes:0,attempts:0,cores:0,unknown:0,inventoryChecks:0};
 let order=domain.slice().sort((a,b)=>ids(G.conf[b]&A).length-ids(G.conf[a]&A).length||a-b);if(opt.reverse)order.reverse();
 function output(status,ref=null,extra={}){return {index:st.index,status,base,domain,children,branches,ref,...extra,T}}
 if(!domain.length)return output("CORE",base,{exterior:ids(E)});
 for(let j of order){
  let child={index:st.index,pins:st.pins.concat(j),bank:st.bank},v=G.carrier(child).V,z=null;
  // Exact existing proof can discharge a whole child without a search.
  for(let a of P.unique){T.inventoryChecks++;if(!(a.e&v)){z={status:"CORE",ref:a.ref,exterior:ids(a.e),proof:[],T:{work:0}};break}}
  if(!z){let left=cap-T.searchWork;if(left<=0){children.push({j,status:"UNKNOWN",reason:"parent-cap"});T.unknown++;continue}
   z=W.run(G,P,child,Math.min(left,opt.childCap??Math.ceil(cap/domain.length)),{watchLimit:0,learnLimit:0,extraLimit:96,width:6,reverse:!!opt.reverse})}
  T.attempts++;T.searchWork+=z.T.work;for(let k of ["setupChecks","setupSortComparisons","setupWidthChecks","generatedProofBytes"])T[k]+=z.T[k]??0;T.generatedNodes+=z.T.proofNodes??0;
  if(z.status==="WITNESS"){ck(W.verify(G,P,child,z),"original witness");return output("WITNESS",null,{chosen:z.chosen})}
  if(z.status==="UNKNOWN"){T.unknown++;children.push({j,status:z.status,T:z.T});continue}
  let check=W.verify(G,P,child,z);ck(check,"independent child");T.cores++;T.verifiedIncidences+=check.incidenceChecks??0;
  let c=compact(z.proof),rows=unpack(c);ck(JSON.stringify(rows)===JSON.stringify(z.proof),"compact roundtrip");
  let prefix=(opt.prefix??"fan:")+st.index+":"+j+":",ref=retain(G,P,child,{...z,proof:rows},prefix);W.dedup(P);
  T.proofNodes+=rows.length;T.compactBytes+=c.data.length;
  children.push({j,status:"CORE",ref,root:z.ref,exterior:z.exterior,compact:c,T:z.T,check,prefix});
  let h=P.D.get(ref);if(!(h&V))return output("CORE",ref,{exterior:ids(h)});
  branches.push({j,ref})
 }
 if(T.unknown)return output("UNKNOWN");
 let ref=(opt.prefix??"fan:")+st.index+":root",e=W.add(G,P,ref,base,branches);ck(!(e&V),"parent blocked");P.unique.push({ref,e});
 let check=W.verify(G,P,st,{status:"CORE",ref,proof:[],exterior:ids(e)});ck(check,"parent proof");
 return output("CORE",ref,{exterior:ids(e)})
}
function controls(){let seed=370773,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,queries:0,subsets:0,cores:0,witnesses:0,unknown:0,partialChildren:0};
 for(let t=0;t<180;t++){let n=3*(2+rnd(2)),C=[];for(let j=0;j<6+rnd(7);j++){let a=new Set;while(a.size<3)a.add(rnd(n));C.push([...a])}if(t%2===0)for(let r=0;r<n;r+=3)C.push([r,r+1,r+2]);let G=W.geometry(n,C),P=W.base(G),Y=[];for(let x=0;x<2**C.length;x++){T.subsets++;let rows=Array(n).fill(0);for(let j=0;j<C.length;j++)if(x>>j&1)for(let r of C[j])rows[r]++;if(rows.every(v=>v===1))Y.push(x)}
 for(let k=0;k<4;k++){let bank=C.map((_,j)=>j).filter(()=>rnd(4)!==0),st={index:k,pins:[],bank},ys=Y.filter(x=>C.every((_,j)=>!(x>>j&1)||bank.includes(j))),base="row:"+rnd(n),z=fan(G,P,st,base,100000,{childCap:100000,prefix:"test:"+t+":"});ck(z.status!=="UNKNOWN"&&(z.status==="WITNESS")===!!ys.length,"fan oracle");if(z.status==="CORE")ck(Y.every(x=>z.exterior.some(j=>x>>j&1)),"global parent");T[z.status==="CORE"?"cores":"witnesses"]++;T.queries++;
 let partial=fan(G,P,st,base,1,{childCap:1,prefix:"partial:"+t+":"+k+":"});if(partial.status==="UNKNOWN"){T.unknown++;T.partialChildren+=partial.children.filter(x=>x.status==="CORE").length}else if(partial.status==="CORE")ck(!ys.length,"partial sound");else ck(ys.length,"partial witness")
 }T.sources++}return T}
module.exports={fan,compact,unpack,retain,controls};
if(require.main===module)console.log(JSON.stringify(controls()));
