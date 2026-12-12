"use strict";
// Original root-conjunction incidence components; canonical seam local,
// original unmodified cover replay global. No arbitrary distributivity.
const ck=(b,m)=>{if(!b)throw Error(m)};
function solve(Q,C,S,P,cap=8){
 const A=P.analyze(Q),N=Q.p.nodes,parts=[],x=new Map(A.pins);
 let visited=0,incidences=0,localBits=0,work=0,maxWidth=0;
 function reduce(i,labels){visited++;if(A.cuts.has(i))return [3+A.cuts.get(i)];let n=N[i];if(n.t===2){if(x.has(n.label))return [3+x.get(n.label)];labels.add(n.label);return [2,n.label]}return [n.t,...n.kids.map(j=>reduce(j,labels))]}
 function flatten(i){if(!A.cuts.has(i)&&N[i].t===6){for(let j of N[i].kids)flatten(j);return;}let labels=new Set(),f=reduce(i,labels);parts.push({f,labels});}
 flatten(Q.p.root);
 let parent=parts.map((_,i)=>i),size=parent.map(()=>1),first=new Map();
 function find(i){while(parent[i]!==i){parent[i]=parent[parent[i]];i=parent[i]}return i}
 function join(i,j){i=find(i);j=find(j);if(i===j)return;if(size[i]<size[j])[i,j]=[j,i];parent[j]=i;size[i]+=size[j]}
 for(let i=0;i<parts.length;i++)for(let v of parts[i].labels){incidences++;if(first.has(v))join(i,first.get(v));else first.set(v,i)}
 let groups=new Map();for(let i=0;i<parts.length;i++){let g=find(i),q=groups.get(g)||[];q.push(parts[i].f);groups.set(g,q)}
 let unknown=false,solved=0;function tree(fs){if(fs.length===1)return fs[0];let m=fs.length>>1;return [6,tree(fs.slice(0,m)),tree(fs.slice(m))]}
 for(let fs of groups.values()){let w=C.encode(tree(fs));localBits+=w.length;let L=C.lower(w),z=S.solve(L,C,cap,P.policy);work+=z.work;maxWidth=Math.max(maxWidth,z.joinWidth,z.width);
 if(z.status==="EMPTY")return {status:"EMPTY",components:groups.size,solved,visited,incidences,localBits,work,maxWidth};
 if(z.status==="UNKNOWN"){unknown=true;continue;}solved++;for(let [v,b] of z.x){ck(!x.has(v)||x.get(v)===b,"component consistency");x.set(v,b)}}
 if(unknown)return {status:"UNKNOWN",components:groups.size,solved,visited,incidences,localBits,work,maxWidth};
 for(let v of Q.p.occ)if(!x.has(v))x.set(v,0);
 ck(C.lift(Q,x)!==null,"original full lift");
 return {status:"WITNESS",components:groups.size,solved,visited,incidences,localBits,work,maxWidth,x};
}
function campaign(C,S,P){
 let seed=190341,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},cases=0,assignments=0,positive=0,empty=0,unknown=0,refused=0,controls=[];
 function test(f,brute=true){let Q=C.lower(C.encode(f)),a=S.solve(Q,C,8,P.policy),b=solve(Q,C,S,P,8),vs=[...new Set(Q.p.occ)];
 if(a.status!=="UNKNOWN"&&b.status!=="UNKNOWN")ck(a.status===b.status,"baseline");
 if(brute){let sat=false;for(let k=0;k<2**vs.length;k++){let v=new Map(vs.map((q,i)=>[q,(k>>i)&1]));assignments++;if(C.lift(Q,v)!==null)sat=true}if(b.status!=="UNKNOWN")ck(sat===(b.status==="WITNESS"),"original exhaustive")}
 if(b.status==="WITNESS")ck(C.lift(Q,b.x)!==null,"full replay");
 cases++;positive+=b.status==="WITNESS";empty+=b.status==="EMPTY";unknown+=b.status==="UNKNOWN";refused+=a.status==="UNKNOWN"&&b.status!=="UNKNOWN";return {old:a.status,oldWidth:a.joinWidth,...b,x:undefined};}
 function f(d){if(!d||rnd(4)===0)return rnd(5)===0?[3+rnd(2)]:[2,rnd(7)];let t=5+rnd(3);return t===5?[5,f(d-1)]:[t,f(d-1),f(d-1)]}
 for(let i=0;i<400;i++)test(f(5));
 const and=(a,b)=>[6,a,b],or=(a,b)=>[7,a,b],not=a=>[5,a],v=i=>[2,i];
 for(let n of [2,4,8,16,32,64,128])for(let bad of [false,true]){
 let left=[],right=[];for(let i=0;i<n;i++){let a=v(2*i),b=v(2*i+1);left.push(or(not(a),b));right.push(or(a,not(b)));}
 // One contradictory local component, without a direct constant subtree.
 if(bad)right.push(v(0),not(v(1)));
 let root=and(left.reduce(and),right.reduce(and)),z=test(root,n<=4);ck(z.status===(bad?"EMPTY":"WITNESS"),"interleaved source");ck(z.maxWidth<=2,"bounded actual components");controls.push({n,bad,...z});
 }
 return {cases,assignments,positive,empty,unknown,refused,controls};
}
module.exports={solve,campaign};
if(require.main===module)console.log(JSON.stringify(campaign(require("./check_pnp_canonical_cook_cover_20261210.js"),require("./check_pnp_canonical_syntax_seam_20261213.js"),require("./check_pnp_structural_complement_seam_20261213.js"))));
