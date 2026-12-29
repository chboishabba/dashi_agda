"use strict";
// Actual canonical Cook tree, boundary-variable relation, original lift.
const ck=(p,m)=>{if(!p)throw Error(m)};
function solve(Q,C,cap=20,policy=null){
 if(!Number.isInteger(cap)||cap<0||cap>20)throw RangeError('explicit width cap must be an integer in [0,20]');
 const P=Q.p,total=new Map(),pins=policy?policy.unatePins(Q):new Map(),cuts=policy?policy.complementCuts(Q):new Map();
 function count(i){if(cuts.has(i))return;let n=P.nodes[i];if(n.t===2&&!pins.has(n.label))total.set(n.label,(total.get(n.label)||0)+1);for(let j of n.kids)count(j)}count(P.root);
 const info=[],tables=[];let width=0,joinWidth=0,work=0;
 function build(i){
  const n=P.nodes[i],children=cuts.has(i)?[]:n.kids.map(build),cnt=new Map();
  if(n.t===2&&!pins.has(n.label))cnt.set(n.label,1);for(let u of children)for(let [v,c] of u.cnt)cnt.set(v,(cnt.get(v)||0)+c);
  const B=[...cnt.keys()].filter(v=>cnt.get(v)<total.get(v)).sort((a,b)=>a-b);width=Math.max(width,B.length);
  const S=[...new Set(children.flatMap(u=>u.B))].sort((a,b)=>a-b);joinWidth=Math.max(joinWidth,S.length);
  const h={i,n,B,S,cnt,children};info[i]=h;return h;
 }
 const root=build(P.root);if(Math.max(width,joinWidth)>cap)return {status:"UNKNOWN",width,joinWidth,work};
 const key=(B,x)=>B.map(v=>String(x.get(v))).join("");
 function each(B,fn){for(let bits=0;bits<2**B.length;bits++)fn(new Map(B.map((v,j)=>[v,(bits>>j)&1])));}
 function fill(h){
  h.children.forEach(fill);let T=new Map(),n=h.n;
  const put=(k,b,w)=>{let pair=T.get(k)||[null,null];if(pair[b]===null)pair[b]=w;T.set(k,pair)};
  if(cuts.has(h.i)){put("",cuts.get(h.i),{});work++;}
  else if(n.t===2){for(let b of pins.has(n.label)?[pins.get(n.label)]:[0,1]){put(h.B.length?String(b):"",b,{bit:b});work++;}}
  else if(n.t===3||n.t===4){put("",n.t===4?1:0,{});work++;}
  else each(h.S,x=>{
   const k=key(h.B,x),u=h.children[0],v=h.children[1],ka=key(u.B,x),kb=v?key(v.B,x):"",a=tables[u.i].get(ka),b=v?tables[v.i].get(kb):[{},null];
   for(let i=0;i<2;i++)for(let j=0;j<2;j++){work++;if(a?.[i]===null||a?.[i]===undefined||b?.[j]===null||b?.[j]===undefined)continue;let bit=n.t===5?1-i:n.t===6?i&j:i|j;put(k,bit,{ka,kb,i,j});}
  });
  tables[h.i]=T;
 }
 fill(root);
 if(!tables[root.i].get("")?.[1])return {status:"EMPTY",width,joinWidth,work};
 const x=new Map(pins);function back(h,k,b){let w=tables[h.i].get(k)[b];ck(w!==null,"trace");if(h.n.t===2){let v=h.n.label;ck(!x.has(v)||x.get(v)===w.bit,"shared variable");x.set(v,w.bit);}else if(h.children.length){back(h.children[0],w.ka,w.i);if(h.children.length===2)back(h.children[1],w.kb,w.j);}}
 back(root,"",1);for(let v of P.occ)if(!x.has(v))x.set(v,0);ck(C.lift(Q,x)!==null,"original exact-cover lift");return {status:"WITNESS",width,joinWidth,work,x};
}
function campaign(C){
 let seed=917523,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n},cases=0,positive=0,empty=0,work=0,maxW=0,maxJ=0,guards=0,chain=[];
 function check(f,brute=true){let Q=C.lower(C.encode(f)),z=solve(Q,C);ck(z.status!=="UNKNOWN","fixture");let vars=[...new Set(Q.p.occ)];if(brute){let sat=false;for(let b=0;b<2**vars.length;b++)if(C.lift(Q,new Map(vars.map((v,j)=>[v,(b>>j)&1])))!==null){sat=true;break}ck(sat===(z.status==="WITNESS"),"source existential");}
 ck(z.work<=4*Q.p.nodes.length*2**z.joinWidth,"table row work");let refuse=solve(Q,C,0);if(z.joinWidth>0||z.width>0){ck(refuse.status==="UNKNOWN","width guard");guards++;}
 cases++;positive+=z.status==="WITNESS";empty+=z.status==="EMPTY";work+=z.work;maxW=Math.max(maxW,z.width);maxJ=Math.max(maxJ,z.joinWidth);return z;
 }
 function f(d){if(!d||rnd(4)===0)return rnd(5)===0?[3+rnd(2)]:[2,rnd(7)];let t=5+rnd(3);return t===5?[5,f(d-1)]:[t,f(d-1),f(d-1)];}
 for(let i=0;i<400;i++)check(f(5));
 // Original chain of local equalities: each repeated label crosses only adjacent groups.
 const eq=(a,b)=>[6,[7,[5,[2,a]],[2,b]],[7,[2,a],[5,[2,b]]]];
 for(let n of [2,4,8,16,32,64,128])for(let bad of [false,true]){
  let f=[2,0];for(let i=0;i<n-1;i++)f=[6,f,eq(i,i+1)];f=[6,f,bad?[5,[2,n-1]]:[2,n-1]];
  let z=check(f,n<=8);ck(z.status===(bad?"EMPTY":"WITNESS")&&z.joinWidth<=3,"chain seam");chain.push({n,bad,width:z.width,joinWidth:z.joinWidth,work:z.work});
 }
 return {cases,positive,empty,work,maxW,maxJ,guards,chain};
}
if(typeof module!=="undefined")module.exports={solve,campaign};
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(campaign(require("./check_pnp_canonical_cook_cover_20261210.js"))));
