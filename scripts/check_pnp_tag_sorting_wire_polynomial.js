'use strict';
// Johl Brown / DASHI, agent-assisted. Independent explicit bounded-fanin
// reference, not native CSLib gate model or machine-time proof.
// K.E. Batcher DOI 10.1145/1468075.1468121; CSLib Frontier 39bf4f39
// Sorting/Equality (Samuel Schlesinger), SortingCheck (Vincent Liew).
// Zhou arXiv:2611.38525v1 Lemma 7.19/Theorem 7.21; original §68 phase.
// All inputs evaluated through finite acyclic Boolean gate lists.
// Cut checks are integer monomial comparisons, not actual tensor covers.
function campaign(){
  const ck=(v,m)=>{if(!v)throw Error(m)};
  const bits=(x,w)=>Array.from({length:w},(_,i)=>(x>>(w-1-i))&1);
  function builder(n){
    const g=[];const add=(op,a,b)=>{g.push([op,a,b]);return n+g.length-1};
    const zero=add("const",0),one=add("const",1);
    const NOT=a=>add("not",a),AND=(a,b)=>add("and",a,b),OR=(a,b)=>add("or",a,b),XOR=(a,b)=>add("xor",a,b);
    const equal=(a,b)=>a.reduce((e,x,i)=>AND(e,NOT(XOR(x,b[i]))),one);
    const gt=(a,b)=>{let eq=one,gr=zero;for(let i=0;i<a.length;i++){gr=OR(gr,AND(eq,AND(a[i],NOT(b[i]))));eq=AND(eq,NOT(XOR(a[i],b[i])))}return gr};
    let comparators=0;
    function exchange(a,b,k,up){
      const flag=up?gt(a.slice(0,k),b.slice(0,k)):gt(b.slice(0,k),a.slice(0,k)),nf=NOT(flag);
      comparators++;
      return [a.map((v,i)=>OR(AND(nf,v),AND(flag,b[i]))),b.map((v,i)=>OR(AND(nf,v),AND(flag,a[i])))];
    }
    function sort(rows,k){
      let a=rows.map(x=>x.slice()),N=a.length;
      ck(N>0&&(N&(N-1))===0,"arity power");
      for(let size=2;size<=N;size*=2)
        for(let step=size/2;step>=1;step/=2)
          for(let i=0;i<N;i++){let j=i^step;if(j>i)[a[i],a[j]]=exchange(a[i],a[j],k,(i&size)===0)}
      return a;
    }
    function finish(out){return {n,g,out,comparators,eval(input){ck(input.length===n,"input size");let v=input.slice();for(const [op,a,b] of g){v.push(op==="const"?a:op==="not"?1-v[a]:op==="and"?v[a]&v[b]:op==="or"?v[a]|v[b]:v[a]^v[b])}return v[out]}}}
    return {zero,one,NOT,AND,OR,XOR,equal,sort,finish};
  }
  function tag(h){const n=2**h,N=3*n*h,B=builder(N);let rows=Array.from({length:n},(_,i)=>Array.from({length:2*h},(_,j)=>i*2*h+j));
    rows=B.sort(rows,h);let ok=B.one;
    for(let j=0;j<n;j++){let dest=bits(j,h).map(x=>x?B.one:B.zero).concat(Array.from({length:h},(_,k)=>2*n*h+j*h+k));ok=B.AND(ok,B.equal(rows[j],dest))}
    return B.finish(ok);
  }
  function unit(d,w){const m=2**d,B=builder(m*(w+1));const rows=B.sort(Array.from({length:m},(_,i)=>Array.from({length:w+1},(_,j)=>i*(w+1)+j)),w);
    let ok=B.one;
    for(let j=1;j<m;j++){let conflict=B.AND(B.equal(rows[j-1].slice(0,w),rows[j].slice(0,w)),B.XOR(rows[j-1][w],rows[j][w]));ok=B.AND(ok,B.NOT(conflict))}
    return B.finish(ok);
  }
  const tagRef=(x,y)=>x.every(([j,v])=>y[j]===v)&&new Set(x.map(a=>a[0])).size===x.length;
  const unitRef=x=>x.every(([k,s])=>x.every(([l,t])=>k!==l||s===t));
  const tagInput=(x,y,h)=>x.flatMap(([j,v])=>bits(j,h).concat(bits(v,h))).concat(y.flatMap(v=>bits(v,h)));
  const unitInput=(x,w)=>x.flatMap(([k,s])=>bits(k,w).concat([s]));
  let tagCases=0,unitCases=0,tagPositive=0,unitPositive=0,cutPairChecks=0,monomialChecks=0,monomialPasses=0;
  const gates=[];
  let seed=70001;const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n;
  for(let h=1;h<=6;h++){
    const n=2**h,T=tag(h),U=unit(h+1,2*h+1),w=2*h+1;
    ck(4*T.comparators===n*h*(h+1),"tag comparator count");
    ck(4*U.comparators===2*n*(h+1)*(h+2),"unit comparator count");
    gates.push({h,tagInputs:T.n,tagGates:T.g.length,unitInputs:U.n,unitGates:U.g.length});
    const test=(X,Y)=>{const want=tagRef(X,Y);ck(T.eval(tagInput(X,Y,h))===Number(want),"tag exact");tagCases++;tagPositive+=Number(want)};
    const testU=X=>{const want=unitRef(X);ck(U.eval(unitInput(X,w))===Number(want),"unit exact");unitCases++;unitPositive+=Number(want)};
    if(h===1){for(let i=0;i<16;i++)for(let y=0;y<4;y++)test([[i&1,(i>>1)&1],[(i>>2)&1,(i>>3)&1]],[y&1,(y>>1)&1]);
      // All 4-record unit formulas on the 2 lowest names and both polarities.
      for(let i=0;i<256;i++)testU(Array.from({length:4},(_,j)=>[(i>>(2*j))&1,(i>>(2*j+1))&1]));
    }
    for(let k=0;k<32;k++){
      let Y=Array.from({length:n},()=>rnd(n)),X=Y.map((v,j)=>[j,v]);
      for(let i=n-1;i>0;i--){let j=rnd(i+1);[X[i],X[j]]=[X[j],X[i]]}
      test(X,Y);X[rnd(n)]=[rnd(n),rnd(n)];test(X,Y);
      let Z=Array.from({length:2*n},()=>[rnd(2**w),rnd(2)]);testU(Z);
      Z=Z.map(([j,_])=>[j,j&1]);testU(Z);
    }
  }
  const parity=x=>{let p=0;while(x){p^=1;x&=x-1}return p};
  const edges=[];for(let i=0;i<8;i++)for(let j=i+1;j<8;j++)edges.push([i,j]);
  const cuts=[1,2,3,4,5,6];
  const cross=(k,[i,j])=>parity(k&(i^j));
  const D=edges.map(([i,j])=>parity(i^j)?3:4);
  for(let e=0;e<edges.length;e++){ck(D[e]===cuts.reduce((s,k)=>s+cross(k,edges[e]),0),"cut decomposition");cutPairChecks++}
  const degree=a=>a.reduce((s,v,e)=>s+v*D[e],0);
  const cutDegree=(a,k)=>a.reduce((s,v,e)=>s+v*cross(k,edges[e]),0);
  for(let t=0;t<4096;t++){
    const a=edges.map(()=>rnd(5)),b=edges.map(()=>rnd(5));
    ck(degree(a)===cuts.reduce((s,k)=>s+cutDegree(a,k),0),"monomial degree");
    if(cuts.every(k=>cutDegree(a,k)<=cutDegree(b,k))){ck(degree(a)<=degree(b),"single restriction rank implication");monomialPasses++}
    monomialChecks++;
  }
  return {tagCases,tagPositive,unitCases,unitPositive,gates,cutPairChecks,monomialChecks,monomialPasses,completeGraphDegree:D.reduce((a,b)=>a+b,0),spanningTreeDegree:21};
}
module.exports={campaign};
if(require.main===module)console.log(JSON.stringify(campaign()));
