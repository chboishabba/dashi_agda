// Independent covariance audit; source: Canyellas et al. DOI 10.1038/s41567-024-02551-8
function c3Audit(){
  const R=[[1,0,0],[0,-.5,-Math.sqrt(3)/2],[0,Math.sqrt(3)/2,-.5]];
  const tr=a=>a[0].map((_,j)=>a.map(r=>r[j]));
  const mul=(a,b)=>a.map(r=>b[0].map((_,j)=>r.reduce((s,v,k)=>s+v*b[k][j],0)));
  const err=(a,b)=>Math.max(...a.flatMap((r,i)=>r.map((v,j)=>Math.abs(v-b[i][j]))));
  function T(a,b){let l=a+b/2,m=b*Math.sqrt(3)/2,sp=-.105,pp=-.174,pi=.0421;return [[.072,l*sp,m*sp],[-l*sp,pi+l*l*(pp-pi),l*m*(pp-pi)],[-m*sp,l*m*(pp-pi),pi+m*m*(pp-pi)]]}
  let checks=0,worst=0;function check(d){if(d>1e-12)throw Error("C3 covariance");checks++;worst=Math.max(worst,d)}
  for(let [a,b] of [[1,0],[0,1],[-1,1],[-1,0],[0,-1],[1,-1]])check(err(T(-a-b,a),mul(mul(R,T(a,b)),tr(R))));
  for(let lambda of [0,.1])for(let spin of [-1,1]){let real=[[0,0,0],[0,.0366,0],[0,0,.0366]],imag=[[0,0,0],[0,0,-spin*lambda],[0,spin*lambda,0]];check(err(real,mul(mul(R,real),tr(R))));check(err(imag,mul(mul(R,imag),tr(R))))}
  check(err(mul(mul(R,R),R),[[1,0,0],[0,1,0],[0,0,1]]));
  function pts(g,s,x=0,y=0){if(g===0){let p=[];for(let a=0;a<=s;a++)for(let b=0;b<=s-a;b++)p.push([x+a,y+b]);return p}let h=s*2**(g-1);return [...pts(g-1,s,x,y),...pts(g-1,s,x+h,y),...pts(g-1,s,x,y+h)]}
  for(let g=0;g<=5;g++){let L=3*2**g,p=pts(g,3),S=new Set(p.map(a=>a.join(",")));for(let [a,b] of p)check(S.has([L-a-b,a].join(","))?0:1)}
  return {checks,worst};
}
console.log(JSON.stringify(c3Audit(),null,2));
