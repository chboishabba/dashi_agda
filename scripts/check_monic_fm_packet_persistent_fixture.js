// Exact finite coordinate and Howell-style replay fixture, not actual FM rows.
function campaign(){
 let checks=0,solves=0,conflicts=0,nonunits=0,seed=369;
 const ck=(b,s)=>{checks++;if(!b)throw Error(s)},mod=(x,m)=>(x%m+m)%m;
 const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 const dot=(a,b,m)=>mod(a.reduce((s,x,i)=>s+x*b[i],0),m);
 const inv=(a,m)=>{for(let i=1;i<m;i++)if(mod(a*i,m)===1)return i;throw Error("nonunit")};
 const ax=(a,b,k,m)=>a.map((v,i)=>mod(v+k*b[i],m));
 function mat(m,mode){
  let h=inv(2,m);
  return mode===0?[[0,0,0,1,0],[0,-h,h,-3,-1],[1,0,-1,3,3],[0,h,h,-1,-3],[0,0,0,0,1]]:
   mode===1?[[h,-2],[0,1]]:[[1,-1,6],[0,h,-4],[0,0,1]]
 }
 function insert(E,m){
  const n=E[0][0].length,L=E.length,rows=E.map(([a,b],i)=>[a.map(x=>mod(x,m)),mod(b,m),Array.from({length:L},(_,j)=>+(i===j))]),P=new Map();
  const sub=(r,s,k)=>[ax(r[0],s[0],-k,m),mod(r[1]-k*s[1],m),ax(r[2],s[2],-k,m)];
  const scale=(r,k)=>[r[0].map(x=>mod(k*x,m)),mod(k*r[1],m),r[2].map(x=>mod(k*x,m))];
  while(rows.length){let r=rows.pop();while(true){let j=r[0].findIndex(x=>x);if(j<0){if(r[1])return {cert:r[2]};break}
   let c=r[0][j],v=1;while(c%(v*5)===0)v*=5;
   let o=P.get(j);if(o&&o[0][j]<=v){r=sub(r,o,c/o[0][j]);continue}
   r=scale(r,inv(c/v,m));P.set(j,r);if(v>1){nonunits++;rows.push(scale(r,m/v))}if(o)rows.push(sub(o,r,o[0][j]/v));break;
  }}
  let x=Array(n).fill(0);for(let j of [...P.keys()].sort((a,b)=>b-a)){let r=P.get(j),v=r[0][j],t=mod(r[1]-dot(r[0],x,m),m);ck(t%v===0,"divisibility");x[j]=t/v}return {x}
 }
 for(let m of [5,25,125])for(let mode of [0,1,2]){
  let B=mat(m,mode),n=B.length;
  for(let t=0;t<160;t++){
   let y=Array.from({length:n},()=>rand(m)),x=B.map(r=>dot(r,y,m));
   let raw=mode===0?x:mode===1?[-x[1],-x[0],0,x[0],x[1]]:[x[2],x[1],x[0],x[1],x[2]];
   let mom=j=>dot(raw,[-2,-1,0,1,2].map(q=>q**j),m);
   ck(mode===0?mom(0)===y[0]&&mom(1)===y[1]&&mom(2)===y[2]&&raw[0]===y[3]&&raw[4]===y[4]:mode===1?mom(1)===y[0]&&raw[4]===y[1]:mom(0)===y[0]&&mom(2)===y[1]&&raw[4]===y[2],"moment inverse");
   let rows=Array.from({length:4},()=>Array.from({length:n},()=>5*rand(m)%m)); rows[0][0]=1;
   if(t%2===0)rows.push(rows[0].slice());
   let E=rows.map((r,i)=>[r,dot(r,x,m)]);if(t%2===0)E[E.length-1][1]=mod(E[0][1]+1,m);
   let F=E.map(([r,b])=>[Array.from({length:n},(_,j)=>dot(r,B.map(a=>a[j]),m)),b]);
   for(let i=0;i<E.length;i++)ck(dot(E[i][0],x,m)===dot(F[i][0],y,m),"pairing");
   let a=insert(E,m),b=insert(F,m);ck(!!a.cert===!!b.cert,"same status");
   if(b.cert){conflicts++;for(let j=0;j<n;j++)ck(dot(b.cert,E.map(r=>r[0][j]),m)===0,"original separator");ck(dot(b.cert,E.map(r=>r[1]),m)!==0,"mark")}
   else{solves++;let z=B.map(r=>dot(r,b.x,m));ck(E.every(([r,t])=>dot(r,z,m)===t),"original witness")}
  }
 }
 return {checks,solves,conflicts,nonunits}
}
console.log(JSON.stringify(campaign(),null,2));
