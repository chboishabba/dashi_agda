// Independent finite nonabelian negative/positive control. Not physical SU(N), CMP109 or a native proof.
function run() {
  const G=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
  const key=p=>p.join("");
  const ix=new Map(G.map((p,i)=>[key(p),i]));
  const mul=(x,y)=>ix.get(key(G[y].map(i=>G[x][i])));
  const inv=x=>G.findIndex((_,y)=>mul(x,y)===0&&mul(y,x)===0);
  // Finite nonabelian test only: deliberately choose a nonlinear readout
  // depending on both fine coordinates and on a spectator. Not CMP109 Q.
  const Q=(u,v,s)=>mul(mul(u,s),mul(v,inv(u)));
  const weight=(u,v,s)=>1+u+3*v+7*s+2*u*s;
  const density=(u,v,s)=>(u+2*v+s)%3!==0?1+((u*v+s)%4):0;
  const left=q=>q-2,right=q=>1-q*q;
  const cols=[0n,0n,0n,0n], chart=[0n,0n,0n,0n];
  let defects=0,notStraight=0;
  function add(acc,u,v,s) {
    const q=Q(u,v,s), w=mul(u,v),d=mul(q,inv(w));
    if(mul(d,w)!==q)throw Error("ordered defect reconstruction");
    const b=BigInt(weight(u,v,s)*density(u,v,s));
    const l=BigInt(left(q)),r=BigInt(right(q));
    [b,b*l,b*r,b*l*r].forEach((x,i)=>acc[i]+=x);
    return q!==w;
  }
  for(let u=0;u<6;u++)for(let v=0;v<6;v++)for(let s=0;s<6;s++){
    if(add(cols,u,v,s))notStraight++;
    defects++;
  }
  for(let w=0;w<6;w++)for(let v=0;v<6;v++)for(let s=0;s<6;s++){
    const u=mul(w,inv(v));
    if(mul(u,v)!==w)throw Error("Haar chart inverse");
    add(chart,u,v,s);
  }
  if(cols.some((v,i)=>v!==chart[i]))throw Error("weighted source mismatch");
  return {group:"S3",configurations:defects,nontrivialDefects:notStraight,matchedColumns:4,columns:cols.map(String)};
}
console.log(JSON.stringify(run()));
