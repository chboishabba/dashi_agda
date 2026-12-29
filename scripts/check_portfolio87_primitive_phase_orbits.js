// Classical periodic orbit counting, Mobius inversion and Bowen-Lanford zeta; DASHI scoped phase/ghost crosswalk.
// Stage incidence donor #1597 0c8d4489, blob 51701200ac8e1a6c7b9c1ac22f15bec00e6e2dba; phase labels diagnostic.
function campaign(){
  let checks=0,seed=369;
  function ck(x,msg){checks++;if(!x)throw Error(msg);}
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const zero=()=>[0,0,0];
  const push=(v,k)=>{let a=zero();v.forEach((x,i)=>a[(i*k)%3]+=x);return a};
  const sum=v=>v.reduce((a,b)=>a+b,0);
  const mu=n=>{let k=n,s=1;for(let p=2;p*p<=k;p++)if(k%p===0){k/=p;s=-s;if(k%p===0)return 0;}return k>1?-s:s};
  const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
  const adj=(v,E)=>Array.from({length:v},(_,i)=>E.map((e,j)=>[...e,j]).filter(e=>e[0]===i));
  function traces(v,E,N){
    let A=adj(v,E),T=Array.from({length:N+1},zero);
    for(let s=0;s<v;s++){
      let x=Array.from({length:v},zero);x[s][0]=1;
      for(let n=1;n<=N;n++){
        let y=Array.from({length:v},zero);
        for(let i=0;i<v;i++)for(const [,j,g] of A[i])for(let a=0;a<3;a++)y[j][(a+g)%3]+=x[i][a];
        x=y;for(let g=0;g<3;g++)T[n][g]+=x[s][g];
      }
    }return T;
  }
  function brute(v,E,N){
    const A=adj(v,E),P=Array.from({length:N+1},zero),T=Array.from({length:N+1},zero);
    for(let s=0;s<v;s++){
      function walk(i,g,w){
        let n=w.length;
        if(n&&i===s){
          T[n][g]++;
          let primitive=true;
          for(let d=1;d<n;d++)if(n%d===0&&w.every((e,j)=>e===w[j%d])){primitive=false;break;}
          if(primitive){
            let canonical=true;
            for(let d=1;d<n;d++){
              for(let j=0;j<n;j++){let a=w[j],b=w[(d+j)%n];if(a<b)break;if(a>b){canonical=false;break;}}
              if(!canonical)break;
            }
            if(canonical)P[n][g]++;
          }
        }
        if(n<N)for(const [,j,h,id] of A[i])walk(j,(g+h)%3,[...w,id]);
      }walk(s,0,[]);
    }return {T,P};
  }
  const moment=x=>[x[0]-x[2],x[1]-x[2]];
  const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c-b*d];
  const add=([a,b],[c,d])=>[a+c,b+d];
  function spectral(v,E,N){
    const M=Array.from({length:v},()=>Array.from({length:v},()=>[0,0]));
    const phases=[[1,0],[0,1],[-1,-1]];
    for(const [i,j,g] of E)M[i][j]=add(M[i][j],phases[g]);
    let X=Array.from({length:v},(_,i)=>Array.from({length:v},(_,j)=>[i===j?1:0,0])),R=[[0,0]];
    for(let n=1;n<=N;n++){
      X=X.map(row=>Array.from({length:v},(_,j)=>row.reduce((s,x,k)=>add(s,mul(x,M[k][j])),[0,0])));
      R.push(X.reduce((s,row,i)=>add(s,row[i]),[0,0]));
    }return R;
  }
  let totals={graphs:0,lengths:0,primePowers:0,primitiveCycles:0,gauge:0};
  function verify(v,E,N){
    const T=traces(v,E,N),B=brute(v,E,N),S=spectral(v,E,N),P=Array.from({length:N+1},zero);
    ck(eq(T,B.T),"original closed walks");
    for(let n=1;n<=N;n++){
      let x=zero(),y=T[n].slice();
      for(let d=1;d<=n;d++)if(n%d===0){
        let a=push(T[n/d],d);for(let g=0;g<3;g++)x[g]+=mu(d)*a[g];
        if(d<n){let b=push(P[d],n/d);for(let g=0;g<3;g++)y[g]-=d*b[g];}
      }
      ck(eq(x,y),"Mobius versus triangular BIDI");
      ck(x.every(a=>a>=0&&a%n===0),"nonnegative divisible primitive count");
      P[n]=x.map(a=>a/n);ck(eq(P[n],B.P[n]),"original primitive orbit enumeration");
      ck(eq(moment(T[n]),S[n]),"independent cyclotomic transfer matrix");
      let [a,b]=S[n],D=sum(T[n]);ck(eq([D+2*a-b,D-a+2*b,D-a-b],T[n].map(t=>3*t)),"DC+wave reconstruction");
      for(let p of [2,3,5,7]){
        let k=n;while(k>1&&k%p===0)k/=p;
        if(n>1&&k===1){let z=push(T[n/p],p);ck(eq(T[n].map((t,g)=>t-z[g]),P[n].map(t=>n*t)),"prime-power ghost difference");totals.primePowers++;}
      }
      totals.lengths++;totals.primitiveCycles+=sum(P[n]);
    }
    let h=Array.from({length:v},(_,i)=>i%3),G=E.map(([i,j,g])=>[i,j,(g+h[j]-h[i]+3)%3]);
    ck(eq(T,traces(v,G,N)),"gauge coboundary invariant");totals.gauge++;totals.graphs++;
    return {T,P};
  }
  // Exact 18 edge incidences from #1597 check_stage_spiral_bidi.py.
  // Phase label index mod 3 is a NEW test cocycle, not native semantic authority.
  const stage=Array.from({length:12},(_,i)=>[i,i+1]);
  stage.push([4,1],[5,3],[5,0],[6,6],[9,9],[10,1]);
  const result=verify(13,stage.map(([i,j],e)=>[i,j,e%3]),10);
  for(let t=0;t<160;t++){
    let v=1+rand(4),E=[];
    for(let i=0;i<v;i++){let m=rand(4);for(let j=0;j<m;j++)E.push([i,rand(v),rand(3)]);}
    verify(v,E,7);
  }
  const a=verify(1,[[0,0,0]],7),b=verify(1,[[0,0,1]],7);
  ck(eq(a.T.map(sum),b.T.map(sum))&&!eq(a.T,b.T),"scalar traces lose phase");
  const c=verify(2,[[0,0,0],[0,1,2]],7);
  ck(eq(a.T,c.T),"full periodic traces lose transient carrier");
  // Even exact nonnegative finite observations need not be periodic traces.
  ck((2-push([1,0,0],2)[0])%2!==0,"non-realizable ghost control");
  return {checks,...totals,stageTraces:result.T.slice(1),stagePrimitive:result.P.slice(1),negativeControls:3};
}
console.log(JSON.stringify(campaign(),null,2));
