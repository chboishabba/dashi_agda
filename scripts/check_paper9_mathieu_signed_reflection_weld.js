// Reuse literal spatial D4 and centre gauge from IITJFineFourOneFourS3ZetaGaugeExact,
// signed character convention from iit_jfine_d4_s3_mixed_character_audit.py.
// Actual X6 negation and central nine-plane from existing Heisenberg owners.
// Mathieu S,T from MathieuPresentationAction (Leech 1969).
// Constructive C2 linear weld over Q, not a set isomorphism of signed fixed
// points, not a full S3/Monster intertwiner, not a normality proof.
function audit(sourceRun,inspectPartitions=null){
 const A=(p,m)=>{if(!p)throw Error(m)};
 const id=n=>Array.from({length:n},(_,i)=>i),comp=(p,q)=>q.map(x=>p[x]),key=p=>String.fromCharCode(...p);
 const I=id(9),R=[6,3,0,7,4,1,8,5,2],F=[2,1,0,5,4,3,8,7,6];
 const D=[];for(let t=0;t<2;t++)for(let k=0;k<4;k++){let p=I;for(let j=0;j<k;j++)p=comp(R,p);if(t)p=comp(p,F);D.push([p,t?-1:1])}
 const ix=[0,1,2,3,5,6,7,8],decode=n=>{let a=Array(9).fill(0);for(let i of ix){a[i]=n%3;n=Math.floor(n/3)}return a},encode=a=>ix.reduceRight((n,i)=>3*n+a[i],0);
 const neg=n=>encode(decode(n).map(x=>(3-x)%3)),act=(p,n)=>encode(p.map(i=>decode(n)[i]));
 let refs=new Map(),basis=[],bad=0,orbitChecks=0;
 for(let n=0;n<6561;n++){if(refs.has(n))continue;let m=new Map(),conflict=false;for(let [p,s] of D){let v=act(p,n);if(m.has(v)&&m.get(v)!==s)conflict=true;m.set(v,s)}for(let [v,s] of m)refs.set(v,[n,s,conflict]);if(conflict)bad++;else basis.push(n)}
 let plus=[],minus=[],pairs=[],refl=new Map();
 for(let n of basis){let [m,s,b]=refs.get(neg(n));A(!b,"reflection preserves admitted orbit");refl.set(n,[m,s]);if(n===m)(s===1?plus:minus).push("a"+n);else if(n<m)pairs.push(["a"+n,"a"+m,s])}
 // Explicit signed orbit vectors: check every coefficient under D4 and negation.
 for(let n of basis){let v=new Map();for(let [p,s] of D)v.set(act(p,n),s);for(let [x,s] of v){for(let [p,t] of D){A(v.get(act(p,x))===s*t,"A1 eigenvector");orbitChecks++}let [m,t]=refl.get(n);A(refs.get(neg(x))[0]===m&&refs.get(neg(x))[1]===s*t,"reflection on orbit basis");orbitChecks++}}
 A(basis.length===711&&bad===243&&plus.length===7&&minus.length===8&&pairs.length===348,"signed basis census");
 const finePairs=pairs.length,finePlus=plus.length,fineMinus=minus.length;
 // X6 additive inversion preserves the actual coordinate nine-plane
 // (first two free trits, other four zero).
 const neg6=n=>{let v=0,w=1;for(let k=0;k<6;k++){v+=((3-n%3)%3)*w;n=Math.floor(n/3);w*=3}return v};
 let outer=[],planePairs=0,outerPairs=0;
 for(let n=0;n<729;n++){let m=neg6(n);A(neg6(m)===n&&(n<9)===(m<9),"plane stable");if(n===m){A(n===0,"unique fixed");plus.push("x"+n)}else if(n<m){if(n<9){pairs.push(["x"+n,"x"+m,1]);planePairs++}else{outer.push(["x"+n,"x"+m,1]);outerPairs++}}}
 A(planePairs===4&&outerPairs===360&&plus.length===8&&minus.length===8&&pairs.length===352,"nine defect balances");
 const S=[0,5,10,1,9,7,4,2,11,3,8,6],T=[9,5,10,4,3,1,7,6,11,0,2,8],G=[id(12)],seen=new Set([key(G[0])]);
 for(let i=0;i<G.length;i++)for(let gen of [S,T]){let p=comp(gen,G[i]),k=key(p);if(!seen.has(k)){seen.add(k);G.push(p);A(G.length<=95040,"closure")}}
 const H=G.filter(p=>p[0]===0&&p[1]===1),K=H.filter(p=>p[2]===2&&p[3]===3);
 let z=K.find(p=>key(p)!==key(id(12))&&key(comp(p,p))===key(id(12)));
 A(H.length===720&&K.length===8&&z,"actual involution");
 // Literal native word table from MathieuQuaternionAffineNineExact.
 const qwords=["","tstsssstsssssstsstssssssstsss","sssssstsssstsstss","tstsssstsstsstssssss","tsssstsstsssstsssstsst","ssssstsstsssstsssstsstst","sstsstsstsssstsstssssstssst","ssstsstsssssstssstsstssstsstss"],tw=["stssstssssstssstss","ssssstsssstsssssstsstssssss"];
 const evalWord=w=>[...w].reduce((p,g)=>comp(g==="s"?S:T,p),id(12));
 const Q=qwords.map(evalWord),V=tw.map(evalWord);
 const mul=[[0,2,4,6],[2,1,6,5],[4,7,1,2],[6,4,3,1]];
 let wordProductChecks=0,translationChecks=0,quaternionChartChecks=0;
 for(let a=0;a<8;a++){A(K.some(p=>key(p)===key(Q[a])),"literal Q8 word");for(let b=0;b<8;b++){let c=mul[a>>1][b>>1]^(a&1)^(b&1);for(let i=0;i<12;i++){A(Q[c][i]===Q[a][Q[b][i]],"native Q8 multiplication");wordProductChecks++}}}
 A(new Set(Q.map(p=>p[4])).size===8&&key(Q[1])===key(z),"actual free eight orbit");
 const pow=(p,n)=>n===0?id(12):comp(p,pow(p,n-1));
 const at=(a,b)=>comp(pow(V[0],a),pow(V[1],b))[3],chart=id(9).map(x=>at(Math.floor(x/3),x%3));
 A(new Set(chart).size===9&&chart.every(x=>x>=3),"native nine BIDI");
 for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++)for(let d=0;d<3;d++){
   A(comp(pow(V[0],a),pow(V[1],b))[at(c,d)]===at((a+c)%3,(b+d)%3),"translation readback");translationChecks++}
 for(let p of Q){let u=chart.indexOf(p[chart[3]]),v=chart.indexOf(p[chart[1]]);
 for(let a=0;a<3;a++)for(let b=0;b<3;b++){let expected=at((a*Math.floor(u/3)+b*Math.floor(v/3))%3,(a*(u%3)+b*(v%3))%3);
 A(p[at(a,b)]===expected,"native affine matrix");quaternionChartChecks++}}
 const cosets=["","sstsssssstssstsssst","stsssstsstsssss","tsssstssts","tssstsstssts","sstsstsssstssst","stsstsstssssstss","ssstsssstsst","sstssstsstsstsss","tstsssssstssssst"].map(evalWord);
 const products=cosets.flatMap(p=>[0,1,2].flatMap(a=>[0,1,2].flatMap(b=>Q.map(q=>comp(p,comp(pow(V[0],a),comp(pow(V[1],b),q)))))));
 const hkeys=new Set(H.map(key)),prodkeys=new Set(products.map(key));
 A(products.length===720&&prodkeys.size===720&&products.every(p=>hkeys.has(key(p))),"actual transversal");
 const targetPairs=[],visited=new Set();for(let p of H){let k=key(p),q=key(comp(z,p));if(!visited.has(k)){A(k!==q,"free left action");visited.add(k);visited.add(q);targetPairs.push([k,q])}}
 A(targetPairs.length===360,"target pairs");
 // F: source basis -> target; B: twice inverse. Use integer sparse vectors.
 // A signed paired orbit (u,v) with R(u)=s*v maps to (e0,s*e1).
 // A + fixed and a - fixed map to e0+e1, e0-e1. B is exact scaled inverse.
 const maps=new Map(),back=new Map(),sr=new Map(),tr=new Map();
 function pairBlock(u,v,s,a,b){maps.set(u,[[a,1]]);maps.set(v,[[b,s]]);back.set(a,[[u,2]]);back.set(b,[[v,2*s]]);sr.set(u,[[v,s]]);sr.set(v,[[u,s]]);tr.set(a,[[b,1]]);tr.set(b,[[a,1]])}
 function fixedBlock(u,v,a,b){maps.set(u,[[a,1],[b,1]]);maps.set(v,[[a,1],[b,-1]]);back.set(a,[[u,1],[v,1]]);back.set(b,[[u,1],[v,-1]]);sr.set(u,[[u,1]]);sr.set(v,[[v,-1]]);tr.set(a,[[b,1]]);tr.set(b,[[a,1]])}
 let idx=0;for(let [u,v,s] of pairs){let [a,b]=targetPairs[idx++];pairBlock(u,v,s,"0"+a,"0"+b)}
 for(let i=0;i<plus.length;i++){let [a,b]=targetPairs[idx++];fixedBlock(plus[i],minus[i],"0"+a,"0"+b)}
 A(idx===360,"first copy");idx=0;for(let [u,v,s] of outer){let [a,b]=targetPairs[idx++];pairBlock(u,v,s,"1"+a,"1"+b)}
 A(idx===360&&maps.size===1440&&back.size===1440,"full rank");
 function apply(M,v){let w=new Map();for(let [a,k] of v)for(let [b,l] of M.get(a))w.set(b,(w.get(b)||0)+k*l);return [...w].filter(x=>x[1]).sort((a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:0)}
 const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 let inverseChecks=0,intertwineChecks=0;for(let a of maps.keys()){A(eq(apply(back,maps.get(a)),[[a,2]]),"BF=2I");A(eq(apply(tr,maps.get(a)),apply(maps,sr.get(a))),"forward equivariance");inverseChecks++;intertwineChecks++}
 for(let a of back.keys()){A(eq(apply(maps,back.get(a)),[[a,2]]),"FB=2I");A(eq(apply(sr,back.get(a)),apply(back,tr.get(a))),"reverse equivariance");inverseChecks++;intertwineChecks++}
 // C3 extension obstruction: the actual 711 sector is C3-fixed,
 // while two regular H copies have only 480 C3-fixed dimensions.
 const c3=H.find(p=>key(p)!==key(id(12))&&key(comp(p,comp(p,p)))===key(id(12)));A(c3&&711>2*720/3,"C3 obstruction");
 // Full H orbit partitions on decimal words (joint residual retained).
 // All fixed depths through five; m>=4 splits distinct equality patterns.
 let partitions=[];for(let m=1;m<=5;m++){let B=10**m,mark=new Int32Array(B).fill(-1),os=[];for(let w=0;w<B;w++){if(mark[w]>=0)continue;let d=String(w).padStart(m,"0").split("").map(Number),orb=[...new Set(products.map(p=>d.reduce((a,x)=>10*a+p[x+2]-2,0)))];for(let x of orb){A(mark[x]===-1,"partition");mark[x]=os.length}os.push(orb)}A(os.reduce((s,o)=>s+o.length,0)===B,"coverage");partitions.push(os)}
 if(inspectPartitions)inspectPartitions(partitions);
 let counts=0,reverseCells=0,movingOrbitCells=0,orbitRows=[],controls=0;
 function observed(L,digits,moving){for(let m=1;m<=5;m++){let B=10**m,N=L-m+1,c=new Int32Array(B);const mc=new Int32Array(B);for(let j=0;j<N;j++){c[Number(digits.slice(j,j+m))]++;mc[Number(moving.slice(j,j+m))]++;}
 let maxWithin=0,maxBetween=0,maxD=0;
 for(let o of partitions[m-1]){let k=o.length,C=o.reduce((s,w)=>s+c[w],0),between=B*C-k*N,e=o.reduce((a,w)=>Math.max(a,Math.abs(B*c[w]-N)),0);A(Math.abs(between)<=k*e,"reverse between");maxBetween=Math.max(maxBetween,Math.abs(between));for(let w of o){A(c[w]===mc[w],"moving count same original");movingOrbitCells++;let within=k*c[w]-C,D=B*c[w]-N;A(k*D===B*within+between,"retained orbit identity");A(k*Math.abs(D)<=B*Math.abs(within)+Math.abs(between),"bound");A(B*Math.abs(within)<=2*k*e&&B*Math.abs(within)+Math.abs(between)<=3*k*e,"reverse orbit bound");reverseCells++;maxWithin=Math.max(maxWithin,Math.abs(within));maxD=Math.max(maxD,Math.abs(D));counts++}}
 orbitRows.push({L,m,N,maxWithin,maxBetween,maxD})}}
 // uniform within orbit alone fails: all mass on aaa orbit; correct
 // orbit totals alone fail: concentrate each total at one representative.
 for(let m=2;m<=5;m++){let B=10**m,os=partitions[m-1],c=new Int32Array(B);for(let w of os[0])c[w]=1;let N=os[0].length;
 A(os.every(o=>o.every(w=>o.length*c[w]===o.reduce((s,x)=>s+c[x],0)))&&c.some(v=>B*v!==N),"within-only counterexample");controls++;
 c.fill(0);for(let o of os)c[o[0]]=o.length;A(os.every(o=>o.reduce((s,w)=>s+c[w],0)===o.length)&&c.some(v=>v!==1),"between-only counterexample");controls++}
 const receipt=sourceRun(observed);
 return {movingOrbitCells,transversalProducts:products.length,reverseCells,wordProductChecks,translationChecks,quaternionChartChecks,basis:basis.length,discardedOrbits:bad,finePairs,finePlus,fineMinus,orbitChecks,planePairs,outerPairs,pairedFixed:plus.length,inverseChecks,intertwineChecks,c3FixedSourceLower:711,c3FixedTarget:480,orbitCounts:partitions.map(o=>o.length),orbitCells:counts,controls,sourceCarry:receipt.carries,orbitRows,normalityProved:false};
}
if(typeof module!=="undefined"&&module.exports)module.exports=audit;
if(typeof console!=="undefined"&&typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(audit(require("./check_paper9_decimal_source_carry.js"))));
