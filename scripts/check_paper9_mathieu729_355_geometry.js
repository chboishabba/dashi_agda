// Original owners: MathieuPresentationAction.agda (Leech 1969),
// Base369PointedAppraisalFibreExact, Base369Pointed729CornerCubeBidiExact,
// IITJFineD4S3MixedCharacterExact and its mixed-character audit.
// Set-level weld and concrete action checks, not a pi normality theorem.
function run(){
 const assert=(p,m)=>{if(!p)throw Error(m)};
 const S=[0,5,10,1,9,7,4,2,11,3,8,6],T=[9,5,10,4,3,1,7,6,11,0,2,8];
 const id=Array.from({length:12},(_,i)=>i),key=p=>String.fromCharCode(...p),comp=(p,q)=>q.map(x=>p[x]);
 const G=[id],seen=new Set([key(id)]);
 for(let i=0;i<G.length;i++)for(const gen of [S,T]){
   const p=comp(gen,G[i]),k=key(p);if(!seen.has(k)){seen.add(k);G.push(p);assert(G.length<=95040,"closure")}
 }
 const H=G.filter(p=>p[0]===0&&p[1]===1),J=H.filter(p=>p[2]===2),K=J.filter(p=>p[3]===3);
 const order=p=>{let q=id,n=0;do{q=comp(p,q);n++}while(key(q)!==key(id));return n};
 const hist=xs=>{let h={};for(let p of xs){let o=order(p);h[o]=(h[o]||0)+1}return h};
 assert(G.length===95040&&H.length===720&&J.length===72&&K.length===8,"chain");
 assert(JSON.stringify(hist(K))===JSON.stringify({1:1,2:1,4:6}),"Q8 order census");
 const V=J.filter(p=>order(p)===3||order(p)===1),v1=V[1],v2=V.find(p=>![key(id),key(v1),key(comp(v1,v1))].includes(key(p)));
 const pow=(p,n)=>n===0?id:comp(p,pow(p,n-1));
 const chart=[];for(let a=0;a<3;a++)for(let b=0;b<3;b++)chart.push(comp(pow(v1,a),pow(v2,b))[3]);
 assert(V.length===9&&new Set(chart).size===9,"regular translation chart");
 const vset=new Set(V.map(key));
 for(const v of V)for(const w of V){assert(vset.has(key(comp(v,w)))&&key(comp(v,w))===key(comp(w,v)),"V subgroup")}
 const normal=J.every(p=>V.every(v=>V.some(w=>key(comp(p,v))===key(comp(w,p)))));
 assert(normal,"V normal");
 const add=(x,y)=>3*((Math.floor(x/3)+Math.floor(y/3))%3)+(x%3+y%3)%3;
 const scale=(k,x)=>3*(k*Math.floor(x/3)%3)+(k*(x%3)%3);
 const ix=x=>chart.indexOf(x);
 let affineChecks=0;for(const p of J){
   const t=ix(p[chart[0]]),lin=x=>add(ix(p[chart[x]]),scale(2,t));
   for(let x=0;x<9;x++){
     assert(lin(x)===add(scale(Math.floor(x/3),lin(3)),scale(x%3,lin(1))),"affine matrix");
     affineChecks++;
   }
 }
 // Codec: ordered distinct digit triples -> original (8 x 10 x 9) address.
 const omit=(xs,x)=>xs.filter(v=>v!==x),digits=Array.from({length:10},(_,i)=>i);
 let codec=0,addresses=new Set();
 for(const a of digits)for(const b of omit(digits,a))for(const c of omit(omit(digits,a),b)){
   const nine=omit(digits,a),eight=omit(nine,b),j=nine.indexOf(b),k=eight.indexOf(c);
   assert(nine[j]===b&&eight[k]===c,"decode");addresses.add(90*k+9*a+j);codec++;
 }
 assert(codec===720&&addresses.size===720,"pointed carrier");
 // Action obstruction: the natural D4 eight has five involutions;
 // Q8 has only one. No group isomorphism; even regular fibre actions differ.
 // Character source: same 3x3 site generators as existing donor script.
 const I=Array.from({length:9},(_,i)=>i),R=[6,3,0,7,4,1,8,5,2],F=[2,1,0,5,4,3,8,7,6];
 function cycles(p){let seen=new Set(),cs=[];for(let i=0;i<9;i++)if(!seen.has(i)){let j=i,c=0;do{seen.add(j);j=p[j];c++}while(j!==i);cs.push(c)}return cs}
 let chiI=0,chiT=0,rows=[];
 for(let t=0;t<2;t++)for(let k=0;k<4;k++){
   let p=I;for(let i=0;i<k;i++)p=comp(R,p);if(t)p=comp(p,F);
   let cs=cycles(p),sgn=t?-1:1,ci=sgn*3**cs.length,ct=sgn*3**cs.filter(x=>x%2===0).length;
   chiI+=ci;chiT+=ct;rows.push({k,t,cycles:cs,ci,ct});
 }
 assert(chiI===8*2133&&chiT===-8,"A1 character traces");
 const trivial=(chiI+3*chiT)/48,sign=(chiI-3*chiT)/48,std=2*chiI/48;
 assert(trivial===355&&sign===356&&std===711&&std+9===720&&std+729===1440,"source multiplicities");
 return {closure:G.length,stabilizers:[H.length,J.length,K.length],KOrders:hist(K),V:V.length,chart,normal,affineChecks,codec,distinctAddresses:addresses.size,A1IdentityTrace:chiI/8,A1ReflectionTrace:chiT/8,multiplicities:[trivial,sign,std],rows,normalityProved:false};
}
if(typeof console!=="undefined")console.log(JSON.stringify(run()));
