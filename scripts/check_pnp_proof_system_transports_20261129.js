// Section54 proof transports, no universal time claim.
function transport(K){
"use strict";
const ck=(x,m)=>{if(!x)throw Error(m||"check")},seq=n=>Array.from({length:n},(_,i)=>i),bit=i=>1n<<BigInt(i-1),eq=(a,b)=>2n*a+BigInt(b),lit=l=>eq(bit(Math.abs(l)),Number(l>0)),not=e=>e^1n,can=C=>[...new Set(C)].sort((a,b)=>a<b?-1:a>b?1:0),key=C=>can(C).join(","),norm=c=>[...new Set(c)].sort((a,b)=>a-b);
function inconsistent(R){let B=new Map();for(let e of R){while(e>>1n){let k=(e>>1n).toString(2).length;if(B.has(k))e^=B.get(k);else{B.set(k,e);break}}if(e===1n)return true}return false}
function implies(P,D){let R=D.map(not);if(inconsistent(R))return true;if(!P.length)return false;if(P.length===1)return P[0].every(a=>inconsistent([...R,a]));return P[0].every(a=>P[1].every(b=>inconsistent([...R,a,b])))}
function replayRes(n,F,P){try{let A=F.map(c=>can(c.map(lit))),L=[];for(let p of P){let C=p.c.map(BigInt);if(C.some(a=>a<0n||a>>BigInt(n+1))||key(C)!==C.join(","))return false;if(p.src!==undefined){if(!A[p.src]||key(A[p.src])!==key(C))return false}else if(!Array.isArray(p.from)||p.from.length>2||p.from.some(i=>!Number.isInteger(i)||i<0||i>=L.length)||!implies(p.from.map(i=>L[i]),C))return false;L.push(C)}return L.length>0&&L.at(-1).length===0}catch{return false}}
function compile(n,input,P){ck(K.verify(n,input,P,new K.Work(100000000)),"input proof");let F=input.map(norm),L=[],C=[],S=new Map();
function emit(c,from=[],src){c=can(c);let k=key(c);if(src===undefined&&S.has(k))return S.get(k);if(src!==undefined)ck(key(F[src].map(lit))===k);else ck(implies(from.map(i=>C[i]),c),"semantic step");let i=L.length;L.push(src===undefined?{c:c.map(String),from}:{c:c.map(String),src});C.push(c);S.set(k,i);return i}
let source=F.map((c,i)=>emit(c.map(lit),[],i));const weaken=(i,D)=>emit(D,[i]),infer=(i,j,D)=>emit(D,[i,j]);
function rup(c){let G=c.map(lit),M=new Map();if(inconsistent(G.map(not)))return emit(G);
for(let l of c)M.set(Math.abs(l),[-l,emit([...G,lit(-l)])]);
while(true){let change=false;for(let j=0;j<F.length;j++){let d=F[j];if(d.some(l=>M.get(Math.abs(l))?.[0]===l))continue;let U=d.filter(l=>!M.has(Math.abs(l)));if(U.length>1)continue;let h=weaken(source[j],[...G,...d.map(lit)]),rest=d.slice();for(let l of d)if(M.has(Math.abs(l))){rest=rest.filter(v=>v!==l);h=infer(h,M.get(Math.abs(l))[1],[...G,...rest.map(lit)])}if(!U.length)return h;M.set(Math.abs(U[0]),[U[0],h]);change=true}ck(change,"RUP stalled")}}
for(let c of P.rup){c=norm(c);source.push(rup(c));F.push(c)}
let roots=P.rows.map(r=>{let a=r.ids.reduce((x,i)=>x|bit(i),0n),e=eq(a,r.b);
function rec(j,G,b){if(j===r.ids.length){if(b===r.b)return emit([...G,e]);let i=F.findIndex(c=>key(c.map(lit))===key(G));ck(i>=0,"root source");return weaken(source[i],[...G,e])}
let v=bit(r.ids[j]),l=rec(j+1,[...G,eq(v,1)],b),h=rec(j+1,[...G,eq(v,0)],b^1);return infer(l,h,[...G,e])}return [e,rec(0,[],0)]});
let combos=0;
function go(p,H,G){function comb(mask){let m=BigInt(mask),e=0n,i=emit([...G,0n]);for(let j=0;j<H.length;j++)if(m>>BigInt(j)&1n){e^=H[j][0];i=infer(i,H[j][1],[...G,e]);combos++}return [e,i]}
function reduce(j,drops,E){let h=weaken(source[j],[...G,...F[j].map(lit)]),D=F[j].slice();for(let k=0;k<drops.length;k++){let l=drops[k],[e,i]=comb(E[k]);ck(e===not(lit(l)));D=D.filter(x=>x!==l);h=infer(h,i,[...G,...D.map(lit)])}return h}
if(p.tag==="xor"){let [e,i]=comb(p.mask);ck(e===1n);return weaken(i,G)}
if(p.tag==="clause")return reduce(p.i,F[p.i],p.e);
if(p.tag==="unit"){let l=lit(p.l),i=reduce(p.i,F[p.i].filter(x=>x!==p.l),p.e),g=[...G,not(l)],j=go(p.child,[...H,[l,emit([...g,l])]],g);return infer(i,j,G)}
if(p.tag==="split"){let e=eq(BigInt(p.a),0),g=[...G,not(e)],h=[...G,e],i=go(p.zero,[...H,[e,emit([...g,e])]],g),j=go(p.one,[...H,[not(e),emit([...h,not(e)])]],h);return infer(i,j,G)}
throw Error("Hall excluded")}
let z=go(P.tree,roots,[]);if(z!==L.length-1)L.push({c:[],from:[z]});ck(replayRes(n,input,L),"Res replay");return {lines:L,combos}}

function syntactic(n,F,P){
 let L=[],C=[],map=[];
 function put(c,r){c=can(c);let j=L.length;L.push({c:c.map(String),...r});C.push(c);return j}
 function weak(i,d){ck(implies([C[i]],d));return put(d,{weak:i})}
 for(let p of P){let D=p.c.map(BigInt),j;
 if(p.src!==undefined)j=put(D,{src:p.src});
 else if(!p.from.length){ck(C.length&&inconsistent(D.map(not)));j=weak(0,D)}
 else if(p.from.length===1)j=weak(map[p.from[0]],D);
 else{
 let i=map[p.from[0]],k=map[p.from[1]];
 if(implies([C[i]],D))j=weak(i,D);
 else if(implies([C[k]],D))j=weak(k,D);
 else{let a=C[i].find(a=>implies([C[i]],[...D,a])&&implies([C[k]],[...D,not(a)]));ck(a!==undefined,"binary affine separator");let u=weak(i,[...D,a]),v=weak(k,[...D,not(a)]);j=put(can([...C[u].filter(e=>e!==a),...C[v].filter(e=>e!==not(a))]),{resolve:[u,v,String(a)]});if(key(C[j])!==key(D))j=weak(j,D)}
 }
 map.push(j)
 }
 ck(replaySyntax(n,F,L),"syntactic replay");return L;
}
function replaySyntax(n,F,L){try{let C=[];for(let p of L){let D=p.c.map(BigInt);if(D.some(a=>a<0n||a>>BigInt(n+1))||key(D)!==D.join(","))return false;
 if(p.src!==undefined){if(!F[p.src]||key(F[p.src].map(lit))!==key(D))return false}
 else if(p.weak!==undefined){if(!C[p.weak]||!implies([C[p.weak]],D))return false}
 else if(p.resolve){let [i,j,s]=p.resolve,a=BigInt(s);if(!C[i]||!C[j]||!C[i].includes(a)||!C[j].includes(not(a))||key([...C[i].filter(e=>e!==a),...C[j].filter(e=>e!==not(a))])!==key(D))return false}
 else return false;C.push(D)}return C.length>0&&!C.at(-1).length}catch{return false}}

function CP(n,F){let L=[],A=[],D=new Map(F.map((c,i)=>[norm(c).join(","),i]));
function canon(a){let M=new Map();for(let [i,v] of a)M.set(i,(M.get(i)||0n)+BigInt(v));return [...M].filter(x=>x[1]).sort((a,b)=>a[0]-b[0])}
function put(a,b,rule){a=canon(a);let i=L.length;L.push({a:a.map(([i,v])=>[i,String(v)]),b:String(b),...rule});A.push([a,BigInt(b)]);return i}
function src(c){let i=D.get(norm(c).join(","));ck(i!==undefined,"CP source");return put(c.map(l=>[Math.abs(l),l>0?-1n:1n]),BigInt(c.filter(l=>l<0).length-1),{src:i})}
function bound(i,b){return put([[i,b?1n:-1n]],BigInt(b),{bound:[i,b]})}
function add(i,j){return put([...A[i][0],...A[j][0]],A[i][1]+A[j][1],{add:[i,j]})}
function scale(i,k){k=BigInt(k);ck(k>0n);return put(A[i][0].map(([v,a])=>[v,a*k]),A[i][1]*k,{scale:[i,String(k)]})}
function div(i,k){k=BigInt(k);ck(k>0n&&A[i][0].every(([v,a])=>a%k===0n));let b=A[i][1],q=b/k-(b<0n&&b%k!==0n?1n:0n);return put(A[i][0].map(([v,a])=>[v,a/k]),q,{div:[i,String(k)]})}
function sum(I){ck(I.length);return I.slice(1).reduce(add,I[0])}
function clique(V){if(V.length===1)return bound(V[0],1);let i=src([-V[0],-V[1]]);for(let k=2;k<V.length;k++){let s=sum(V.slice(0,k).map(v=>src([-v,-V[k]])));i=div(add(scale(i,k-1),s),k)}return i}
function pin(z,a,b){let hi=src([-a,-b]),lo=src([a,b]),u=bound(z,1),x=div(add(add(src([-z,-a,b]),hi),u),2),y=div(add(add(src([-z,a,-b]),hi),u),2);return div(add(add(x,y),lo),2)}
function hall(rows,cols,pins){let r=rows.map(c=>{let j=src(c);for(let v of c)if(pins.has(v))j=add(j,pins.get(v));return j});return sum([...r,...cols.map(clique)])}
return {L,A,pin,hall}}
function replayCP(n,F,L){try{let A=[];const can=a=>{let M=new Map();for(let [i,v] of a){if(!Number.isInteger(i)||i<1||i>n)throw Error("variable");M.set(i,(M.get(i)||0n)+v)}return [...M].filter(x=>x[1]).sort((a,b)=>a[0]-b[0])},sig=a=>a.map(([i,v])=>i+":"+v).join(","),floor=(b,k)=>b/k-(b<0n&&b%k!==0n?1n:0n);
for(let p of L){let a,b;if(p.src!==undefined){let c=F[p.src];if(!c)return false;a=can(c.map(l=>[Math.abs(l),l>0?-1n:1n]));b=BigInt(c.filter(l=>l<0).length-1)}
else if(p.bound){let [i,k]=p.bound;if(![0,1].includes(k))return false;a=can([[i,k?1n:-1n]]);b=BigInt(k)}
else if(p.add){let [i,j]=p.add;a=can([...A[i][0],...A[j][0]]);b=A[i][1]+A[j][1]}
else if(p.scale){let [i,s]=p.scale,k=BigInt(s);if(k<=0n)return false;a=can(A[i][0].map(([v,x])=>[v,x*k]));b=A[i][1]*k}
else if(p.div){let [i,s]=p.div,k=BigInt(s);if(k<=0n||A[i][0].some(([v,x])=>x%k))return false;a=can(A[i][0].map(([v,x])=>[v,x/k]));b=floor(A[i][1],k)}
else return false;if(sig(a)!==sig(p.a)||String(b)!==p.b)return false;A.push([a,b])}let [a,b]=A.at(-1);return !a.length&&b<0n}catch{return false}}
let stats={resCases:0,resLines:0,combos:0,skippedHall:0,tamper:0,cp:[],maskedRestriction:0},seed=54;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
function hasHall(p){return p.tag==="hall"||p.tag==="unit"&&hasHall(p.child)||p.tag==="split"&&(hasHall(p.zero)||hasHall(p.one))}
for(let n of [3,5,7])for(let k=0;k<40;k++){let F=seq(5*n).map(()=>{let V=new Set();while(V.size<3)V.add(1+rnd(n));return [...V].map(v=>rnd(2)?v:-v)}),q=K.solve(n,F,10000000);if(q.status!=="EMPTY")continue;if(hasHall(q.receipt.tree)){stats.skippedHall++;continue}let p=compile(n,F,q.receipt);stats.resCases++;stats.resLines+=p.lines.length;stats.syntaxLines=(stats.syntaxLines||0)+syntactic(n,F,p.lines).length;stats.combos+=p.combos;let bad=JSON.parse(JSON.stringify(p.lines));bad.at(-1).c=["2"];ck(!replayRes(n,F,bad));stats.tamper++}
let F=[[1,2],[-1,2],[1,-2],[-1,-2]],q={rows:[],rup:[[2],[-2],[]],tree:{tag:"clause",i:6,e:[]}};{let P=compile(2,F,q);stats.rupLines=P.lines.length;stats.rupSyntax=syntactic(2,F,P.lines).length;}
F=[...K.clauses([1,2],0),...K.clauses([2,3],0),...K.clauses([1,3],1)];q=K.solve(3,F,10000000);{let P=compile(3,F,q.receipt);stats.xorLines=P.lines.length;stats.xorSyntax=syntactic(3,F,P.lines).length;}
F=[[1,2],[-1,2],[1,-2],[-1,-2]];
let leaf=i=>({tag:"clause",i,e:norm(F[i]).map(l=>Math.abs(l)===1?"2":"3")});
let custom={rows:[],rup:[],tree:{tag:"split",a:"3",zero:{tag:"split",a:"1",zero:leaf(0),one:leaf(3)},one:{tag:"split",a:"1",zero:leaf(2),one:leaf(1)}}};{let P=compile(2,F,custom);stats.nonCoordinateLines=P.lines.length;stats.nonCoordinateSyntax=syntactic(2,F,P.lines).length;}
for(let h of [4,8,16,24,40]){let p=h+1,{n,F}=K.php(h,p,true),Q=CP(n,F),pins=new Map();for(let i=0;i<p;i++){let z=p*h+3*i+1;pins.set(z,Q.pin(z,z+1,z+2))}Q.hall(F.slice(0,p),seq(h).map(j=>seq(p).map(i=>i*h+j+1)),pins);ck(replayCP(n,F,Q.L),"CP replay");let bad=Q.L.map(x=>({...x}));bad.at(-1).b="0";ck(!replayCP(n,F,bad));stats.tamper++;
let a=new Map();for(let i=0;i<p;i++){let z=p*h+3*i+1;a.set(z,0);a.set(z+1,0);a.set(z+2,1)}
let R=F.filter(c=>!c.some(l=>a.has(Math.abs(l))&&Boolean(a.get(Math.abs(l)))===(l>0))).map(c=>c.filter(l=>!a.has(Math.abs(l))));ck(JSON.stringify(R)===JSON.stringify(K.php(h,p,false).F),"restriction");stats.maskedRestriction++;
stats.cp.push({h,n,clauses:F.length,lines:Q.L.length,bytes:JSON.stringify(Q.L).length,maxCoeff:String(Q.A.reduce((m,[a])=>a.reduce((m,[i,v])=>{v=v<0n?-v:v;return v>m?v:m},m),0n))})}
return {status:"PASS",stats,scope:"semantic two-premise parity DAG and integer CP; Hall-free fragment only"}
}
if(require.main===module)console.log(JSON.stringify(transport(require('./check_pnp_mixed_source_certificate_20261129.js')),null,2));
module.exports=transport;
