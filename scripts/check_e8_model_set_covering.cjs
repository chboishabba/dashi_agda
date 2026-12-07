// Johl Brown / DASHI, ChatGPT-assisted. Classical cut-and-project geometry retained.
function audit(data,receiver){
 const a=receiver(data),{q,sign,eq,dot,mv,P,M,vs,vadd,source}=a,ok=(b,m)=>{if(!b)throw Error(m)},I=Array.from({length:8},(_,i)=>i),zero=q(0),one=q(1),sub=(x,y)=>vadd([x],vs([y],q(-1)))[0],mul=(x,y)=>vs([x],y)[0],add=(x,y)=>vadd([x],[y])[0],div=(x,y)=>mul(x,q(y[0]*y[2],-y[1]*y[2],y[0]*y[0]-5n*y[1]*y[1])),sum=x=>x.reduce(add,zero),pow=(x,n)=>{let r=one;while(n--)r=mul(r,x);return r},veq=(a,b)=>a.every((x,i)=>eq(x,b[i]));
 const eye=I.map(i=>I.map(j=>q(+(i===j)))),mt=a=>I.map(i=>I.map(j=>a[j][i])),mm=(a,b)=>a.map(r=>mt(b).map(t=>dot(r,t))),L=data.originalInflationTwice.map(r=>r.map(v=>q(v,0,2))),S=data.sourceChart.map(r=>r.map(v=>q(v)));
 let B=S;for(let j=0;j<4;j++){B=mm(L,B);ok(B.flat().every(t=>t[1]===0n&&t[2]===1n),"integral inflation basis")}
 function inverse(A){let m=A.map((r,i)=>[...r,...eye[i]]);for(let i of I){let j=m.findIndex((r,j)=>j>=i&&sign(r[i]));ok(j>=0,"matrix inverse");[m[i],m[j]]=[m[j],m[i]];let d=m[i][i];m[i]=m[i].map(x=>div(x,d));for(let k of I)if(k!==i){let t=m[k][i];m[k]=m[k].map((x,j)=>sub(x,mul(t,m[i][j])))}}return m.map(r=>r.slice(8))}
 const invS=inverse(S),invB=inverse(B),U=mm(invS,B),Ui=mm(invB,S);
 ok(U.flat().every(t=>t[1]===0n&&t[2]===1n)&&Ui.flat().every(t=>t[1]===0n&&t[2]===1n),"unimodular lattice basis");
 ok(mm(B,invB).every((r,i)=>veq(r,eye[i]))&&mm(invB,B).every((r,i)=>veq(r,eye[i])),"both inverses");
 const trF=A=>sum(A.flat().map(x=>mul(x,x))),pBound=mul(q(2),trF(mm(P,B))),mBound=mul(q(2),trF(mm(M,B)));
 ok(sign(sub(q(2),mBound))>0&&sign(sub(q(52*52),pBound))>0,"covering bounds");
 const lambda=q(1,-1,2),phi=q(1,1,2);

 ok(eq(mBound,mul(q(320,16,5),pow(lambda,8))),"internal trace");
 ok(eq(pBound,mul(q(320,-16,5),pow(phi,8))),"physical trace");
 function nearest(t){let lo=-1n,hi=1n;while(sign(sub(t,q(lo)))<0)lo*=2n;while(sign(sub(t,q(hi)))>=0)hi*=2n;while(hi-lo>1n){let k=lo+(hi-lo)/2n;if(sign(sub(t,q(k)))>=0)lo=k;else hi=k}return sign(sub(t,q(2n*lo+1n,0,2n)))>=0?hi:lo}
 const fixtures=[];for(let j=0;j<24;j++){
 const scale=j===23?1000000:1+j, p=mv(P,I.map(i=>q(scale*((i*17+j*11)%19-9),((i*13+j*7)%9)-4,3+j%5)));
 const t=mv(invB,p),x=t.map(nearest),e=t.map((v,i)=>sub(q(x[i]),v));
 ok(e.every(v=>sign(sub(q(1,0,2),v))>=0&&sign(add(q(1,0,2),v))>=0),"rounding coordinate");
 const u=mv(B,x.map(v=>q(v))),star=mv(M,u),phys=mv(P,u),err=vadd(phys,vs(p,q(-1)));
 ok(sign(sub(q(2),dot(star,star)))>0&&sign(sub(q(2704),dot(err,err)))>0,"covering distance");
 ok(a.roots.every(r=>sign(sub(q(4),dot(r,star)))>0),"strict original window");
 const c=a.classify(star);ok(c.kind==="interior","receiver consistency");
 fixtures.push({index:j,coefficients:x.map(String),internalNorm:dot(star,star).map(String),physicalErrorNorm:dot(err,err).map(String)});
 }
 return {basisPower:4,internalSquaredBound:mBound.map(String),physicalSquaredBound:pBound.map(String),physicalRadiusDoubled:52,fixtures,strictWindowChecks:24*240,scope:"exact Q(sqrt5) arithmetic; not universal theorem kernel acceptance"};
}
const {receiver}=require('./e8_literal_window_receiver.cjs');const fs=require('node:fs'),path=require('node:path');if(require.main===module)console.log(JSON.stringify(audit(JSON.parse(fs.readFileSync(path.join(__dirname,'../outputs/e8_elser_sloane_window_exact_receipt.json'),'utf8')),receiver),null,2));module.exports={audit};
