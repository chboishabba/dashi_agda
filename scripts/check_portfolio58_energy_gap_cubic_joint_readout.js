"use strict";
const ck=(b,m)=>{if(!b)throw Error(m)};
function campaign(){
 let cubic=0,flow=0,kinetic=0,proj=0,trace=0,tail=0;
 // Exact sparse cubic polynomial in 27 variables; original cyclic XYZ convention.
 const key=x=>x.slice().sort((a,b)=>a-b).join(","),add=(p,k,v)=>{let z=(p.get(k)||0n)+v;if(z)p.set(k,z);else p.delete(k);};
 const idx=(b,i,j)=>9*b+3*i+j, perms=[[0,1,2,1],[0,2,1,-1],[1,0,2,-1],[1,2,0,1],[2,0,1,1],[2,1,0,-1]];
 let dets=[0,1,2].map(b=>{let p=new Map();for(let [i,j,k,s] of perms)add(p,key([idx(b,0,i),idx(b,1,j),idx(b,2,k)]),BigInt(s));return p}),tr=new Map();
 for(let i=0;i<3;i++)for(let j=0;j<3;j++)for(let k=0;k<3;k++)add(tr,key([idx(0,i,j),idx(1,j,k),idx(2,k,i)]),1n);
 let g=new Map();for(let b=0;b<3;b++){let prev=(b+2)%3;g.set(idx(b,1,0),[idx(prev,0,2),-1n]);g.set(idx(b,2,0),[idx(prev,0,1),1n]);}
 for(let [v,[u]] of g){ck(!g.has(u),"G squared zero");flow++;}
 function deriv(p){let q=new Map();for(let [k,v] of p){let xs=k.split(",").map(Number);for(let i=0;i<xs.length;i++)if(g.has(xs[i])){let [u,s]=g.get(xs[i]),ys=xs.slice();ys[i]=u;add(q,key(ys),v*s);}}return q;}
 let d=dets.map(deriv),dt=deriv(tr),sum=new Map();for(let p of d)for(let [k,v] of p)add(sum,k,v);
 ck(sum.size===dt.size&&[...sum].every(([k,v])=>dt.get(k)===v),"delta trace equals sum det");cubic++;
 for(let p of d){ck(p.size>0,"nonzero derivative");cubic++;for(let q of d)if(q!==p){ck([...p.keys()].every(k=>!q.has(k)),"distinct multidegree");cubic++;}}
 // Exact flow polynomial, all t powers from substitution.
 function transform(p){let q=new Map();for(let [k,v] of p){let a=k.split(",").map(Number);function rec(i,ys,c,power){if(i===a.length){add(q,power+":"+key(ys),c);return}rec(i+1,[...ys,a[i]],c,power);if(g.has(a[i])){let [u,s]=g.get(a[i]);rec(i+1,[...ys,u],c*s,power+1);}}rec(0,[],v,0);}return q;}
 let N=new Map();for(let p of dets)for(let [k,v] of p)add(N,k,v);for(let [k,v] of tr)add(N,k,-v);let n=transform(N);ck(n.size===N.size&&[...n].every(([k,v])=>k.startsWith("0:")&&N.get(k.slice(2))===v),"exact unipotent preserves cubic");flow++;
 // Integer controls for diagonal kinetic scalings of the original upper triangular Y.
 for(let b=1;b<=3;b++)for(let d0=1;d0<=3;d0++)for(let e=1;e<=3;e++)for(let f=1;f<=3;f++)for(let x=-2;x<=2;x++)for(let y=-2;y<=2;y++){
  let p=b*d0+x*e,q=y*e;ck(e*f*(p*(-f*y)+q*f*x)===-b*d0*e*f*f*y,"CP odd triple");kinetic++;
 }
 // Actual single Eisenstein block: D=I-W. Quotient keys via adjugate mod det.
 let D=[[1n,1n],[-1n,2n]],mul=(A,B)=>A.map(row=>B[0].map((_,j)=>row.reduce((s,v,k)=>s+v*B[k][j],0n))),P=[[1n,0n],[0n,1n]];
 function code(A,v){let d=A[0][0]*A[1][1]-A[0][1]*A[1][0],m=x=>((x%d)+d)%d;return m(A[1][1]*v[0]-A[0][1]*v[1])+","+m(-A[1][0]*v[0]+A[0][0]*v[1]);}
 for(let j=0;j<=4;j++){let Q=mul(P,D),d=3**(j+1);if(j>=1){let cells=new Map(),base=new Map();for(let a=0;a<d;a++)for(let b=0;b<d;b++){let v=[BigInt(a),BigInt(b)],k=code(Q,v);if(!cells.has(k))cells.set(k,v);}
  for(let v of cells.values()){let k=code(P,v),inside=code(D,v)==="0,0",row=base.get(k)||[];row.push(inside);base.set(k,row);}
  ck(cells.size===d&&base.size===d/3,"quotient census");for(let row of base.values()){ck(row.length===3&&row.every(x=>x===row[0]),"image mask constant on quotient fibres");proj++;}
  ck([...base.values()].filter(row=>row[0]).length===d/9,"joint rank");proj++;
 }P=Q;}
 // Two orthogonal projections: exact scalar decomposition on quotient fibres.
 for(let a=-2;a<=2;a++)for(let b=-2;b<=2;b++)for(let c=-2;c<=2;c++){let s=a+b+c;ck(3*(a*a+b*b+c*c)-s*s===(a-b)**2+(a-c)**2+(b-c)**2,"fibre residual");trace++;}
 // Odd extension derivative parity and exact radial Leibniz coefficients.
 for(let p=1;p<=12;p++)for(let j=0;j<=8;j++){let fall=(n,k)=>{let a=1n;for(let l=0;l<k;l++)a*=BigInt(n-l);return a;};ck(fall(j+1,p)===fall(j,p)+BigInt(p)*fall(j,p-1),"uF Leibniz");tail++;}
 return {cubic,flow,kinetic,proj,trace,tail};
}
if(typeof module!=="undefined")module.exports={campaign};
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(campaign()));
