// Johl Brown / DASHI, ChatGPT-assisted. Independent exact arithmetic; no kernel or runtime claim.
function audit(){
 const ok=(b,m)=>{if(!b)throw Error(m)},gcd=(a,b)=>{a=a<0n?-a:a;while(b)[a,b]=[b,a%b];return a},q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b}const g=gcd(a,b);return[a/g,b/g]},add=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>q(-a[0],a[1]),sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]),eq=(a,b)=>a[0]===b[0]&&a[1]===b[1],zero=q(0),one=q(1),avg=(xs)=>mul(xs.reduce(add,zero),q(1,xs.length)),sq=x=>mul(x,x);
 let fx=[q(2)],fy=[q(-1)],finite=0,tail=0;
 for(let j=1;j<=2;j++){let a=q(1,2**j),b=q(j%2?-1:1,2**j);const xx=fx.flatMap(x=>Array.from({length:81},(_,k)=>add(x,mul(a,q(k%3-1))))),yy=fy.flatMap(y=>Array.from({length:81},(_,k)=>add(y,mul(b,q(k%3-1)))));for(let i=0;i<fx.length;i++){ok(eq(avg(xx.slice(81*i,81*i+81)),fx[i]),"projection x");ok(eq(avg(yy.slice(81*i,81*i+81)),fy[i]),"projection y");finite+=2}
 const ex=avg(xx.map(sq)),ey=avg(yy.map(sq)),ed=avg(xx.map((x,i)=>sq(sub(x,yy[i])))),inner=avg(xx.map((x,i)=>mul(x,yy[i])));ok(eq(mul(q(1,2),sub(add(ex,ey),ed)),inner),"polarization");finite++;fx=xx;fy=yy;}
 let ex=q(4),ey=q(1),cross=q(-2);
 const limX=q(38,9),limY=q(11,9),limCross=q(-32,15); // sum alternating (-1)^j/4^j = -1/5; times 2/3
 for(let n=1;n<=24;n++){let a=q(1,2n**BigInt(n)),b=q(n%2?-1:1,2n**BigInt(n));ex=add(ex,mul(q(2,3),sq(a)));ey=add(ey,mul(q(2,3),sq(b)));cross=add(cross,mul(q(2,3),mul(a,b)));let t=q(2,9n*(4n**BigInt(n)));ok(eq(sub(limX,ex),t)&&eq(sub(limY,ey),t),"exact tail");let er=q(n%2?2:-2,15n*(4n**BigInt(n)));ok(eq(sub(limCross,cross),er),"alternating inner tail");tail+=3}
 const bits=x=>{const a=new ArrayBuffer(8);new DataView(a).setFloat64(0,x);return new DataView(a).getBigUint64(0)};
 let masks=0,stale=0;for(let m=0;m<16;m++)for(let n=0;n<16;n++){
 const x=Array(384).fill(0),w=Array(384).fill(0),y=x.slice(),v=w.slice();
 for(let p=0;p<4;p++){if(m&(1<<p))y[2*p]=-0;if(n&(1<<p))v[376+2*p]=p+1}
 let actual=0,dx=false,dw=false;for(let i=0;i<x.length;i++){const a=bits(x[i])!==bits(y[i]),b=bits(w[i])!==bits(v[i]);dx||=a;dw||=b;if(a||b)actual|=1<<((i%8)>>1)}
 ok(actual===(m|n)&&dx===(m!==0)&&dw===(n!==0),"bit dirty mask");masks++;for(const [ds,dc] of [[false,false],[false,true],[true,false],[true,true]]){ok(((!dx||ds)&&(!dw||dc))===((!m||ds)&&(!n||dc)),"counter gate");stale++}
 }
 return {finite81ChildComparisons:finite,analyticTailComparisons:tail,bitMaskComparisons:masks,generationComparisons:stale,scope:"independent exact arithmetic; no Agda, Lean, Rust or physical execution"};
}
console.log(JSON.stringify(audit(),null,2));
