// Exact signed source-block audit. Reuse original Chudnovsky moving quotient owner.
// Finite diagnostic only; no normality or kernel acceptance.
function blockAudit(s,m,N){
 const B=10**m;
 const assert=(v,msg)=>{if(!v)throw Error(msg)};
 assert(m>=1&&m<=3&&N>0&&s.length>=N+m-1&&Number.isSafeInteger(4*B*N),"bounded exact audit");
 const delta=(c,n)=>B*c-n;
 const norm=(c,n)=>{let z=(B-c.size)*n;for(const x of c.values())z+=Math.abs(delta(x,n));return z};
 const layers=[];let nodes=Array.from({length:N},(_,i)=>({a:i,b:i+1,c:new Map([[Number(s.slice(i,i+m)),1]]),norm:2*(B-1)}));
 let pairs=0,checks=0,totalCanceled=0;
 while(true){
   let budget=Array(B).fill(0),count=Array(B).fill(0),l1=0;
   let a=0;
   for(const z of nodes){
     assert(z.a===a&&z.b>z.a,"disjoint ordered cover");a=z.b;
     let n=z.b-z.a, mass=0;
     for(let w=0;w<B;w++){let c=z.c.get(w)||0;mass+=c;count[w]+=c;budget[w]+=Math.abs(delta(c,n))}
     assert(mass===n&&z.norm===norm(z.c,n),"retained mass/norm");l1+=z.norm;
   }
   assert(a===N&&budget.reduce((x,y)=>x+y,0)===l1,"layer cover");
   let max=0,maxBudget=0;
   for(let w=0;w<B;w++){let d=Math.abs(delta(count[w],N));assert(d<=budget[w],"block budget");max=Math.max(max,d);maxBudget=Math.max(maxBudget,budget[w]);checks++}
   layers.push({blocks:nodes.length,maxBlock:nodes[0].b-nodes[0].a,l1,maxBudget,maxGap:max});
   if(nodes.length===1)break;
   let next=[];
   for(let j=0;j<nodes.length;j+=2){
     let l=nodes[j],r=nodes[j+1];if(!r){next.push(l);continue;}
     assert(l.b===r.a,"adjacent source intervals");
     const c=new Map(l.c);for(const [w,v] of r.c)c.set(w,(c.get(w)||0)+v);
     let cancellation=0;
     for(const w of c.keys()){
       let x=delta(l.c.get(w)||0,l.b-l.a),y=delta(r.c.get(w)||0,r.b-r.a),z=delta(c.get(w),r.b-l.a);
       assert(x+y===z,"signed coface");let k=Math.abs(x)+Math.abs(y)-Math.abs(z);
       assert(k>=0&&k%2===0,"pair cancellation");cancellation+=k;checks++;
     }
     let newNorm=norm(c,r.b-l.a);
     assert(l.norm+r.norm-newNorm===cancellation,"literal signed cancellation");
     totalCanceled+=cancellation/2;pairs++;next.push({a:l.a,b:r.b,c,norm:newNorm});
   }
   nodes=next;
 }
 const root=nodes[0],direct=new Map();
 for(let i=0;i<N;i++){let w=Number(s.slice(i,i+m));direct.set(w,(direct.get(w)||0)+1)}
 assert(direct.size===root.c.size&&[...direct].every(([w,c])=>root.c.get(w)===c),"direct word readback");
 assert(2*totalCanceled+root.norm===2*(B-1)*N,"total cancellation conservation");
 return {m,N,pairs,checks,totalCanceled,rootL1:root.norm,rootMax:layers.at(-1).maxGap,layers};
}
function periodic(m){
 const a=Array(10*m+1).fill(0),out=[];
 function db(t,p){if(t>m){if(m%p===0)out.push(...a.slice(1,p+1));return;}
 a[t]=a[t-p];db(t+1,p);for(let j=a[t-p]+1;j<10;j++){a[t]=j;db(t+1,t)}}
 db(1,1);return out.join("");
}
function audit(run){
 const rows=[];let source=run((L,digits,moving)=>{
 if(digits!==moving)throw Error("actual moving source mismatch");
 for(let m=1;m<=3;m++)if(L>=m){const row=blockAudit(moving,m,L-m+1);rows.push({L,...row})}
 });
 const cycle=periodic(2),s=cycle.repeat(41),controls=[blockAudit(s,2,4000),blockAudit(s,3,4000),blockAudit("0".repeat(4002),1,4000)];
 if(controls[0].rootL1!==0||controls[1].rootL1===0||controls[2].rootL1!==72000)throw Error("negative controls");
 return {schema:"paper9-signed-source-block-audit-v1",source:{cross:source.cross,carries:source.carries,windows:source.windows},rows,controls,normalityProved:false,kernelChecked:false};
}
if(typeof module!=="undefined" && module.exports)module.exports=audit;
if(typeof require!=="undefined" && require.main===module)console.log(JSON.stringify(audit(require('./check_paper9_decimal_source_carry.js'))));
