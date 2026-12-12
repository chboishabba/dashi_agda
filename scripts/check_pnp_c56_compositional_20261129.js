// Section62 C56 explicit line/context verifier; Section56 frozen grammar.
function c56Campaign(K,kernelOnly){
"use strict";
const seq=n=>Array.from({length:n},(_,i)=>i),bit=i=>1n<<BigInt(i-1),ck=(x,m="check")=>{if(!x)throw Error(m)},int=x=>{ck(typeof x==="string"&&/^(0|-?[1-9][0-9]*)$/.test(x),"integer");return BigInt(x)},str=x=>String(x),floor=(a,d)=>a>=0n?a/d:-((-a+d-1n)/d);
function verify(n,F,P,cap=10000000){
let B=new K.Work(cap),stats={lines:0,contexts:0,definitions:0};try{
ck(Number.isSafeInteger(n)&&n>=0&&Array.isArray(F)&&Array.isArray(P.defs)&&P.root,"source");
let N=n+P.defs.length;B.pay(1+N);
function lit(l,max=N){ck(Number.isSafeInteger(l)&&l!==0&&Math.abs(l)<=max,"literal");return [str(bit(Math.abs(l))),Number(l>0)]}
function eq(e){ck(Array.isArray(e)&&e.length===2&&[0,1].includes(e[1]),"equation");B.pay(1+(typeof e[0]==="string"?e[0].length:0));let a=int(e[0]);ck(a>=0n&&!(a>>BigInt(N)),"normal");return [str(a),e[1]]}
let ek=e=>e.join(":");
function clause(C){ck(Array.isArray(C));let D=new Map();for(let e of C){let q=eq(e);D.set(ek(q),q)}return {type:"clause",C:[...D.values()].sort((a,b)=>ek(a).localeCompare(ek(b)))}}
function ordinary(C,max=N){ck(Array.isArray(C));return clause(C.map(l=>lit(l,max)))}
function linear(a,b){ck(Array.isArray(a)&&a.length===N,"dense inequality");let z=a.map(x=>{B.pay(1+(typeof x==="string"?x.length:0));return str(int(x))});B.pay(1+(typeof b==="string"?b.length:0));return {type:"cp",a:z,b:str(int(b))}}
function equal(a,b){return JSON.stringify(a)===JSON.stringify(b)}
let root=F.map(c=>ordinary(c,n));
for(let [i,d] of P.defs.entries()){
let y=n+i+1;stats.definitions++;ck(d&&typeof d==="object");
if(d.kind==="table"){ck(Array.isArray(d.vars)&&d.vars.length<=4&&new Set(d.vars).size===d.vars.length&&d.vars.every(v=>Number.isInteger(v)&&v>=1&&v<=n)&&Array.isArray(d.values)&&d.values.length===2**d.vars.length&&d.values.every(v=>v===0||v===1),"table");for(let [x,b] of d.values.entries())root.push(ordinary([...d.vars.map((v,j)=>x>>j&1?-v:v),b?y:-y]))}
else if(d.kind==="and"){ck(Array.isArray(d.lits),"and");let C=[];for(let l of d.lits){if(typeof l==="boolean")continue;lit(l,n);C.push(l)}if(d.lits.includes(false))C=[false];if(C[0]===false)root.push(ordinary([-y]));else{for(let l of C)root.push(ordinary([-y,l]));root.push(ordinary([y,...C.map(l=>-l)]))}}
else throw Error("definition kind")}
function inconsistent(R){let M=new Map();for(let [s,b0] of R){let a=int(s),b=b0;while(a){B.pay(1+N);let j=a.toString(2).length;if(!M.has(j)){M.set(j,[a,b]);break}let [c,d]=M.get(j);a^=c;b^=d}if(!a&&b)return true}return false}
function neg(C){return C.map(([a,b])=>[a,1-b])}
function lits(C){if(C.type!=="clause")return null;let a=[];for(let [s,b] of C.C){let x=int(s);if(!x||(x&(x-1n)))return null;a.push((b?1:-1)*x.toString(2).length)}return a}
function bridge(C){let l=lits(C);ck(l!==null,"Boolean bridge");let a=seq(N).map(()=>0n),b=-1n;for(let v of l){if(v>0)a[v-1]--;else {a[-v-1]++;b++}}return linear(a.map(str),str(b))}
function contradiction(C){return C.type==="clause"?C.C.length===0:C.a.every(x=>x==="0")&&int(C.b)<0n}
let todo=[{node:P.root,base:root}],seen=new Set();
while(todo.length){
let {node,base}=todo.pop();ck(node&&typeof node==="object"&&!seen.has(node)&&Array.isArray(node.lines),"context");seen.add(node);stats.contexts++;B.pay(1+base.length);let D=base.slice();
function ref(i,t){ck(Number.isSafeInteger(i)&&i>=0&&i<D.length&&(!t||D[i].type===t),"reference");return D[i]}
for(let l of node.lines){
stats.lines++;B.pay(1);let out;
switch(l.rule){
case "taut":out=clause(l.C);ck(inconsistent(neg(out.C)),"tautology");break;
case "weaken":{let A=ref(l.from,"clause");out=clause(l.C);let R=neg(out.C);ck(A.C.every(e=>inconsistent([...R,e])),"weakening");break}
case "resolve":{let A=ref(l.left,"clause"),C=ref(l.right,"clause"),e=eq(l.pivot),k=ek(e),j=ek([e[0],1-e[1]]);ck(A.C.some(x=>ek(x)===k)&&C.C.some(x=>ek(x)===j),"pivot");out=clause([...A.C.filter(x=>ek(x)!==k),...C.C.filter(x=>ek(x)!==j)]);break}
case "rup":{out=ordinary(l.lits);let G=D.map(lits).filter(x=>x!==null),T=[...G,...l.lits.map(v=>[-v])];ck(K.verify(N,T,{rows:[],rup:[[]],tree:{tag:"clause",i:T.length,e:[]}},B),"RUP");break}
case "bool":{ck(Number.isSafeInteger(l.v)&&l.v>=1&&l.v<=N&&(l.side==="upper"||l.side==="lower"),"bound");let a=seq(N).map(i=>i===l.v-1?(l.side==="upper"?"1":"-1"):"0");out=linear(a,l.side==="upper"?"1":"0");break}
case "toCP":out=bridge(ref(l.from,"clause"));break;
case "toClause":{let A=ref(l.from,"cp");out=ordinary(l.lits);ck(equal(A,bridge(out)),"inverse bridge");break}
case "add":{let A=ref(l.left,"cp"),C=ref(l.right,"cp");out=linear(A.a.map((x,i)=>str(int(x)+int(C.a[i]))),str(int(A.b)+int(C.b)));break}
case "scale":{let A=ref(l.from,"cp"),d=int(l.factor);ck(d>0n,"scale");out=linear(A.a.map(x=>str(int(x)*d)),str(int(A.b)*d));break}
case "divide":{let A=ref(l.from,"cp"),d=int(l.divisor);ck(d>0n&&A.a.every(x=>int(x)%d===0n),"division");out=linear(A.a.map(x=>str(int(x)/d)),str(floor(int(A.b),d)));break}
default:throw Error("rule")}
D.push(out)
}
let e=node.end;ck(e&&typeof e==="object","end");
if(e.tag==="conflict")ck(contradiction(ref(e.line)),"not contradiction");
else if(e.tag==="split"){let q=eq(e.eq);ck(q[0]!=="0","zero split");todo.push({node:e.zero,base:[...D,clause([[q[0],0]])]},{node:e.one,base:[...D,clause([[q[0],1]])]})}
else if(e.tag==="unit"){let C=ref(e.line,"clause");ck(C.C.length===1,"unit");todo.push({node:e.child,base:[...D,C]})}
else throw Error("end tag")
}
return {status:"VERIFIED",work:cap-B.left,...stats}
}catch(e){return {status:e instanceof K.Refusal?"UNKNOWN":"REJECTED",reason:String(e.message),work:cap-B.left,...stats}}
}
function builder(base){let lines=[];return {lines,put(l){lines.push(l);return base+lines.length-1},finish(i){return {lines,end:{tag:"conflict",line:i}}}}}
function php(h){let n=h*(h+1),F=[],v=(i,j)=>i*h+j+1;for(let i=0;i<=h;i++)F.push(seq(h).map(j=>v(i,j)));let exclusions=new Map();for(let j=0;j<h;j++)for(let i=0;i<=h;i++)for(let k=i+1;k<=h;k++){exclusions.set([j,i,k].join(),F.length);F.push([-v(i,j),-v(k,j)])}
let B=builder(F.length),row=seq(h+1).map(i=>B.put({rule:"toCP",from:i})),cols=[];
for(let j=0;j<h;j++){let r=B.put({rule:"toCP",from:exclusions.get([j,0,1].join())});for(let k=2;k<=h;k++){r=B.put({rule:"scale",from:r,factor:String(k-1)});for(let i=0;i<k;i++){let t=B.put({rule:"toCP",from:exclusions.get([j,i,k].join())});r=B.put({rule:"add",left:r,right:t})}r=B.put({rule:"divide",from:r,divisor:String(k)})}cols.push(r)}
let A=[...row,...cols].reduce((a,b)=>B.put({rule:"add",left:a,right:b}));return {n,F,P:{defs:[],root:B.finish(A)}}}
if(kernelOnly)return {verify,php};
let S={php:[],cases:0,negative:0,fullBranch:0,definitions:0},test=(n,F,P,yes=true)=>{let q=verify(n,F,P,10000000);ck(q.status===(yes?"VERIFIED":"REJECTED"),"expected "+yes+" got "+JSON.stringify(q));S[yes?"cases":"negative"]++;return q};
for(let h of [2,3,4,8,16]){let {n,F,P}=php(h),q=test(n,F,P);S.php.push({h,n,clauses:F.length,lines:q.lines,work:q.work});let bad=JSON.parse(JSON.stringify(P));bad.root.lines.find(l=>l.rule==="divide").divisor="3";if(h>=3)test(n,F,bad,false)}
// Non-coordinate affine split: x+y=0 versus 1, refute both by weakening source clauses.
let F=[[1,2],[-1,-2],[1,-2],[-1,2]];
// Under x+y=0, opposite literals clause [x, y] reduces to x, [-x,-y] to not x by resolution through a weakening of parity assumption.
function child(b,base=5){let B=builder(base),guard=4;
// derive x or y relationship from guard: b=0 implies x=y; b=1 implies x!=y.
let c=B.put({rule:"weaken",from:guard,C:[["1",1],["2",b?1:0]]});
let d=B.put({rule:"weaken",from:guard,C:[["1",0],["2",b?0:1]]});
let a=B.put({rule:"resolve",left:c,right:b?2:0,pivot:["2",b?1:0]});
let z=B.put({rule:"resolve",left:d,right:b?3:1,pivot:["2",b?0:1]});
let i=B.put({rule:"resolve",left:a,right:z,pivot:["1",1]});return B.finish(i)}
let Q={defs:[],root:{lines:[],end:{tag:"split",eq:["3",0],zero:child(0),one:child(1)}}};test(2,F,Q);let bad=JSON.parse(JSON.stringify(Q));bad.root.end.one.lines[0].from=20;test(2,F,bad,false);
// Explicit CP rounding with negative rhs, both bridge directions, inherited unit context.
let A=builder(2),p=A.put({rule:"toCP",from:0}),s=A.put({rule:"scale",from:p,factor:"2"}),r=A.put({rule:"divide",from:s,divisor:"2"}),u=A.put({rule:"toClause",from:r,lits:[1]});
let c=builder(2+A.lines.length+1),z=c.put({rule:"resolve",left:2+A.lines.length,right:1,pivot:["1",1]});
test(1,[[1],[-1]],{defs:[],root:{lines:A.lines,end:{tag:"unit",line:u,child:c.finish(z)}}});
// Truth-table and flat conjunction extensions both exercised; contradictory original units permit resolution through graph clauses.
for(let defs of [[{kind:"table",vars:[1],values:[0,1]}],[{kind:"and",lits:[1,true]}],[{kind:"and",lits:[1,false]}]]){
let B=builder(2+(defs[0].kind==="and"&&defs[0].lits.includes(false)?1:2)),t=B.put({rule:"taut",C:[["2",0],["2",1]]}),j=B.put({rule:"rup",lits:[]});test(1,[[1],[-1]],{defs,root:B.finish(j)});S.definitions++}
test(1,[[1]],{defs:[{kind:"and",lits:[2]}],root:{lines:[{rule:"rup",lits:[]}],end:{tag:"conflict",line:1}}},false);
test(1,[[1]],{defs:[],root:{lines:[{rule:"weaken",from:0,C:[]}],end:{tag:"conflict",line:1}}},false);
test(1,[[1]],{defs:[],root:{lines:[{rule:"bool",v:1,side:"upper"}],end:{tag:"conflict",line:1}}},false);
// Complete variable split tree for arbitrary small UNSAT truth-table sources.
for(let n=1;n<=5;n++){let F=seq(2**n).map(x=>seq(n).map(i=>x>>i&1?-i-1:i+1));function rec(d,x){let base=F.length+d;if(d===n){let B=builder(base),i=x;for(let v=1;v<=n;v++)i=B.put({rule:"resolve",left:i,right:F.length+v-1,pivot:[str(bit(v)),Number(!(x>>v-1&1))]});return B.finish(i)}return {lines:[],end:{tag:"split",eq:[str(bit(d+1)),0],zero:rec(d+1,x),one:rec(d+1,x|(1<<d))}}}test(n,F,{defs:[],root:rec(0,0)});S.fullBranch++}
ck(verify(1,[[1],[-1]],{defs:[],root:{lines:[{rule:"rup",lits:[]}],end:{tag:"conflict",line:2}}},0).status==="UNKNOWN");
return {status:"PASS",stats:S,scope:"C56 explicit scoped line checker, restricted definitions, parity implication/resolution, CP, exact bridge, RUP using frozen M53; no new inference rule"};
}
if(require.main===module)console.log(JSON.stringify(c56Campaign(require('./check_pnp_mixed_source_certificate_20261129.js')),null,2));
module.exports=c56Campaign(require('./check_pnp_mixed_source_certificate_20261129.js'),true);
