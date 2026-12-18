"use strict";
function strict(F,E){
 const C=[[0,1,3],[0,2,4]];for(let a=1;a<9;a++)for(let b=a+1;b<9;b++)for(let c=b+1;c<9;c++)if(!(a===1&&b===2))C.push([a,b,c]);
 const n=9,X=[0,C.findIndex(c=>c.join(",")==="2,4,5")],P=[1,2,5,6,7,8].reduce((v,r)=>v|(1n<<BigInt(r)),0n);
 const endpoint=F.backward(C,n,P,100,[]),g=endpoint.proofs[endpoint.result.id];if(endpoint.result.kind!=="refused")throw Error("strict proof");
 const inv=[{kind:"endpoint",r:g.r,steps:[],pos:g.pos,neg:g.neg,rel:"0",limit:3,state:P.toString(16),endpoint}];
 const z=E.solve(C,n,X,inv,F,{nodes:10000,escape:true,escapeOnly:true,escapeSplit:true,escapeLimit:1});const replay=E.replay(C,n,X,inv,F,z);
 if(z.proof.kind!=="escape-split"||z.status!=="WITNESS")throw Error("strict split: "+JSON.stringify({T:z.T,kind:z.proof.kind,g}));
 const bad=JSON.parse(JSON.stringify(z));bad.proof.domains.pop();let rejected=false;try{E.replay(C,n,X,inv,F,bad)}catch(e){rejected=true;}if(!rejected)throw Error("tamper");
 return {n,columns:C.length,guard:{pos:g.pos,neg:g.neg},domains:z.proof.domains.map(a=>a.length),status:z.status,T:z.T,replay,tamperRejected:rejected};
}
module.exports={strict};
if(require.main===module)console.log(JSON.stringify(strict(require("./check_pnp_bidi_persistent_exchange_20261215.js"),require("./check_pnp_bidi_endpoint_guard_weld_20261215.js"))));
