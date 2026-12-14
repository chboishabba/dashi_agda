'use strict';
// Joint core/slack relaxation, source IDs retained; REFUSED only with certificate.
function shellBound(C,c,slack,cores,K,budget,pin=-1,cap=2000000,prepared=null){
 let work=0,stop=Symbol();const pay=(v=1)=>{if(work+v>cap)throw stop;work+=v};let k=cores.length;if(k>20)throw Error("scope");let all=(1<<k)-1;
 try{let masks=prepared??C.map((_,i)=>{let m=0;for(let j=0;j<k;j++){pay();if(cores[j]&(1n<<BigInt(i)))m|=1<<j}return m});
 let left=K-(pin<0?0:c[pin]),money=budget-(pin<0?0:slack[pin]),start=pin<0?0:masks[pin];if(left<0||money<0)return {status:"EXCLUDED",work};
 let classes=new Map();for(let i=0;i<C.length;i++){pay();if(!masks[i]||(masks[i]&~start)===0||slack[i]>money||c[i]>left||i===pin)continue;if(pin>=0){pay(9);if(C[i].some(r=>C[pin].includes(r)))continue}let m=masks[i]&~start,key=2*m+c[i],s=classes.get(key);if(s===undefined||slack[i]<s)classes.set(key,slack[i])}
 let options=Array.from({length:k},()=>[]);for(let [key,s] of classes){let m=key>>1,z=key&1;for(let j=0;j<k;j++){pay();if(m>>j&1)options[j].push({m,z,s})}}
 let memo=new Map();function dp(m,t){pay();if(m===all)return 0;let key=m*(left+1)+t;if(memo.has(key))return memo.get(key);let missing=all&~m,b=0;while(!(missing>>b&1)){pay();b++}let best=Infinity;for(let q of options[b]){pay();if(q.z<=t){let v=q.s+dp(m|q.m,t-q.z);if(v<best)best=v}}memo.set(key,best);return best}
 let bound=dp(start,left);return {status:bound>money?"EXCLUDED":"LIVE",bound:Number.isFinite(bound)?bound:null,work,classes:classes.size,states:memo.size}
 }catch(e){if(e===stop)return {status:"UNKNOWN",work};throw e}
}
module.exports={shellBound};

function prepareMasks(C,cores,pay=()=>{}){
 return C.map((_,i)=>{let m=0;for(let j=0;j<cores.length;j++){pay();if(cores[j]&(1n<<BigInt(i)))m|=1<<j}return m})
}
module.exports.prepareMasks=prepareMasks;
