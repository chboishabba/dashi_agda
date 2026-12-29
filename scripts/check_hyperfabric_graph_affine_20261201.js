// Independent signed digit copy-cycle affine mirror. Not native C++ or kernel acceptance.
function check(){
 const need=(x,m)=>{if(!x)throw Error(m)};
 function digits(n){let d=[];while(n){let a=((n%3)+3)%3;if(a===2)a=-1;d.push(a);n=(n-a)/3}return d}
 function add(a,b,sign=1){let d=[],carry=0;for(let i=0;i<Math.max(a.length,b.length)||carry;i++){let s=carry+(a[i]||0)+sign*(b[i]||0),t=s%3;if(t===2)t=-1;if(t===-2)t=1;carry=(s-t)/3;d.push(t)}while(d.length&&d.at(-1)===0)d.pop();return d}
 function shift(a,d,n){let t=add(a,digits(n),d);return t.at(-1)<0?null:t}
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function step(s){if(s.phase===1)return {phase:0,lanes:s.lanes};if(!s.lanes[0].length)return null;return {phase:1,lanes:[shift(s.lanes[0],-1,1),shift(s.lanes[1],1,1),shift(s.lanes[2],1,1)]}}
 function play(s,n){while(n--){s=step(s);if(!s)return null}return s}
 function translate(s,n){let a=shift(s.lanes[0],-1,n);if(!a)return null;return {phase:0,lanes:[a,shift(s.lanes[1],1,n),shift(s.lanes[2],1,n)]}}
 function certify(s,n){if(!n)return null;let first=play(s,2);if(!first)return null;if(n===1)return first;let last=translate(s,n-1);if(!last)return null;let end=play(last,2),expected=translate(s,n);return end&&expected&&eq(end,expected)?end:null}
 function reopen(s,n,k){if(!certify(s,n)||k>2*n)return null;return play(translate(s,Math.floor(k/2)),k%2)}
 let stats={segments:0,original_microsteps:0,points:0,overrun_refusals:0,zero_refusals:0};
 for(let n=0;n<=255;n++)for(let dst of [0,1,127,255,510]){
   let s={phase:0,lanes:[digits(n),[],digits(dst)]};
   if(!n){need(!certify(s,1),"zero");stats.zero_refusals++;continue}
   let actual=play(s,2*n),fast=certify(s,n);need(actual&&eq(actual,fast),"endpoint");stats.segments++;stats.original_microsteps+=2*n;
   for(let k=0;k<=2*n;k++){need(eq(reopen(s,n,k),play(s,k)),"point");stats.points++}
   need(!certify(s,n+1),"overrun");stats.overrun_refusals++;
 }
 return stats;
}
console.log(JSON.stringify(check(),null,2));
