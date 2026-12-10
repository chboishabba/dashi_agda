#!/usr/bin/env node
// Source-pinned infinite-axis first-shell transverse integration.
// Each callback atomically checkpoints a complete representative; no CI.
import {readFileSync,writeFileSync,existsSync,renameSync} from "node:fs";
import {createHash} from "node:crypto";
import {verify} from "./check_ym_actual_grid_axis_cyclic.mjs";

const SOURCE="01c11bcb571ef8eafc67dbe66e641279304fee28";
const SOURCE256="bfd4e182f2b923b9b371454cea36f0b988ddffff8e038eac0f0807136bc36eb3";
const CHECKER="17150c2ebe5647cb3528e9d5b558588ee6179c97";
const VERSION=1;
function assert(x,msg){if(!x)throw Error(msg)}
function blob(b){return createHash("sha1").update("blob "+b.length+"\0").update(b).digest("hex")}
function checkerPin(){assert(blob(readFileSync(new URL("./check_ym_actual_grid_axis_cyclic.mjs",import.meta.url)))===CHECKER,"checker blob mismatch")}
function bounds(M,count,index){return [Math.floor(M**3*index/count),Math.floor(M**3*(index+1)/count)]}
function coverage(M,lo,hi){
 let reps=0,mass=0;
 for(let n=lo;n<hi;n++){let x=Math.floor(n/M**2),y=Math.floor(n/M)%M,z=n%M;let rev=((M-x)%M*M+(M-y)%M)*M+(M-z)%M;if(n<=rev){reps++;mass+=n===rev?1:2}}
 return [reps,mass]
}
function validate(r,complete=false){
 assert(r.version===VERSION&&r.source_blob===SOURCE&&r.source_sha256===SOURCE256&&r.checker_blob===CHECKER&&r.unit==="2^-1074","receipt pin");
 assert(Number.isInteger(r.M)&&r.M>=2&&Number.isInteger(r.depth)&&r.depth>=1&&Number.isInteger(r.count)&&r.count>0&&Number.isInteger(r.index)&&r.index>=0&&r.index<r.count,"receipt metadata");
 let [lo,hi]=bounds(r.M,r.count,r.index);assert(r.lo===lo&&r.hi===hi&&Number.isInteger(r.next)&&lo<=r.next&&r.next<=hi&&(!complete||r.next===hi),"receipt range");
 let [n,w]=coverage(r.M,lo,r.next);assert(r.representatives===n&&r.covered===w,"orbit coverage");
 assert(/^[-]?\d+$/.test(r.sum_units)&&/^\d+$/.test(r.radius_units),"exact units");
 assert(Number.isFinite(r.maxRadius)&&r.maxRadius>=0&&Number.isFinite(r.maxTail)&&r.maxTail>=0,"receipt radii");
 return r
}
function merge(rows){
 assert(rows.length>0,"no receipts");
 let first=validate(rows[0],true),{M,depth,count}=first;assert(rows.length===count,"incomplete shard count");
 let seen=new Set(),sum=0n,rad=0n,reps=0,mass=0,maxRadius=0,maxTail=0;
 for(let r of rows){validate(r,true);assert(r.M===M&&r.depth===depth&&r.count===count&&!seen.has(r.index),"mixed or duplicate shard");seen.add(r.index);sum+=BigInt(r.sum_units);rad+=BigInt(r.radius_units);reps+=r.representatives;mass+=r.covered;maxRadius=Math.max(maxRadius,r.maxRadius);maxTail=Math.max(maxTail,r.maxTail)}
 assert(mass===M**3&&reps===(M**3+(M%2===0?8:1))/2,"complete transverse coverage");
 const den=BigInt(mass)*(1n<<1074n),display=n=>Number(n>>1024n)*2**-50/mass;
 const out={M,depth,reps,mass,center:display(sum),radius:display(rad),sum_units:sum.toString(),radius_units:rad.toString(),denominator:den.toString(),maxRadius,maxTail};
 // Existing full-grid alias bound applies to the subset d_3=0.
 // Winding is added only at the source-pinned M48 scope.
 if(M===48){let q=den*1000000n,l=(sum-rad)*1000000n-3573n*den,u=(sum+rad)*1000000n+3573n*den;Object.assign(out,{winding:"3573/1000000",lower_num:l.toString(),upper_num:u.toString(),interval_den:q.toString(),bracketNegative:u*128n<-25n*q,adjointIncludingDirectPositive:l*128n>-45n*q})}
 return out
}
function init(M,depth,count,index){let [lo,hi]=bounds(M,count,index);return {version:VERSION,source_blob:SOURCE,source_sha256:SOURCE256,checker_blob:CHECKER,M,depth,count,index,lo,hi,next:lo,representatives:0,covered:0,sum_units:"0",radius_units:"0",maxRadius:0,maxTail:0,unit:"2^-1074"}}
function atomic(path,r){writeFileSync(path+".tmp",JSON.stringify(r)+"\n");renameSync(path+".tmp",path)}
function run(source,path,M,depth,count,index,maxRaw){
 checkerPin();assert(M===48&&[depth,count,index,maxRaw].every(Number.isInteger)&&depth>=1&&count>0&&index>=0&&index<count&&maxRaw>=0,"run args (M48 only)");
 const raw=readFileSync(source);assert(blob(raw)===SOURCE&&createHash("sha256").update(raw).digest("hex")===SOURCE256,"source mismatch");
 const base=existsSync(path)?validate(JSON.parse(readFileSync(path,"utf8"))):init(M,depth,count,index);assert(base.M===M&&base.depth===depth&&base.count===count&&base.index===index,"resume metadata");
 atomic(path,base);
 let hi=maxRaw===0?base.hi:Math.min(base.hi,base.next+maxRaw);
 function publish(x){const r={...base,next:x.next,representatives:base.representatives+x.representatives,covered:base.covered+x.covered,sum_units:(BigInt(base.sum_units)+BigInt(x.sum_units)).toString(),radius_units:(BigInt(base.radius_units)+BigInt(x.radius_units)).toString(),maxRadius:Math.max(base.maxRadius,x.maxRadius),maxTail:Math.max(base.maxTail,x.maxTail)};atomic(path,r);return r}
 if(base.next<hi){const r=verify(JSON.parse(raw.toString("utf8")),M,{lo:base.next,hi,depth,progress:publish});publish(r)}
 return validate(JSON.parse(readFileSync(path,"utf8")))
}
function selftest(){
 let n=0;for(let M=2;M<=10;M++)for(let count=1;count<=9;count++){
  const rows=[];for(let i=0;i<count;i++){let r=init(M,4,count,i),[rep,mass]=coverage(M,r.lo,r.hi);r.next=r.hi;r.representatives=rep;r.covered=mass;r.sum_units=(BigInt(mass)*(1n<<1074n)).toString();rows.push(r)}
  let a=merge(rows);assert(a.mass===M**3&&a.center===1&&a.radius===0,"merge comparator");n++;
  if(count>1){try{merge(rows.slice(0,-1));throw Error("accepted incomplete")}catch(e){assert(e.message==="incomplete shard count","missing shard failure")}n++}
 }
 let rows=[init(48,4,1,0)];Object.assign(rows[0],{next:48**3,covered:48**3,representatives:55300,sum_units:(-BigInt(48**3)*(1n<<1074n)*23n/100n).toString()});let a=merge(rows);assert(a.bracketNegative&&a.adjointIncludingDirectPositive,"exact signed comparator");return n+1
}
const args=process.argv.slice(2);
if(args[0]==="selftest"){console.log("PASS",selftest(),"exact coverage/merge/sign assertions")}
else if(args[0]==="run"&&args.length===8){console.log(JSON.stringify(run(args[1],args[2],...args.slice(3).map(Number))))}
else if(args[0]==="merge"&&args.length>1){checkerPin();console.log(JSON.stringify(merge(args.slice(1).map(p=>JSON.parse(readFileSync(p,"utf8"))))))}
else throw Error("usage: run SOURCE RECEIPT M DEPTH COUNT INDEX MAX_RAW | merge RECEIPTS... | selftest");
