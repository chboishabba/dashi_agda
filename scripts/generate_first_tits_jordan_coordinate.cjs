#!/usr/bin/env node
"use strict";
function generate() {
  // Reify exactly the operations in Ternary27RationalFirstTitsCarrierExact.
  // Check all coordinates independently by sparse polynomial arithmetic
  // over dyadics, with a fixed exact denominator 2^16.
  const D = 65536n, nodes = [], intern = new Map();
  const variables = Array.from({length:54},(_,i)=>`${i<27?"x":"y"}${i%27}`);
  const leaves = variables.map((name,i)=>({name,poly:new Map([[String(i),D]])}));
  const constant = (name, n) => ({name:`con ${name}`,poly:new Map(n===0n?[]:[["",n]])});
  const zero=constant("zeroℚ",0n), one=constant("oneℚ",D), half=constant("R.halfℚ",D/2n);
  function op(a,b,s) {
    const key=`${s}|${a.name}|${b.name}`;
    if(intern.has(key)) return intern.get(key);
    const p=new Map();
    function add(k,v){let z=(p.get(k)||0n)+v;if(z)p.set(k,z);else p.delete(k)}
    if(s===":*"){
      for(const [i,u] of a.poly)for(const [j,v] of b.poly){
        const k=[...i.split(",").filter(Boolean),...j.split(",").filter(Boolean)].map(Number).sort((x,y)=>x-y).join(",");
        if(u*v%D)throw Error("nonexact dyadic division"); add(k,u*v/D);
      }
    } else {
      for(const [i,u] of a.poly)add(i,u);
      for(const [i,u] of b.poly)add(i,s===":+"?u:-u);
    }
    const n={name:`p${nodes.length}`,a,b,s,poly:p};nodes.push(n);intern.set(key,n);return n;
  }
  const plus=(a,b)=>op(a,b,":+"), minus=(a,b)=>op(a,b,":-"), times=(a,b)=>op(a,b,":*");
  const addM=(a,b)=>a.map((x,i)=>plus(x,b[i]));
  const subM=(a,b)=>a.map((x,i)=>minus(x,b[i]));
  const scale=(q,a)=>a.map(x=>times(q,x));
  const id=Array.from({length:9},(_,i)=>i%4===0?one:zero);
  const tr=a=>plus(plus(a[0],a[4]),a[8]);
  const mul=(a,b)=>Array.from({length:9},(_,i)=>{let r=Math.floor(i/3),c=i%3;return plus(plus(times(a[3*r],b[c]),times(a[3*r+1],b[3+c])),times(a[3*r+2],b[6+c]))});
  const bullet=(a,b)=>scale(half,addM(mul(a,b),mul(b,a)));
  const bar=a=>scale(half,subM(scale(tr(a),id),a));
  const cross=(a,b)=>addM(subM(subM(bullet(a,b),scale(times(half,tr(a)),b)),scale(times(half,tr(b)),a)),scale(times(half,minus(times(tr(a),tr(b)),tr(bullet(a,b)))),id));
  function prod(x,y){
    let [a,b,c]=x,[d,e,f]=y;
    return [addM(bullet(a,d),addM(bar(mul(b,f)),bar(mul(e,c)))),
      addM(addM(mul(bar(a),e),mul(bar(d),b)),cross(c,f)),
      addM(addM(mul(f,bar(a)),mul(c,bar(d))),cross(b,e))];
  }
  const split=v=>[v.slice(0,9),v.slice(9,18),v.slice(18,27)];
  const X=split(leaves.slice(0,27)),Y=split(leaves.slice(27));
  const X2=prod(X,X),lhs=prod(prod(X2,Y),X).flat(),rhs=prod(X2,prod(Y,X)).flat();
  const originalNodeCount=nodes.length;

  // Check the exact same cubic/unit/trace/product seam. These are independent
  // polynomial identities, not a substitute for native Agda acceptance.
  const T=x=>tr(x[0]);
  const pair=(x,y)=>plus(plus(tr(mul(x[0],y[0])),tr(mul(x[1],y[2]))),tr(mul(x[2],y[1])));
  const sigma=x=>times(half,minus(times(T(x),T(x)),pair(x,x)));
  const adj=a=>addM(subM(mul(a,a),scale(tr(a),a)),scale(times(half,minus(times(tr(a),tr(a)),tr(mul(a,a)))),id));
  const sharp=x=>[subM(adj(x[0]),mul(x[1],x[2])),subM(adj(x[2]),mul(x[0],x[1])),subM(adj(x[1]),mul(x[2],x[0]))];
  const det=a=>minus(minus(minus(plus(plus(times(times(a[0],a[4]),a[8]),times(times(a[1],a[5]),a[6])),times(times(a[2],a[3]),a[7])),times(times(a[2],a[4]),a[6])),times(times(a[1],a[3]),a[8])),times(times(a[0],a[5]),a[7]));
  const norm=x=>minus(plus(plus(det(x[0]),det(x[1])),det(x[2])),tr(mul(mul(x[0],x[1]),x[2])));
  const equal=(a,b,label)=>{if(a.poly.size!==b.poly.size||[...a.poly].some(([k,v])=>b.poly.get(k)!==v))throw Error("cubic seam "+label)};
  const twice=a=>plus(a,a), thrice=a=>plus(a,twice(a));
  const Xsq=prod(X,X), Xcube=prod(Xsq,X);
  const SX=sharp(X), sig=sigma(X), t=T(X), N=norm(X);
  const zeroM=Array(9).fill(zero), unit=[id,zeroM,zeroM];
  for(let j=0;j<3;j++)for(let i=0;i<9;i++)
    equal(SX[j][i],plus(minus(Xsq[j][i],times(t,X[j][i])),times(sig,unit[j][i])),"sharp "+(9*j+i));
  equal(T(prod(X,Y)),pair(X,Y),"trace product");
  equal(pair(SX,X),thrice(N),"Euler");
  equal(twice(thrice(N)),plus(minus(times(times(t,t),t),thrice(times(t,pair(X,X)))),twice(T(Xcube))),"Newton");
  // Formal directional derivative of N in Y, no finite sampling.
  const derivative=new Map();
  for(const [key,c] of N.poly){const ks=key.split(",").map(Number);
    for(let i=0;i<ks.length;i++){const mon=ks.map((v,j)=>j===i?v+27:v).sort((a,b)=>a-b).join(",");
      const z=(derivative.get(mon)||0n)+c;if(z)derivative.set(mon,z);else derivative.delete(mon);
    }
  }
  equal({poly:derivative},pair(SX,Y),"dN");
  // These additional DAG nodes are verification-only: remove from the
  // emitted source below, preserving the original generated Agda bytes.

  nodes.length=originalNodeCount;
  const stats=[];
  for(let i=0;i<27;i++){
    let l=lhs[i].poly,r=rhs[i].poly;
    if(l.size!==r.size||[...l].some(([k,v])=>r.get(k)!==v))throw Error(`nonzero coordinate ${i}`);
    stats.push(l.size);
  }
  const indices=["00","01","02","10","11","12","20","21","22"];
  const args=["X","Y"].flatMap(x=>[0,1,2].flatMap(b=>indices.map(i=>`(R.m${i} (R.block${b} ${x}))`)));
  const base="DASHI.Mathematics.Algebra.Ternary27RationalFirstTitsJordanCoordinateExact";
  let content=`-- Generated by scripts/generate_first_tits_jordan_coordinate.cjs.
-- Literal carrier coordinate ring proof; no external classification or basis receipt.
-- Source-written: native elaboration and resource acceptance remain to be run.
module ${base} where

open import Agda.Builtin.Equality using (refl)
open import Data.Vec.Base using ([]; _∷_; lookup)
open import Data.Fin.Base using (zero; suc)
open import Data.Rational.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:-_; _:*_; con; _:=_)
open import DASHI.Core.Q using (zeroℚ; oneℚ)
import DASHI.Mathematics.Algebra.Ternary27RationalFirstTitsCarrierExact as R
import DASHI.Mathematics.Algebra.Ternary27RationalFirstTitsLawObligationsExact as Laws
import DASHI.Mathematics.Algebra.Ternary27RationalFirstTitsBasicLawWitnessesExact as Basic

directJordanWitness : Laws.JordanIdentity
directJordanWitness X Y =
  let
    equations = λ ${variables.join(" ")} →
      let
`;
  for(const n of nodes)content+=`        ${n.name} = (${n.a.name}) ${n.s} (${n.b.name})\n`;
  content+=`      in ${lhs.map((x,i)=>`(${x.name} := ${rhs[i].name})`).join(" ∷ ")} ∷ []\n  in Basic.firstTits27Ext\n`;
  for(let b=0;b<3;b++){
    content+="    (Basic.qmatrix3Ext\n";
    for(let j=0;j<9;j++){
      const i=9*b+j, idx="suc (".repeat(i)+"zero"+")".repeat(i);
      content+=`      (solve 54
        (λ ${variables.join(" ")} → lookup (equations ${variables.join(" ")}) (${idx}))
        refl
        ${args.join(" ")}${j===8?"))":" )"}\n`;
    }
  }
  return {content,stats,nodeCount:nodes.length};
}
const result=generate();
const fs=require("node:fs");
const path="DASHI/Mathematics/Algebra/Ternary27RationalFirstTitsJordanCoordinateExact.agda";
if(process.argv.includes("--check")){if(fs.readFileSync(path,"utf8")!==result.content)throw Error("generated source differs");}else fs.writeFileSync(path,result.content);
console.log(JSON.stringify({coordinates:result.stats.length,terms:result.stats.reduce((x,y)=>x+y,0),nodeCount:result.nodeCount,sourceChars:result.content.length,cubicSeamIdentities:31}));
