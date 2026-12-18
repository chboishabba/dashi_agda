// Johl Brown / DASHI. Exact integer generator, untrusted search, kernel proof terms.
function generate(){
 const S=10n**12n,P=10n**20n,abs=x=>x<0n?-x:x;
 const gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a||1n};
 const F=(n,d=1n)=>{const g=gcd(n,d);return[n/g,d/g]};
 const fa=(a,b)=>F(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),fm=(a,b)=>F(a[0]*b[0],a[1]*b[1]),fs=(a,b)=>fa(a,[-b[0],b[1]]);
 const floor=(n,d)=>{if(d<=0n)throw Error("denominator");return n/d-(n<0n&&n%d!==0n?1n:0n)},ceil=(n,d)=>-floor(-n,d);
 const min=a=>a.reduce((x,y)=>x<y?x:y),max=a=>a.reduce((x,y)=>x>y?x:y);
 function val(s){s=String(s);let neg=s[0]==="-";if(neg)s=s.slice(1);let[a,b=""]=s.split(".");if(b.length>12)throw Error(s);return (neg?-1n:1n)*BigInt((a||"0")+b.padEnd(12,"0"))}
 function dec(n,k=12){const neg=n<0n;n=abs(n);const s=n.toString().padStart(k+1,"0");return(neg?"-":"")+(s.slice(0,-k)+"."+s.slice(-k)).replace(/0+$/,"").replace(/\.$/,"")}
 const lit=(n,k=12)=>"("+dec(n,k)+")",rl=n=>"("+dec(n)+" : ℝ)";
 const add=(a,b)=>[a[0]+b[0],a[1]+b[1]],sub=(a,b)=>[a[0]-b[1],a[1]-b[0]];
 const mul=(a,b)=>{const z=a.flatMap(x=>b.map(y=>x*y));return[floor(min(z),S),ceil(max(z),S)]};
 const inv=a=>{if(a[0]<=0n)throw Error("denominator domain");return[floor(S*S,a[1]),ceil(S*S,a[0])]};
 const points=new Map();
 function expPoint(x){const key=String(x);if(points.has(key))return points.get(key);
   if(abs(x)>32n*S)throw Error("exp domain");
   const z=F(x,32n*S);let sum=F(1n),term=F(1n),fact=1n;
   for(let j=1;j<16;j++){fact*=BigInt(j);term=fm(term,F(z[0],z[1]*BigInt(j)));sum=fa(sum,term)}
   fact*=16n;
   const err=F(abs(z[0])**16n*17n,z[1]**16n*fact*16n);
   const a=fs(sum,err),b=fa(sum,err),p=floor(a[0]*P,a[1]),q=ceil(b[0]*P,b[1]);
   if(p<0n)throw Error("negative exp lower");
   const o={x,p,q,lo:floor(p**32n*S,P**32n),hi:ceil(q**32n*S,P**32n),name:"expPoint"+points.size};
   points.set(key,o);return o;
 }
 function logBox(a){if(a[0]<=0n)throw Error("log domain");
   // Floating point proposes endpoints only; exact integer checks authorize them.
   let l=BigInt(Math.floor(Math.log(Number(a[0])/Number(S))*Number(S)))-100n,u=BigInt(Math.ceil(Math.log(Number(a[1])/Number(S))*Number(S)))+100n;
   let i=0;while(expPoint(l).hi>a[0]){l-=100n;if(++i>100)throw Error("lower log")}
   i=0;while(expPoint(u).lo<a[1]){u+=100n;if(++i>100)throw Error("upper log")}
   return[l,u];
 }
 const C=s=>({op:"c",n:val(s)}),V={op:"v"},PI={op:"pi"},B={op:"b"};
 const bin=op=>(a,b)=>({op,a,b}),A=bin("add"),D=bin("sub"),M=bin("mul"),Q=bin("div");
 const SQ=a=>({op:"sq",a}),LOG=a=>({op:"log",a}),EXP=a=>({op:"exp",a});
 const one=C(1),K=q=>D(q,LOG(M(C(2),PI))),H=L=>A(EXP(M(C(".577"),L)),C("9.509")),AA=C(100000),lA=LOG(AA),k=K(one);
 const mass=(q,w)=>A(A(K(q),LOG(A(w,C("1.5")))),Q(C(2),D(w,C(".5"))));
 const primitive=(q,w)=>A(D(A(M(K(q),LOG(w)),Q(SQ(LOG(w)),C(2))),Q(C("1.5"),w)),M(C(4),LOG(D(C(2),Q(C(1),w)))));
 const target=(L,q)=>A(A(A(Q(SQ(L),M(C(6),PI)),M(D(M(C(".184"),q),C(".337")),L)),M(C("1.693"),q)),C("11.946"));
 const main=(q,u)=>D(A(A(Q(SQ(u),C(2)),M(K(q),u)),K(q)),C(1)),mainA=q=>A(Q(SQ(lA),C(2)),M(D(K(q),C(1)),lA));
 const err=q=>M(M(C(3),C(".022")),A(M(C(".54"),A(A(K(q),lA),C(2))),C("2.1")));
 const low=(q,u)=>A(A(M(C(".402"),mass(q,B)),Q(D(primitive(q,u),primitive(q,B)),PI)),M(C(".5"),mass(q,u)));
 const high=(q,u)=>A(A(A(M(C(".402"),mass(q,B)),Q(D(primitive(q,AA),primitive(q,B)),PI)),Q(D(main(q,LOG(u)),mainA(q)),PI)),err(q));
 const sl=L=>D(D(D(A(M(C(".184"),L),C("1.693")),C(".402")),Q(D(LOG(H(L)),LOG(B)),PI)),C(".5"));
 const sh=L=>D(D(D(A(M(C(".184"),L),C("1.693")),C(".402")),Q(A(D(LOG(H(L)),LOG(B)),C(1)),PI)),M(M(C(3),C(".022")),C(".54")));
 const base=A(D(A(M(C(".402"),mass(one,B)),Q(D(primitive(one,AA),primitive(one,B)),PI)),Q(mainA(one),PI)),err(one));
 const u0=A(M(C(".577"),C(32)),C(".001"));
 const z0=D(D(target(C(32),one),base),Q(main(one,u0),PI)),z1=D(A(Q(M(C(2),C(32)),M(C(6),PI)),D(C(".184"),C(".337"))),Q(M(C(".577"),A(u0,k)),PI)),z2=D(Q(C(1),M(C(6),PI)),Q(SQ(C(".577")),M(C(2),PI)));
 function expr(n){if(n.op==="c")return rl(n.n);if(n.op==="v")return"L";if(n.op==="pi")return"Real.pi";if(n.op==="b")return"b";if(n.op==="sq")return"("+expr(n.a)+")^2";if(n.op==="log"||n.op==="exp")return"Real."+n.op+" ("+expr(n.a)+")";return"("+expr(n.a)+({add:" + ",sub:" - ",mul:" * ",div:" / "}[n.op])+expr(n.b)+")"}
 function evalBox(n,range,emit=false){const lines=[],memo=new Map();let i=0;
   function E(n){const key=expr(n);if(memo.has(key))return memo.get(key);let v,call;
     if(n.op==="c"){v=[n.n,n.n];call="ib_point "+key}
     else if(n.op==="v"){v=range;call="hL"}
     else if(n.op==="pi"){v=[val("3.141592653589"),val("3.141592653590")];call="ib_pi"}
     else if(n.op==="b"){v=[val(".65"),val(".65")];call="(show IB b 0.65 0.65 from by norm_num [IB,b])"}
     else {const a=E(n.a),b=n.b?E(n.b):null;
       const f=(name,v,args,count)=>name+" (l:="+lit(v[0])+") (u:="+lit(v[1])+") "+args+" "+"(by norm_num) ".repeat(count);
       switch(n.op){
         case "add":v=add(a.v,b.v);call=f("ib_add",v,a.h+" "+b.h,2);break;
         case "sub":v=sub(a.v,b.v);call=f("ib_sub",v,a.h+" "+b.h,2);break;
         case "mul":v=mul(a.v,b.v);call=f("ib_mul",v,a.h+" "+b.h,8);break;
         case "div":{const iv=inv(b.v);v=mul(a.v,iv);call=f("ib_div",v,"(i:="+lit(iv[0])+") (j:="+lit(iv[1])+") "+a.h+" "+b.h,11);break}
         case "sq":v=mul(a.v,a.v);call=f("ib_sq_any",v,a.h,8);break;
         case "exp":{const p=expPoint(a.v[0]),q=expPoint(a.v[1]);v=[p.lo,q.hi];call=f("ib_exp",v,a.h+" "+p.name+".1 "+q.name+".2",0);break}
         case "log":{v=logBox(a.v);const p=expPoint(v[0]),q=expPoint(v[1]);call=f("ib_log",v,a.h+" (by norm_num) ("+p.name+".2.trans (by norm_num)) ((show "+rl(a.v[1])+" ≤ "+rl(q.lo)+" from by norm_num).trans "+q.name+".1)",0);break}
         default:throw Error(n.op)
       }
     }
     const h="h"+i++;if(emit)lines.push("  have "+h+" := "+call.trim());const res={h,v};memo.set(key,res);return res
   }
   const r=E(n);return{lines,r}
 }
 const defs="lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase";
 function close(v,actual,strict){return`  have hm : IB (${actual}) ${lit(v.r.v[0])} ${lit(v.r.v[1])} := by
    convert ${v.r.h} using 1 <;> simp only [${defs}] <;> ring
  ${strict?"exact sub_pos.mp ":"exact " }((show 0<${rl(v.r.v[0])} from by norm_num).trans_le hm.1)
`}
 const L0=val(".69314718"),groups=[],cells=[];let depthMax=0,minMargin=null;
 for(const [label,left,right,budget] of [["low",L0,val(20),low],["high",val(19),val(32),high]]){
   const tree=D(target(V,one),budget(one,H(V))),leaves=[],actual=label==="low"?"narrowLowBudget":"narrowHighBudget";
   function split(l,r,depth){const e=evalBox(tree,[l,r]);if(e.r.v[0]>0n){
     const name=label+"Cell"+leaves.length;leaves.push({l,r,name});const v=evalBox(tree,[l,r],true);
     if(v.r.v[0]<=0n)throw Error("emission");
     minMargin=minMargin===null?v.r.v[0]:min([minMargin,v.r.v[0]]);depthMax=Math.max(depthMax,depth);
     cells.push(`private theorem ${name} {L : ℝ} (hl : ${lit(l)}≤L) (hu : L≤${lit(r)}) :
    ${actual} 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L ${lit(l)} ${lit(r)} := ⟨hl,hu⟩
${v.lines.join("\n")}
${close(v,`lemma30Target L 1-${actual} 1 (epCutoff L)`,true)}`);
     return{leaf:name}
   }
   if(depth>=16||r-l<=1n)throw Error("failed compact "+label+" "+dec(l)+" "+dec(r));
   const m=(l+r)/2n;return{m,l:split(l,m,depth+1),r:split(m,r,depth+1)}
   }
   const t=split(left,right,0);
   if(leaves[0].l!==left||leaves.at(-1).r!==right||leaves.some((a,i)=>i>0&&leaves[i-1].r!==a.l))throw Error("coverage gap");
   function cover(t,ind,hl,hu,idx){if(t.leaf)return ind+"exact "+t.leaf+" "+hl+" "+hu;const h="hs"+idx.n++;return ind+"by_cases "+h+" : L≤"+lit(t.m)+"\n"+ind+"·\n"+cover(t.l,ind+"  ",hl,h,idx)+"\n"+ind+"·\n"+cover(t.r,ind+"  ","(le_of_lt (lt_of_not_ge "+h+"))",hu,idx)}
   groups.push({label,count:leaves.length,proof:`private theorem ${label}Compact {L : ℝ} (hl : ${lit(left)}≤L) (hu : L≤${lit(right)}) :
    ${actual} 1 (epCutoff L)<lemma30Target L 1 := by
${cover(t,"  ","hl","hu",{n:0})}
`});
 }
 const specs=[["lowSlopeBase",sl(C(".69314718")),"lowSlope 0.69314718"],["highSlopeBase",sh(C(19)),"highSlope 19"],["cutoff19",D(C(100000),H(C(19))),"100000-epCutoff 19"],["cutoff20",D(H(C(20)),C(100000)),"epCutoff 20-100000"],["tailExp",D(EXP(M(C(".577"),C(32))),C(9509)),"Real.exp (0.577*32)-9509"],["log2pi_lt2",D(C(2),LOG(M(C(2),PI))),"2-Real.log (2*Real.pi)"],["tailZ0",z0,"tailC0"],["tailZ1",z1,"tailC1"],["tailZ2",z2,"tailC2"]];
 const pointMargins={},pointProofs=[];
 for(const [name,tree,actual] of specs){const v=evalBox(tree,null,true);if(v.r.v[0]<=0n)throw Error("point margin "+name+" "+dec(v.r.v[0]));pointMargins[name]=dec(v.r.v[0]);pointProofs.push(`private theorem ${name} : 0<${actual} := by
${v.lines.join("\n")}
${close(v,actual,false)}`)}
 const bodies=[...cells,...groups.map(g=>g.proof),...pointProofs].join("\n"),used=new Set(bodies.match(/expPoint\d+/g)||[]);
 const expProofs=[...points.values()].filter(p=>used.has(p.name)).map(p=>`private theorem ${p.name} : IB (Real.exp ${lit(p.x)}) ${lit(p.lo)} ${lit(p.hi)} := by
  apply exp_point32 (p:=${lit(p.p,20)}) (q:=${lit(p.q,20)})
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]
`).join("\n");
 const header=`import GRHEPNarrowSpectralExact
import GRHEPScalarIntervalExact

/-! Johl Brown / DASHI. Original EP Lemma30 directed scalar cells,
on the actual narrowLowBudget/narrowHighBudget. Exact integer search,
pinned Mathlib Taylor remainder and ordinary norm_num proof premises.
No floating oracle, native_decide or extra analytic hypothesis.
Ernvall-Hytönen–Palojärvi and Mathlib attribution retained.
Source-written, unelaborated. -/
noncomputable section
namespace Dashi.GRHEPNarrowHeightScalarExact
open Dashi.GRHEPNarrowSpectralExact Dashi.GRHEPNarrowCutoffExact
open Dashi.GRHEPScalarIntervalExact
open Complex Zeta23 Zeta23.ThmE Dashi.GRHEPBoundedHeightExact
open Dashi.GRHEPDivisorFiberExact
set_option maxHeartbeats 4000000

def epCutoff (L : ℝ) := Real.exp (0.577*L)+9.509
def lemma30Target (L Q : ℝ) :=
  L^2/(6*Real.pi)+(0.184*Q-0.337)*L+1.693*Q+11.946
def lowSlope (L : ℝ) :=
  0.184*L+1.693-0.402-(Real.log (epCutoff L)-Real.log b)/Real.pi-0.5
def highSlope (L : ℝ) :=
  0.184*L+1.693-0.402-(Real.log (epCutoff L)-Real.log b+1)/Real.pi-3*0.022*0.54
private def tailBase : ℝ :=
  0.402*realWidthBudget 1 b+
  (realWidthPrimitive 1 100000-realWidthPrimitive 1 b)/Real.pi-
  ((Real.log 100000)^2/2+(1-Real.log (2*Real.pi)-1)*Real.log 100000)/Real.pi+
  3*0.022*(0.54*(1-Real.log (2*Real.pi)+Real.log 100000+2)+2.1)
private def tailC0 : ℝ :=
  lemma30Target 32 1-tailBase-
    ((0.577*32+0.001)^2/2+(1-Real.log (2*Real.pi))*(0.577*32+0.001)+
      (1-Real.log (2*Real.pi))-1)/Real.pi
private def tailC1 : ℝ :=
  2*32/(6*Real.pi)+(0.184-0.337)-
    0.577*(0.577*32+0.001+(1-Real.log (2*Real.pi)))/Real.pi
private def tailC2 : ℝ := 1/(6*Real.pi)-0.577^2/(2*Real.pi)
`;
 const footer=`
private theorem epCutoff_pos (L : ℝ) : 0<epCutoff L := by
  unfold epCutoff
  positivity

private theorem epCutoff_mono : Monotone epCutoff := by
  intro a b h
  unfold epCutoff
  exact add_le_add_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (by norm_num))) _

private theorem logCutoff_increment {L M : ℝ} (h : M≤L) :
    Real.log (epCutoff L)≤Real.log (epCutoff M)+0.577*(L-M) := by
  have he : 1≤Real.exp (0.577*(L-M)) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonneg (by norm_num) (sub_nonneg.mpr h))
  have hpay := mul_le_mul_of_nonneg_left he (show (0:ℝ)≤9.509 by norm_num)
  have H : epCutoff L≤epCutoff M*Real.exp (0.577*(L-M)) := by
    unfold epCutoff
    have hr : Real.exp (0.577*L)=
        Real.exp (0.577*M)*Real.exp (0.577*(L-M)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hr]
    nlinarith
  have hh := Real.log_le_log (epCutoff_pos L) H
  rwa [Real.log_mul (epCutoff_pos M).ne' (Real.exp_pos _).ne',Real.log_exp] at hh

private theorem slopeIncrement {L M : ℝ} (h : M≤L) :
    (Real.log (epCutoff L)-Real.log (epCutoff M))/Real.pi≤0.184*(L-M) := by
  have hc : (0.577:ℝ)/Real.pi≤0.184 :=
    (div_le_iff₀ Real.pi_pos).2 (by linarith [Real.pi_gt_d2])
  calc
    _ ≤ (0.577*(L-M))/Real.pi :=
      div_le_div_of_nonneg_right (by linarith [logCutoff_increment h]) Real.pi_pos.le
    _ = (0.577/Real.pi)*(L-M) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr h)

private theorem lowSlope_mono : Monotone lowSlope := by
  intro a b hab
  have h := slopeIncrement hab
  unfold lowSlope
  ring_nf at h ⊢
  linarith

private theorem highSlope_mono : Monotone highSlope := by
  intro a b hab
  have h := slopeIncrement hab
  unfold highSlope
  ring_nf at h ⊢
  linarith

private theorem low_affine (L Q : ℝ) :
    lemma30Target L Q-narrowLowBudget Q (epCutoff L) =
    lemma30Target L 1-narrowLowBudget 1 (epCutoff L)+(Q-1)*lowSlope L := by
  unfold lemma30Target narrowLowBudget realWidthBudget realWidthPrimitive lowSlope
  ring

private theorem high_affine (L Q : ℝ) :
    lemma30Target L Q-narrowHighBudget Q (epCutoff L) =
    lemma30Target L 1-narrowHighBudget 1 (epCutoff L)+(Q-1)*highSlope L := by
  unfold lemma30Target narrowHighBudget realWidthBudget realWidthPrimitive highSlope
  ring

private theorem tail_log_bounds {L : ℝ} (hL : 32≤L) :
    0.577*L≤Real.log (epCutoff L) ∧ Real.log (epCutoff L)≤0.577*L+0.001 := by
  have hE : 9509<Real.exp (0.577*L) :=
    (sub_pos.mp tailExp).trans_le (Real.exp_le_exp.mpr (by linarith))
  have hE0 := Real.exp_pos (0.577*L)
  have hratio : 9.509/Real.exp (0.577*L)≤0.001 :=
    (div_le_iff₀ hE0).2 (by linarith)
  have hlow := Real.log_le_log hE0
    (show Real.exp (0.577*L)≤epCutoff L by unfold epCutoff; linarith)
  rw [Real.log_exp] at hlow
  refine ⟨hlow,?_⟩
  have hfact : epCutoff L=Real.exp (0.577*L)*(1+9.509/Real.exp (0.577*L)) := by
    unfold epCutoff
    field_simp [hE0.ne'] <;> ring
  rw [hfact,Real.log_mul hE0.ne' (by positivity),Real.log_exp]
  have hh := Real.log_one_add_le_self (x:=9.509/Real.exp (0.577*L)) (by positivity)
  linarith

private theorem highTail {L : ℝ} (hL : 32≤L) :
    narrowHighBudget 1 (epCutoff L)<lemma30Target L 1 := by
  let u := Real.log (epCutoff L)
  let v := 0.577*L+0.001
  let K := 1-Real.log (2*Real.pi)
  obtain ⟨hl,hu⟩ := tail_log_bounds hL
  have hplus : 0≤v+u+2*K := by
    have hD := log2pi_lt2
    dsimp [u,v,K]
    linarith
  have hquad : u^2/2+K*u+K-1≤v^2/2+K*v+K-1 := by
    have hnon : 0≤v-u := sub_nonneg.mpr hu
    nlinarith [mul_nonneg hnon hplus]
  have hb : narrowHighBudget 1 (epCutoff L)=
      tailBase+(u^2/2+K*u+K-1)/Real.pi := by
    unfold narrowHighBudget tailBase
    dsimp [u,K]
    ring
  have hupper : narrowHighBudget 1 (epCutoff L)≤
      tailBase+(v^2/2+K*v+K-1)/Real.pi := by
    rw [hb]
    exact add_le_add_left (div_le_div_of_nonneg_right hquad Real.pi_pos.le) _
  have he : lemma30Target L 1-
      (tailBase+(v^2/2+K*v+K-1)/Real.pi)=
      tailC0+tailC1*(L-32)+tailC2*(L-32)^2 := by
    unfold lemma30Target tailC0 tailC1 tailC2
    dsimp [v,K]
    ring
  have hpos : 0<tailC0+tailC1*(L-32)+tailC2*(L-32)^2 :=
    add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg tailZ0 (mul_nonneg tailZ1.le (sub_nonneg.mpr hL)))
      (mul_nonneg tailZ2.le (sq_nonneg _))
  linarith

theorem lemma30_scalar {L Q : ℝ} (hL : Real.log 2≤L) (hQ : 1≤Q) :
    (if epCutoff L≤100000 then narrowLowBudget Q (epCutoff L)
      else narrowHighBudget Q (epCutoff L)) < lemma30Target L Q := by
  have hl0 : (0.69314718:ℝ)≤L := by linarith [Real.log_two_gt_d9]
  have hQ0 : 0≤Q-1 := sub_nonneg.mpr hQ
  by_cases h : epCutoff L≤100000
  · rw [if_pos h]
    have h20 : L≤20 := by
      by_contra! hc
      have hm := epCutoff_mono hc.le
      linarith [cutoff20]
    have hbase := lowCompact hl0 h20
    have hs : 0≤lowSlope L := lowSlopeBase.le.trans (lowSlope_mono hl0)
    have ha := low_affine L Q
    linarith [mul_nonneg hQ0 hs]
  · rw [if_neg h]
    have h19 : 19≤L := by
      by_contra! hc
      have hm := epCutoff_mono hc.le
      have hh : epCutoff L≤100000 := by linarith [cutoff19]
      exact h hh
    have hbase : narrowHighBudget 1 (epCutoff L)<lemma30Target L 1 := by
      by_cases h32 : L≤32
      · exact highCompact h19 h32
      · exact highTail (le_of_lt (lt_of_not_ge h32))
    have hs : 0≤highSlope L := highSlopeBase.le.trans (highSlope_mono h19)
    have ha := high_affine L Q
    linarith [mul_nonneg hQ0 hs]

-- Original actual finite sum, original strict coefficient, no
-- supplied numerical certificate or additional analytical hypothesis.
theorem actual_lemma30 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 3≤q) (hp : χ.IsPrimitive)
    (hGRH : ∀ r, IsNontrivialZeroL χ r → r.re=1/2)
    {x : ℝ} (hx : 2≤x) :
    ‖∑ r ∈ closedHeightZeros (LZeros (LSeam_of (show 1<q by omega) hp))
        (epCutoff (Real.log x)),
      (zeroMultL χ r:ℂ)*((x:ℂ)^r/r)‖ <
      Real.sqrt x*lemma30Target (Real.log x) (Real.log (q:ℝ)) := by
  have hx0 : 0<x := by linarith
  have hqR : (3:ℝ)≤q := by exact_mod_cast hq
  have hQ : 1≤Real.log (q:ℝ) := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<3) hqR
    linarith [Real.log_three_gt_d9]
  have hU : b≤epCutoff (Real.log x) := by
    unfold epCutoff b
    linarith [Real.exp_pos (0.577*Real.log x)]
  have H := actual_narrow_height_budget χ (show 1<q by omega) hp hGRH hx0 hU
  have Hs := lemma30_scalar (Real.log_le_log (by norm_num : (0:ℝ)<2) hx) hQ
  exact H.trans_lt (mul_lt_mul_of_pos_left Hs (Real.sqrt_pos.2 hx0))

#print axioms lemma30_scalar
#print axioms actual_lemma30
end Dashi.GRHEPNarrowHeightScalarExact
`;
 const content=header+"\n"+expProofs+"\n"+bodies+"\n"+footer;
 return{content,stats:{low:groups[0].count,high:groups[1].count,maxDepth:depthMax,minMargin:dec(minMargin),pointMargins,expPoints:used.size,bytes:content.length}}
}
const result=generate(); process.stderr.write(JSON.stringify(result.stats)+'\n'); process.stdout.write(result.content);
