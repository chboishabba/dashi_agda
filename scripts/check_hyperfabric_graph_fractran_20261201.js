// Independent graph/FRACTRAN differential mirror. Not the C++ runtime.
function check(){
 const need=(x,m)=>{if(!x)throw Error(m)};
 const stats={graphs:0,nodes:0,adds:0,microsteps:0,literal_steps:0,wraps:0,reopens:0,tamper_refusals:0,malformed:0};
 const trits=n=>{let d=[];while(n){let a=n%3;if(a===2)a=-1;d.push(a);n=(n-a)/3}return d};
 const val=d=>d.reduceRight((x,t)=>3*x+t,0);
 function change(d,k){d=d.slice();while(k){let i=0,c=k>0?1:-1;k-=c;while(c){let x=(d[i]||0)+c;let t=((x+1)%3+3)%3-1;d[i++]=t;c=(x-t)/3}while(d.length&&d.at(-1)===0)d.pop()}return d}
 function compile(g,arity){
  need(g.length>0,"graph");let add=[];
  g.forEach(([op,a,b],i)=>{if(op==="in")need(a>=0&&a<arity,"input");else if(op==="const")need(a>=0&&a<=255,"literal");else if(op==="add"){need(a>=0&&b>=0&&a<i&&b<i,"prior reference");add.push(i)}else throw Error("opcode")});
  let halt=5*add.length,controls=halt+1,scratch=2*g.length,rules=[];
  function pair(q,t,d){let stage=controls++;rules.push([q,stage,d],[stage,t,[]])}
  function loop(q,l,products){pair(q,q,[[l,-1],...products]);pair(q,q+1,[])}
  add.forEach((i,k)=>{let [,a,b]=g[i],q=5*k;loop(q,a,[[scratch,1],[i,1]]);loop(q+1,scratch,[[a,1]]);loop(q+2,b,[[scratch,1],[i,1]]);loop(q+3,scratch,[[b,1]]);pair(q+4,q+5,[[i,-256],[g.length+i,1]]);pair(q+4,q+5,[])});
  let index=Array.from({length:controls},()=>[]);rules.forEach((r,i)=>index[r[0]].push(i));return {rules,index,controls,halt,scratch,add};
 }
 function primes(n){let a=[];for(let p=2;a.length<n;p++){if(a.every(q=>p%q))a.push(p)}return a.map(BigInt)}
 function run(g,input,literal=true){
  let c=compile(g,input.length), n=g.length;
  let expected=[],wrap=[],expanded=[];
  g.forEach(([op,a,b],i)=>{let sum=op==="in"?input[a]:op==="const"?a:expected[a]+expected[b];expected.push(sum%256);wrap.push(sum>=256?1:0);expanded.push(op==="add"?1n+expanded[a]+expanded[b]:1n)});
  let lanes=Array.from({length:c.scratch+1},(_,i)=>trits(i<n&&g[i][0]!=="add"?expected[i]:0));
  let seed=lanes.map(d=>d.slice()),pc=0,trace=[];
  function apply(rule,s,q){if(rule[0]!==q)return null;let t=s.slice();for(let [j,k] of rule[2])if(k<0){if(val(t[j])< -k)return null;t[j]=change(t[j],k)}for(let [j,k] of rule[2])if(k>0)t[j]=change(t[j],k);return t}
  let ps,qs,fs,N;
  if(literal){let p=primes(c.controls+lanes.length);qs=p.slice(0,c.controls);ps=p.slice(c.controls);
    fs=c.rules.map(([q,t,d])=>{let a=qs[t],b=qs[q];for(let [j,k] of d){if(k<0)b*=ps[j]**BigInt(-k);else a*=ps[j]**BigInt(k)}return [a,b]});
    N=qs[0];lanes.forEach((d,i)=>N*=ps[i]**BigInt(val(d)));
  }
  while(true){
   let i=c.index[pc].find(j=>apply(c.rules[j],lanes,pc)!==null)??c.rules.length;
   let ref=c.rules.findIndex(r=>apply(r,lanes,pc)!==null);need(i===(ref<0?c.rules.length:ref),"ordered selection");
   if(literal){let j=fs.findIndex(([a,b])=>(N*a)%b===0n);need(i===(j<0?fs.length:j),"literal rule");}
   if(i===c.rules.length){need(pc===c.halt,"false halt");break}
   trace.push(i);let rule=c.rules[i];lanes=apply(rule,lanes,pc);pc=rule[1];stats.microsteps++;
   if(literal){let [a,b]=fs[i];N=N*a/b;stats.literal_steps++}
   if(pc<=c.halt&&pc%5===0&&pc>0&&rule[0]>c.halt&&trace.length>=2&&c.rules[trace.at(-2)][0]===pc-1){
      let node=c.add[pc/5-1];need(val(lanes[node])===expected[node]&&val(lanes[n+node])===wrap[node]&&val(lanes[c.scratch])===0,"macro output");
   }
   need(trace.length<200000,"budget");
  }
  need(lanes.slice(0,n).every((d,i)=>val(d)===expected[i]),"output");
  need(lanes.slice(n,2*n).every((d,i)=>val(d)===wrap[i]),"wrap");
  need(val(lanes[c.scratch])===0,"scratch");
  if(literal){let final=qs[pc];lanes.forEach((d,i)=>final*=ps[i]**BigInt(val(d)));need(N===final,"integer endpoint")}
  function replay(path){let q=0,s=seed;for(const i of path){let j=c.rules.findIndex(r=>apply(r,s,q)!==null);if(j!==i||j<0)return false;s=apply(c.rules[i],s,q);q=c.rules[i][1]}return q===pc&&JSON.stringify(s)===JSON.stringify(lanes)&&c.rules.every(r=>apply(r,s,q)===null)}
  need(replay(trace),"reopen");stats.reopens++;if(trace.length){let bad=trace.slice();bad[0]=c.rules.length;need(!replay(bad),"tamper");stats.tamper_refusals++}
  stats.graphs++;stats.nodes+=n;stats.adds+=c.add.length;stats.wraps+=wrap.reduce((a,b)=>a+b,0);
  return {stored:n,expanded:expanded.at(-1).toString(),value:expected.at(-1)};
 }
 for(const [a,b] of [[0,0],[0,255],[1,255],[127,128],[128,128],[250,98],[255,255]])run([["in",0],["in",1],["add",0,1],["add",2,2]],[a,b]);
 let s=369;function rnd(n){s^=s<<13;s^=s>>>17;s^=s<<5;return (s>>>0)%n}
 for(let k=0;k<24;k++){let g=[["in",0],["const",rnd(12)]];for(let i=2;i<6;i++)g.push(["add",rnd(i),rnd(i)]);run(g,[rnd(12)])}
 let shared=[["const",1]];for(let i=1;i<=256;i++)shared.push(["add",i-1,i-1]);let depth256=run(shared,[],false);
 for(const g of [[],[["add",0,0]],[["const",256]],[["in",1]]]){try{compile(g,1)}catch(e){stats.malformed++;continue}throw Error("malformed admitted")}
 need(stats.wraps>0&&stats.literal_steps>0&&depth256.value===0,"coverage");
 return {stats,depth256};
}
console.log(JSON.stringify(check(),null,2));
