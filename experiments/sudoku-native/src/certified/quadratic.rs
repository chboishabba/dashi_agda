//! Original-source Boolean affine/Gram contraction, motivated by P vs NP
//! #1548 (fa4ddbe4), especially PNPRelativeGramReopening20261208.md.
//! Work is over F2 (not the donor's F3 signed carrier). Boolean exact
//! cover = odd incidence + pairwise zero products in each live fibre.
//! No assumption of low nonlinear rank. Refusal is never contradiction.
use super::*;
use super::transfer::{self,Support,TransferReport};
type Row=Vec<u64>;
fn words(bits:usize)->usize{(bits+63)/64}
fn blank(bits:usize)->Row{vec![0;words(bits)]}
fn bit(a:&Row,i:usize)->bool{a[i/64]&(1u64<<(i%64))!=0}
fn toggle(a:&mut Row,i:usize){a[i/64]^=1u64<<(i%64);}
fn highest(a:&Row)->Option<usize>{
    (0..a.len()).rev().find(|&i|a[i]!=0).map(|i|i*64+63-a[i].leading_zeros() as usize)
}
fn pay(left:&mut u64,w:&mut Work,n:usize)->Option<()>{
    *left=left.checked_sub(n as u64)?;w.quadratic_ops+=n as u64;Some(())
}
fn add(a:&mut Row,b:&Row,left:&mut u64,w:&mut Work)->Option<()>{
    pay(left,w,a.len())?;
    for (x,y) in a.iter_mut().zip(b){*x^=*y;}Some(())
}
struct Echelon{basis:Vec<Option<Row>>,rank:usize}
impl Echelon{
    fn new(bits:usize)->Self{Self{basis:vec![None;bits],rank:0}}
    // false = an actual constant one consequence.
    fn push(&mut self,mut row:Row,left:&mut u64,w:&mut Work)->Option<bool>{
        loop{
            pay(left,w,row.len())?;
            match highest(&row){
                None=>return Some(true),
                Some(0)=>return Some(false),
                Some(p)=>if let Some(b)=&self.basis[p]{add(&mut row,b,left,w)?;}
                    else{self.basis[p]=Some(row);self.rank+=1;return Some(true);},
            }
        }
    }
    // Exact consequence test. A leading nonpivot cannot be cancelled
    // by any smaller pivot; no numerical rank tolerance.
    fn implies(&self,mut row:Row,left:&mut u64,w:&mut Work)->Option<bool>{
        loop{
            pay(left,w,row.len())?;
            match highest(&row){
                None=>return Some(true),
                Some(p)=>if let Some(b)=&self.basis[p]{add(&mut row,b,left,w)?;}
                    else{return Some(false);},
            }
        }
    }
    // Every pivot is a function of smaller variable indices. This
    // reconstructs the exact affine chart without selecting any branch.
    fn chart(&self,d:usize,left:&mut u64,w:&mut Work)->Option<(Vec<Row>,usize)>{
        let free=d.checked_sub(self.rank)?;
        let mut a=Vec::with_capacity(d);let mut f=0;
        pay(left,w,d.checked_mul(words(free+1))?)?;
        for i in 1..=d{
            let mut z=blank(free+1);
            if let Some(r)=&self.basis[i]{
                if bit(r,0){toggle(&mut z,0);}
                for j in 1..i{pay(left,w,1)?;if bit(r,j){add(&mut z,&a[j-1],left,w)?;}}
            }else{f+=1;toggle(&mut z,f);}
            a.push(z);
        }
        (f==free).then_some((a,free))
    }
}
fn pair(d:usize,i:usize,j:usize)->usize{d+1+(j-1)*(j-2)/2+(i-1)}
fn product(a:&Row,b:&Row,d:usize,left:&mut u64,w:&mut Work)->Option<Row>{
    let bits=1+d*(d+1)/2;
    pay(left,w,words(bits))?;
    let mut z=blank(bits);
    for i in 0..=d{
        pay(left,w,1)?;
        if !bit(a,i){continue;}
        for j in 0..=d{
            pay(left,w,1)?;
            if !bit(b,j){continue;}
            // x_i^2=x_i in the Boolean function algebra. Constants
            // are index zero; off-diagonal monomials are unordered.
            let k=if i==0{j}else if j==0||i==j{i}else{pair(d,i.min(j),i.max(j))};
            toggle(&mut z,k);
        }
    }
    Some(z)
}
fn substitute(a:&Row,chart:&[Row],d:usize,new_d:usize,left:&mut u64,w:&mut Work)->Option<Row>{
    let mut z=blank(new_d+1);pay(left,w,z.len())?;
    if bit(a,0){toggle(&mut z,0);}
    for i in 1..=d{
        pay(left,w,1)?;
        if bit(a,i){add(&mut z,&chart[i-1],left,w)?;}
    }
    Some(z)
}
/// Outer None = resource refusal; inner None = necessary contradiction.
/// Only constant-zero candidates or conflicts of constant-one candidates
/// are removed. The original uncovered row set is retained.
struct Rule{a:usize,b:usize,implies:bool}
struct Contracted{residual:Residual,rules:Vec<Vec<Rule>>}
fn contract(t:&Topology,s:&Residual,left:&mut u64,w:&mut Work)->Option<Option<Contracted>>{
    let ids:Vec<usize>=s.live.iter().enumerate().filter_map(|(i,&v)|v.then_some(i)).collect();
    let k=ids.len();
    let mut ix=vec![usize::MAX;t.cols.len()];
    pay(left,w,ix.len()+k)?;
    for (i,&id) in ids.iter().enumerate(){ix[id]=i;}
    let mut fibres=Vec::new();let mut e=Echelon::new(k+1);
    for q in 0..t.rows.len(){
        pay(left,w,1)?;
        if !s.uncovered[q]{continue;}
        let mut f=Vec::new();let mut r=blank(k+1);pay(left,w,r.len())?;toggle(&mut r,0);
        for &i in &t.rows[q]{
            pay(left,w,1)?;
            if s.live[i]{f.push(ix[i]);toggle(&mut r,ix[i]+1);}
        }
        if !e.push(r,left,w)?{return Some(None);}
        fibres.push(f);
    }
    let (mut a,mut d)=e.chart(k,left,w)?;
    w.quadratic_initial_free=d as u64;
    // The degree-two lifted carrier is quadratic in free dimension;
    // no hidden unbounded allocation or high-degree closure.
    if d>96{return None;}
    let final_basis=loop{
        w.quadratic_rounds+=1;
        let bits=1+d*(d+1)/2;
        let mut eq=Echelon::new(bits);
        pay(left,w,bits)?;
        for f in &fibres{for i in 0..f.len(){for j in i+1..f.len(){
            let row=product(&a[f[i]],&a[f[j]],d,left,w)?;
            w.quadratic_rows+=1;
            if !eq.push(row,left,w)?{return Some(None);}
        }}}
        w.quadratic_lift_rank=eq.rank as u64;
        let mut linear=Echelon::new(d+1);
        for p in 1..=d{
            if let Some(r)=&eq.basis[p]{
                let mut small=blank(d+1);
                let size=small.len();
                small.copy_from_slice(&r[..size]);
                if !linear.push(small,left,w)?{return Some(None);}
            }
        }
        if linear.rank==0{break eq;}
        w.quadratic_linear+=linear.rank as u64;
        let (chart,nd)=linear.chart(d,left,w)?;
        if nd>=d{return None;}
        a=a.iter().map(|v|substitute(v,&chart,d,nd,left,w)).collect::<Option<Vec<_>>>()?;
        d=nd;
    };
    w.quadratic_final_free=d as u64;
    let mut out=s.clone();pay(left,w,s.live.len()+s.uncovered.len())?;
    for (j,&i) in ids.iter().enumerate(){
        pay(left,w,a[j].len())?;
        match highest(&a[j]){
            None=>out.live[i]=false,
            Some(0)=>{
                if !out.live[i]{return Some(None);}
                for q in t.cols[i]{for &other in &t.rows[q]{
                    pay(left,w,1)?;
                    if other!=i{out.live[other]=false;}
                }}
            },
            _=>{},
        }
    }
    w.quadratic_removed+=s.live.iter().zip(&out.live).filter(|&(&a,&b)|a&&!b).count() as u64;
    // Retain relative Gram consequences on the original joint box
    // carrier. p=xi*xj in span => not both; p+xi in span => i -> j.
    // Do not emit tautological rules from already excluded candidates.
    let n=t.side;let h=n*n;
    let mut groups:Vec<Vec<usize>>=vec![vec![];n];
    for (j,&id) in ids.iter().enumerate(){
        pay(left,w,1)?;
        if out.live[id]{groups[(t.cols[id][3]-3*h)/n].push(j);}
    }
    let mut rules:Vec<Vec<Rule>>=(0..n).map(|_|Vec::new()).collect();
    for (b,g) in groups.iter().enumerate(){for j in 0..g.len(){for k in j+1..g.len(){
        let (p,q)=(g[j],g[k]);let (i,z)=(ids[p],ids[q]);
        if t.cols[i].iter().any(|r|t.cols[z].contains(r)){continue;}
        w.quadratic_pair_queries+=1;
        let prod=product(&a[p],&a[q],d,left,w)?;
        if final_basis.implies(prod.clone(),left,w)?{
            rules[b].push(Rule{a:i,b:z,implies:false});w.quadratic_pair_exclusions+=1;
            continue;
        }
        for (v,x,y) in [(&a[p],i,z),(&a[q],z,i)]{
            let mut r=prod.clone();
            // The affine prefix embeds into the degree-two row.
            pay(left,w,v.len())?;
            for (a,b) in r.iter_mut().zip(v){*a^=*b;}
            if final_basis.implies(r,left,w)?{
                rules[b].push(Rule{a:x,b:y,implies:true});w.quadratic_pair_implications+=1;
            }
        }
    }}}
    Some(Some(Contracted{residual:out,rules}))
}
fn keeps(rules:&[Rule],ws:&[usize],left:&mut u64,w:&mut Work)->Option<bool>{
    for r in rules{
        pay(left,w,2*ws.len()+1)?;
        if ws.contains(&r.a)&&ws.contains(&r.b)!=r.implies{
            w.quadratic_filtered_keys+=1;return Some(false);
        }
    }
    Some(true)
}

pub(super) fn replay(t:&Topology,s:&Residual,order:usize,p:&band::BandProof,left:&mut u64,w:&mut Work)
    ->Option<(Witnesses,Support)>{
    match contract(t,s,left,w)?{
        None=>p.tables.is_empty().then_some((vec![],[0;12])),
        Some(c)=>{
            let rs=super::regional::compile_filtered(t,&c.residual,order,true,left,w,
                |b,ws,left,w|keeps(&c.rules[b],ws,left,w))?;
            super::regional::replay_relations(t,&c.residual,order,p,&rs,left,w)
        },
    }
}
/// Non-backtracking affine/quadratic prefilter followed by the already
/// exact regional terminal. The wire replays contraction from original
/// clues before the digit-first receiver. It is a recomputation proof,
/// not a succinct independently checked polynomial derivation.
pub fn solve_quadratic_regional(order:usize,clues:&[usize],budget:u64)->Result<TransferReport,InputError>{
    transfer::solve_terminal(order,clues,budget,|t,s,left,w|{
        let (p,ws,bits)=match contract(t,s,left,w)?{
            None=>(band::BandProof{tables:vec![]},vec![],[0;12]),
            Some(c)=>{
                let rs=super::regional::compile_filtered(t,&c.residual,order,false,left,w,
                    |b,ws,left,w|keeps(&c.rules[b],ws,left,w))?;
                super::regional::finish(t,&c.residual,&rs,left,w)?
            },
        };
        let (checked,other)=replay(t,s,order,&p,left,w)?;
        if checked!=ws||other!=bits{return None;}
        Some((Node::QuadraticRegional(p),ws,bits))
    })
}

#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn product_boolean_identity(){
        let mut a=blank(3);toggle(&mut a,0);toggle(&mut a,1);toggle(&mut a,2);
        let mut left=1000;let mut w=Work::default();
        assert_eq!(product(&a,&a,2,&mut left,&mut w).unwrap(),a);
    }
    #[test]
    fn hard_quadratic_regional_replay(){
        let clues:Vec<usize>=b"100007090030020008009600500005300900010080002600004000300000010040000007007000300".iter().map(|&v|(v-b'0')as usize).collect();
        let r=solve_quadratic_regional(3,&clues,100_000_000).unwrap();
        assert_eq!(r.status,Status::Unique);assert_eq!(r.support.iter().filter(|&&v|v).count(),81);
        assert!(r.work.quadratic_linear>0);
        let p=r.proof.unwrap();let decoded=Proof::decode(&p.encode().unwrap()).unwrap();
        assert_eq!(transfer::verify_transfer_support(3,&clues,&decoded,100_000_000),Some((r.status,r.witnesses,r.support)));
    }
    #[test]
    fn small_and_refusal(){
        let clues=[0;16];
        let a=solve_quadratic_regional(2,&clues,10_000_000).unwrap();
        assert_eq!(a.status,Status::Multiple);assert!(a.support.iter().all(|&v|v));
        let a=solve_quadratic_regional(2,&clues,0).unwrap();assert_eq!(a.status,Status::BudgetExhausted);
    }
}
