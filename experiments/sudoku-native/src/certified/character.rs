//! Direct Walsh-character coefficient receiver, no assignment traversal.
//! At full required occupancy, parity is exact by nonnegative degree
//! saturation. Rank-compress the affine span of per-cell differences.
//! Signed accumulation is checked, never capped before cancellation.
use super::*;
type Mask=[u64;6];
fn set(k:&mut Mask,i:usize){k[i/64]|=1u64<<(i%64);}
fn xor(a:Mask,b:Mask)->Mask{std::array::from_fn(|j|a[j]^b[j])}
fn pivot(a:&Mask)->Option<usize>{
    (0..6).rev().find(|&j|a[j]!=0).map(|j|64*j+63-a[j].leading_zeros() as usize)
}
struct Basis{rows:Vec<Option<(Mask,usize)>>,rank:usize}
impl Basis{
    fn new()->Self{Self{rows:vec![None;384],rank:0}}
    fn insert(&mut self,mut v:Mask){
        while let Some(p)=pivot(&v){
            if let Some((a,_))=self.rows[p]{v=xor(v,a);}
            else{self.rows[p]=Some((v,self.rank));self.rank+=1;break;}
        }
    }
    fn contains(&self,mut v:Mask)->bool{
        while let Some(p)=pivot(&v){
            if let Some((a,_))=self.rows[p]{v=xor(v,a);}else{return false;}
        }
        true
    }
    fn code(&self,mut v:Mask)->Option<u64>{
        let mut c=0;
        while let Some(p)=pivot(&v){
            let (a,i)=self.rows[p]?;
            c^=1u64.checked_shl(i as u32)?;v=xor(v,a);
        }
        Some(c)
    }
}
fn sign(x:u64)->i128{if x.count_ones()%2==0{1}else{-1}}
#[derive(Debug,Default,Clone,PartialEq,Eq)]
pub struct CharacterWork{
    pub basis_terms:u64,pub frequencies:u64,pub factor_terms:u64,pub product_steps:u64,
    pub marginal_terms:u64,pub prefix_selections:u64,
}
#[derive(Debug,Clone,PartialEq,Eq)]
pub struct CharacterReport{
    pub status:Status,
    /// Exact count, not capped; None for rank/budget/arithmetic refusal.
    pub count:Option<u128>,pub support:Vec<bool>,pub rank:usize,pub work:CharacterWork,
}
fn refusal(rank:usize,w:CharacterWork)->CharacterReport{
    CharacterReport{status:Status::BudgetExhausted,count:None,support:vec![],rank,work:w}
}
fn zero(size:usize,rank:usize,w:CharacterWork)->CharacterReport{
    CharacterReport{status:Status::Unsatisfiable,count:Some(0),support:vec![false;size],rank,work:w}
}
fn pay(left:&mut u64,n:u64)->Option<()>{*left=left.checked_sub(n)?;Some(())}
fn sums(groups:&[Vec<(usize,u64)>],beta:u64,rank:usize,size:usize,left:&mut u64,w:&mut CharacterWork)
    ->Option<(u128,Vec<bool>)>{
    let len=1u64.checked_shl(rank as u32)?;
    let k=groups.len();
    let terms=groups.iter().map(Vec::len).sum::<usize>() as u64;
    let mut total=0i128;let mut marks=vec![0i128;size];
    let mut f=vec![0i128;k];let mut pre=vec![1i128;k+1];let mut post=vec![1i128;k+1];
    for z in 0..len{
        // Charge complete frequency work before doing it. Basis arithmetic,
        // allocations and per-operation machine costs are still distinct.
        pay(left,1+2*terms+2*k as u64)?;
        w.frequencies+=1;w.factor_terms+=terms;w.product_steps+=2*k as u64;w.marginal_terms+=terms;
        for (j,g) in groups.iter().enumerate(){
            f[j]=g.iter().map(|&(_,a)|sign(z&a)).sum();
            pre[j+1]=pre[j].checked_mul(f[j])?;
        }
        for j in (0..k).rev(){post[j]=post[j+1].checked_mul(f[j])?;}
        let s=sign(z&beta);
        total=total.checked_add(s.checked_mul(pre[k])?)?;
        for (j,g) in groups.iter().enumerate(){
            let v=s.checked_mul(pre[j])?.checked_mul(post[j+1])?;
            for &(i,a) in g{marks[i]=marks[i].checked_add(v.checked_mul(sign(z&a))?)?;}
        }
    }
    let den=len as i128;
    if total<0||total%den!=0||marks.iter().any(|&v|v<0||v>total||v%den!=0){return None;}
    Some(((total/den) as u128,marks.iter().map(|&v|v>0).collect()))
}

/// Pure character evaluation of the exact count and all-candidate support.
/// No assignment branches. Rank cap 20 and checked i128 signed arithmetic.
/// For high rank use the separate sparse transfer consumer, not an
/// implicit fallback. The work allowance is not a machine clock.
pub fn character_count(order:usize,clues:&[usize],mut budget:u64,max_rank:usize)
    ->Result<CharacterReport,InputError>{
    let n=side_for(order)?;validate(n,clues)?;
    if order>3{return Err(InputError::UnsupportedOrder);}
    let t=Topology::new(order)?;let size=t.cols.len();let h=n*n;
    let mut work=CharacterWork::default();let mut base_work=Work::default();
    let Some((mut s,mut fixed))=clues_root(&t,clues,&mut base_work)else{return Ok(zero(size,0,work));};
    loop{
        if pay(&mut budget,1).is_none(){return Ok(refusal(0,work));}
        match s.best(&t,&mut base_work){
            Some((_,v)) if v.is_empty()=>return Ok(zero(size,0,work)),
            Some((_,v)) if v.len()==1=>{
                fixed.push(v[0]);s=s.choose(&t,v[0],&mut base_work).expect("singleton");work.prefix_selections+=1;
            },
            _=>break,
        }
    }
    let cells=s.uncovered[..h].iter().filter(|&&v|v).count();
    // Critical theorem premise: every term has degree three, all
    // surviving incidences are uncovered, and target degree is 3*cells.
    if s.uncovered[h..].iter().filter(|&&v|v).count()!=3*cells
        ||s.live.iter().enumerate().any(|(i,&v)|v&&t.cols[i].iter().any(|&q|!s.uncovered[q])){
        return Ok(refusal(0,work));
    }
    let mut target=[0;6];let mut base=[0;6];let mut basis=Basis::new();let mut raw=Vec::new();
    for q in h..4*h{if s.uncovered[q]{set(&mut target,q);}}
    for q in 0..h{
        if !s.uncovered[q]{continue;}
        let mut g=Vec::new();
        for &i in &t.rows[q]{
            if pay(&mut budget,1).is_none(){return Ok(refusal(basis.rank,work));}
            if !s.live[i]{continue;}
            let mut v=[0;6];for &p in &t.cols[i][1..]{set(&mut v,p);}
            g.push((i,v));
        }
        if g.is_empty(){return Ok(zero(size,basis.rank,work));}
        let first=g[0].1;base=xor(base,first);
        for (_,v) in &mut g{*v=xor(*v,first);basis.insert(*v);work.basis_terms+=1;}
        raw.push(g);
    }
    let rank=basis.rank;let desired=xor(target,base);
    if !basis.contains(desired){return Ok(zero(size,rank,work));}
    if rank>max_rank.min(20){return Ok(refusal(rank,work));}
    let beta=basis.code(desired).expect("rank admitted");
    let groups:Vec<Vec<(usize,u64)>>=raw.into_iter().map(|g|g.into_iter()
        .map(|(i,v)|(i,basis.code(v).expect("basis spans term"))).collect()).collect();
    let Some((count,mut support))=sums(&groups,beta,rank,size,&mut budget,&mut work)
        else{return Ok(refusal(rank,work));};
    if count>0{for i in fixed{support[i]=true;}}
    Ok(CharacterReport{status:match count{0=>Status::Unsatisfiable,1=>Status::Unique,_=>Status::Multiple},
        count:Some(count),support,rank,work})
}
#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn rank_ten_exact_character_support(){
        let clues:Vec<usize>=b"1003200000000000".iter().map(|&d|(d-b'0')as usize).collect();
        let r=character_count(2,&clues,1_000_000,20).unwrap();
        assert_eq!(r.rank,10);assert_eq!(r.count,Some(6));assert_eq!(r.work.frequencies,1024);
        assert_eq!(r.support.iter().filter(|&&v|v).count(),30);assert!(r.support[59]);
        let old=crate::solve_transfer(2,&clues,1_000_000).unwrap();
        assert_eq!(r.status,old.status);assert_eq!(r.support,old.support);
        assert_eq!(character_count(2,&clues,1_000_000,9).unwrap().status,Status::BudgetExhausted);
    }
    #[test]
    fn high_rank_refuses_without_search(){
        let clues:Vec<usize>=b"100007090030020008009600500005300900010080002600004000300000010040000007007000300".iter().map(|&d|(d-b'0')as usize).collect();
        let r=character_count(3,&clues,1_000_000,20).unwrap();
        assert_eq!(r.rank,97);assert!(r.count.is_none());assert!(r.support.is_empty());
    }
}
