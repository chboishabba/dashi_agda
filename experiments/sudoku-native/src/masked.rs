//! Masked affine residual acquisition over F2/F3, with independent replay.
//! A modular contradiction is an integer obstruction, not automatically a real
//! spectral obstruction. A centered lift is separately checked over integers.
use super::{side_for, Topology};

#[derive(Debug,Clone,Copy,PartialEq,Eq)]
pub enum MaskError { Order, Length, Incidence, Prime }

#[derive(Debug,Clone,Copy,PartialEq,Eq)]
pub enum Deduction { Contradiction, Force { candidate:usize, value:bool } }

#[derive(Debug,Clone,PartialEq,Eq)]
pub struct Certificate {
    pub prime:u8,
    /// Coefficients in the original constraint order, zero on covered rows.
    pub weights:Vec<u8>,
    pub deduction:Deduction,
}

#[derive(Debug,Clone,PartialEq,Eq)]
pub struct RealEnergyBound {
    pub signed_weights:Vec<i8>,
    pub numerator:u64,
    pub denominator:u64,
}

#[derive(Debug,Default,Clone,PartialEq,Eq)]
pub struct MaskWork {
    pub calls:u64,
    pub matrix_slots:u64,
    pub pivot_scans:u64,
    pub row_slots:u64,
    pub residue_steps:u64,
    pub replay_candidates:u64,
    pub replay_weights:u64,
    pub budget_stops:u64,
    pub certificates:u64,
    pub real_duals:u64,
    pub transport_slots:u64,
    pub transported:u64,
}
impl MaskWork {
    pub(crate) fn add(&mut self,b:&Self) {
        self.calls+=b.calls;self.matrix_slots+=b.matrix_slots;
        self.pivot_scans+=b.pivot_scans;self.row_slots+=b.row_slots;
        self.residue_steps+=b.residue_steps;self.replay_candidates+=b.replay_candidates;
        self.replay_weights+=b.replay_weights;self.budget_stops+=b.budget_stops;
        self.certificates+=b.certificates;self.real_duals+=b.real_duals;
        self.transport_slots+=b.transport_slots;self.transported+=b.transported;
    }
}

#[derive(Debug,Clone,PartialEq,Eq)]
pub enum MaskOutcome { Certified(Certificate), NoDeduction, BudgetExhausted }

fn valid(t:&Topology,live:&[bool],uncovered:&[bool],p:u8)->Result<(),MaskError>{
    if p!=2 && p!=3 {return Err(MaskError::Prime);}
    if live.len()!=t.cols.len() || uncovered.len()!=t.rows.len(){return Err(MaskError::Length);}
    if live.iter().enumerate().any(|(i,&v)|v && t.cols[i].iter().any(|&q|!uncovered[q])){
        return Err(MaskError::Incidence);
    }
    Ok(())
}

fn shift(bits:u8,a:u8,p:u8)->u8 {
    let mut out=0;
    for r in 0..p {if bits&(1<<r)!=0 {out|=1<<((r+a)%p);}}
    out
}
fn step(bits:u8,a:u8,p:u8)->u8 {bits|shift(bits,a,p)}
fn contains(bits:u8,r:u8)->bool {bits&(1<<r)!=0}

// Replay starts from the original masked incidence, not the eliminated matrix.
// Reachability is an overapproximation of global Boolean solutions, so
// failure of the local residue receiver is a sound exclusion.
pub(crate) fn replay(t:&Topology,live:&[bool],uncovered:&[bool],cert:&Certificate,work:&mut MaskWork)->bool{
    let p=cert.prime;
    if valid(t,live,uncovered,p).is_err() || cert.weights.len()!=uncovered.len(){return false;}
    let mut rhs=0u8;
    for (q,&w) in cert.weights.iter().enumerate(){
        work.replay_weights+=1;
        if w>=p || (!uncovered[q] && w!=0){return false;}
        rhs=(rhs+w)%p;
    }
    let fixed=match cert.deduction {
        Deduction::Contradiction=>None,
        Deduction::Force{candidate,value}=>{
            if !live.get(candidate).copied().unwrap_or(false){return false;}
            Some((candidate,!value))
        }
    };
    let mut residues=1u8;
    for (i,&v) in live.iter().enumerate(){
        work.replay_candidates+=1;
        if !v{continue;}
        let a=t.cols[i].iter().map(|&q|cert.weights[q]).sum::<u8>()%p;
        if let Some((j,val))=fixed {
            if i==j {if val{residues=shift(residues,a,p);}continue;}
        }
        if a!=0{residues=step(residues,a,p);work.residue_steps+=1;}
    }
    !contains(residues,rhs)
}

pub fn verify_masked(order:usize,live:&[bool],uncovered:&[bool],cert:&Certificate)->bool{
    let Ok(t)=Topology::new(order) else{return false;};
    replay(&t,live,uncovered,cert,&mut MaskWork::default())
}

// A centered lift is only a proposal. Test A_R^T w=0 in Z, not F_p.
pub(crate) fn real_bound(t:&Topology,live:&[bool],uncovered:&[bool],cert:&Certificate)->Option<RealEnergyBound>{
    if cert.deduction!=Deduction::Contradiction ||
       valid(t,live,uncovered,cert.prime).is_err() ||
       cert.weights.len()!=uncovered.len(){return None;}
    let p=cert.prime;
    if cert.weights.iter().enumerate().any(|(q,&w)|w>=p || (!uncovered[q]&&w!=0)){return None;}
    let signed:Vec<i8>=cert.weights.iter().map(|&w|if w>p/2{w as i8-p as i8}else{w as i8}).collect();
    if live.iter().enumerate().any(|(i,&v)|v && t.cols[i].iter().map(|&q|signed[q] as i32).sum::<i32>()!=0){
        return None;
    }
    let dot=signed.iter().map(|&w|w as i64).sum::<i64>();
    if dot==0{return None;}
    let norm=signed.iter().map(|&w|(w as i64*w as i64) as u64).sum::<u64>();
    Some(RealEnergyBound{signed_weights:signed,numerator:(dot*dot) as u64,denominator:norm})
}

pub fn masked_real_bound(order:usize,live:&[bool],uncovered:&[bool],cert:&Certificate)->Option<RealEnergyBound>{
    let t=Topology::new(order).ok()?;
    real_bound(&t,live,uncovered,cert)
}

// Compute prefix/suffix residue sets for a reduced row. For each variable
// test both Boolean values in O(p²), rather than re-enumerating assignments.
fn row_deduction(row:&[u8],rhs:u8,ids:&[usize],p:u8,work:&mut MaskWork)->Option<Deduction>{
    let terms:Vec<(usize,u8)>=row.iter().copied().enumerate().filter(|&(_,a)|a!=0).collect();
    let k=terms.len();
    let mut prefix=vec![1u8;k+1];let mut suffix=vec![1u8;k+1];
    for i in 0..k{prefix[i+1]=step(prefix[i],terms[i].1,p);work.residue_steps+=1;}
    if !contains(prefix[k],rhs){return Some(Deduction::Contradiction);}
    for i in (0..k).rev(){suffix[i]=step(suffix[i+1],terms[i].1,p);work.residue_steps+=1;}
    for i in 0..k{
        let mut other=0u8;
        for r in 0..p{if contains(prefix[i],r){other|=shift(suffix[i+1],r,p);work.residue_steps+=1;}}
        let zero=contains(other,rhs);
        let one=contains(other,(rhs+p-terms[i].1)%p);
        if zero!=one{return Some(Deduction::Force{candidate:ids[terms[i].0],value:one});}
    }
    None
}

/// Bounded dense reference. Budget counts matrix initialization, pivot probes,
/// and elimination row slots, not wall time or all machine instructions.
/// On an unpaid producer step return BudgetExhausted, never UNSAT.
pub(crate) fn acquire(t:&Topology,live:&[bool],uncovered:&[bool],p:u8,budget:u64)
    ->Result<(MaskOutcome,MaskWork),MaskError>{
    valid(t,live,uncovered,p)?;
    let mut w=MaskWork{calls:1,..MaskWork::default()};
    let ids:Vec<usize>=live.iter().enumerate().filter_map(|(i,&v)|v.then_some(i)).collect();
    let qs:Vec<usize>=uncovered.iter().enumerate().filter_map(|(i,&v)|v.then_some(i)).collect();
    let (c,r)=(ids.len(),qs.len());let width=c+1+r;
    let slots=(r as u64)*(width as u64);
    let mut left=budget;
    macro_rules! pay {($n:expr)=>{{let n=$n as u64;if n>left{w.budget_stops+=1;return Ok((MaskOutcome::BudgetExhausted,w));}left-=n;}}}
    // Independent hard memory cap even with caller's very large budget.
    if slots>4_000_000 {w.budget_stops+=1;return Ok((MaskOutcome::BudgetExhausted,w));}
    pay!(slots);w.matrix_slots=slots;
    let mut a=vec![vec![0u8;width];r];
    let mut qindex=vec![usize::MAX;uncovered.len()];
    for (i,&q) in qs.iter().enumerate(){qindex[q]=i;a[i][c]=1;a[i][c+1+i]=1;}
    for (j,&id) in ids.iter().enumerate(){for q in t.cols[id]{a[qindex[q]][j]=1;}}
    let mut pivot=0;
    for j in 0..c{
        let mut found=None;
        for i in pivot..r{pay!(1);w.pivot_scans+=1;if a[i][j]!=0{found=Some(i);break;}}
        let Some(i)=found else{continue;};
        a.swap(i,pivot);
        let scale=a[pivot][j]; // inverses 1 and 2 in F2/F3 are themselves
        pay!(width);w.row_slots+=width as u64;
        for v in &mut a[pivot]{*v=(*v*scale)%p;}
        let base=a[pivot].clone();
        for i in 0..r{
            pay!(1);w.pivot_scans+=1;
            if i==pivot||a[i][j]==0{continue;}
            let factor=a[i][j];pay!(width);w.row_slots+=width as u64;
            for (v,&b) in a[i].iter_mut().zip(&base){*v=(*v+p*p-factor*b)%p;}
        }
        pivot+=1;if pivot==r{break;}
    }
    // Contradictory affine rows first, then Boolean local residue failures.
    for i in (0..r).rev(){
        if let Some(deduction)=row_deduction(&a[i][..c],a[i][c],&ids,p,&mut w){
            let mut weights=vec![0u8;uncovered.len()];
            for (j,&q) in qs.iter().enumerate(){weights[q]=a[i][c+1+j];}
            let cert=Certificate{prime:p,weights,deduction};
            assert!(replay(t,live,uncovered,&cert,&mut w),"masked certificate mismatch");
            w.certificates+=1;
            if real_bound(t,live,uncovered,&cert).is_some(){w.real_duals+=1;}
            return Ok((MaskOutcome::Certified(cert),w));
        }
    }
    Ok((MaskOutcome::NoDeduction,w))
}

/// Reopen a retained row weight on a new authoritative residual. The seed
/// itself is never overwritten: zeroing covered rows is local to this view.
/// The prior deduction is NOT reused; derive and replay a new one.
pub(crate) fn transport(t:&Topology,live:&[bool],uncovered:&[bool],seed:&Certificate,
                        work:&mut MaskWork)->Option<Certificate>{
    let p=seed.prime;
    valid(t,live,uncovered,p).ok()?;
    if seed.weights.len()!=uncovered.len()||seed.weights.iter().any(|&v|v>=p){return None;}
    let mut weights=seed.weights.clone();
    for (q,w) in weights.iter_mut().enumerate(){
        work.transport_slots+=1;
        if !uncovered[q]{*w=0;}
    }
    let rhs=weights.iter().fold(0u8,|a,&b|(a+b)%p);
    let mut ids=Vec::new();let mut row=Vec::new();
    for (i,&v) in live.iter().enumerate(){
        work.transport_slots+=1;
        if v{
            let a=t.cols[i].iter().map(|&q|weights[q]).sum::<u8>()%p;
            if a!=0{ids.push(i);row.push(a);}
        }
    }
    let deduction=row_deduction(&row,rhs,&ids,p,work)?;
    let cert=Certificate{prime:p,weights,deduction};
    assert!(replay(t,live,uncovered,&cert,work),"transported certificate mismatch");
    work.transported+=1;work.certificates+=1;
    if real_bound(t,live,uncovered,&cert).is_some(){work.real_duals+=1;}
    Some(cert)
}

pub fn transport_masked(order:usize,live:&[bool],uncovered:&[bool],seed:&Certificate)->Option<Certificate>{
    let t=Topology::new(order).ok()?;
    transport(&t,live,uncovered,seed,&mut MaskWork::default())
}

/// Stable standalone certificate wire, containing original constraint weights.
/// The caller must supply the authoritative current live/uncovered mask to replay.
/// Encoding is not authentication and does not prove a search path from clues.
impl Certificate {
    pub fn encode(&self)->Vec<u8>{
        let mut out=b"DSMC\x01".to_vec();
        out.push(self.prime);
        let (tag,id)=match self.deduction {
            Deduction::Contradiction=>(0,0),
            Deduction::Force{candidate,value}=>(if value{2}else{1},candidate as u64),
        };
        out.push(tag);
        out.extend_from_slice(&id.to_le_bytes());
        out.extend_from_slice(&(self.weights.len() as u64).to_le_bytes());
        out.extend_from_slice(&self.weights);
        out
    }
    pub fn decode(bytes:&[u8])->Option<Self>{
        if bytes.len()<23||&bytes[..5]!=b"DSMC\x01"{return None;}
        let prime=bytes[5];if prime!=2&&prime!=3{return None;}
        let id=u64::from_le_bytes(bytes[7..15].try_into().ok()?);
        let len=usize::try_from(u64::from_le_bytes(bytes[15..23].try_into().ok()?)).ok()?;
        if len>4*81*81||bytes.len().checked_sub(23)?!=len{return None;}
        let deduction=match bytes[6]{
            0 if id==0=>Deduction::Contradiction,
            1|2=>Deduction::Force{candidate:usize::try_from(id).ok()?,value:bytes[6]==2},
            _=>return None,
        };
        let weights=bytes[23..].to_vec();
        if weights.iter().any(|&v|v>=prime){return None;}
        Some(Self{prime,weights,deduction})
    }
}

pub fn analyze_masked(order:usize,live:&[bool],uncovered:&[bool],prime:u8,budget:u64)
    ->Result<(MaskOutcome,MaskWork),MaskError>{
    side_for(order).map_err(|_|MaskError::Order)?;
    let t=Topology::new(order).map_err(|_|MaskError::Order)?;
    acquire(&t,live,uncovered,prime,budget)
}

#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn replay_real_and_tamper(){
        let t=Topology::new(2).unwrap();
        let mut live=vec![true;t.cols.len()];
        let uncovered=vec![true;t.rows.len()];
        for i in &t.rows[0]{live[*i]=false;}
        let (out,_)=acquire(&t,&live,&uncovered,3,10_000_000).unwrap();
        let MaskOutcome::Certified(cert)=out else{panic!("empty fibre");};
        assert_eq!(cert.deduction,Deduction::Contradiction);
        assert!(verify_masked(2,&live,&uncovered,&cert));
        let bytes=cert.encode();
        assert_eq!(Certificate::decode(&bytes),Some(cert.clone()));
        assert!(Certificate::decode(&bytes[..bytes.len()-1]).is_none());
        let reopened=vec![true;t.cols.len()];
        let old=Certificate{prime:3,weights:{let mut w=vec![0;64];w[0]=1;w},deduction:Deduction::Contradiction};
        assert!(transport_masked(2,&reopened,&uncovered,&old).is_none());
        assert!(transport_masked(2,&live,&uncovered,&old).is_some());
        // A literal unit-weight zero-support certificate has real bound 1.
        let mut weights=vec![0;64];weights[0]=1;
        let direct=Certificate{prime:3,weights,deduction:Deduction::Contradiction};
        assert_eq!(masked_real_bound(2,&live,&uncovered,&direct).unwrap().numerator,1);
        let mut tampered=direct.clone();tampered.weights.fill(0);
        assert!(!verify_masked(2,&live,&uncovered,&tampered));
        assert!(masked_real_bound(2,&live,&uncovered,&tampered).is_none());
        assert!(matches!(acquire(&t,&live,&uncovered,3,0).unwrap().0,MaskOutcome::BudgetExhausted));
    }
    #[test]
    fn ternary_boolean_pair(){
        // x+y=2 over F3 forces both true; parity alone cannot do this.
        let mut w=MaskWork::default();
        assert_eq!(row_deduction(&[1,1],2,&[7,8],3,&mut w),
                   Some(Deduction::Force{candidate:7,value:true}));
        assert_eq!(row_deduction(&[1,1],0,&[7,8],3,&mut w),
                   Some(Deduction::Force{candidate:7,value:false}));
        assert_eq!(row_deduction(&[1,1],1,&[7,8],3,&mut w),None);
    }
}
