//! Constructive masked spectral projection, with independent signed box replay.
//! Integer fixed-point iteration is a proposal generator; never a proof of
//! convergence. All pruning is admitted by an exact integer inequality.
use super::{Topology,masked::Deduction};
const OBS:[usize;4]=[15,51,60,53];
// Q = I - product (I-P_T). Identical intersections combined.
const TERMS:[(usize,i64);11]=[(15,1),(51,1),(3,-1),(60,1),(12,-1),(53,1),
    (5,-1),(49,-1),(1,1),(52,-1),(4,1)];

#[derive(Debug,Clone,PartialEq,Eq)]
pub struct BoxCertificate {pub weights:Vec<i64>,pub deduction:Deduction}
#[derive(Debug,Default,Clone,PartialEq,Eq)]
pub struct ProjectionWork {
    pub rounds:u64,pub marginal_slots:u64,pub correction_slots:u64,
    pub interval_slots:u64,pub proposal_slots:u64,pub certificates:u64,
}
impl ProjectionWork {
    pub(crate) fn add(&mut self,o:&Self){
        self.rounds+=o.rounds;self.marginal_slots+=o.marginal_slots;
        self.correction_slots+=o.correction_slots;self.interval_slots+=o.interval_slots;
        self.proposal_slots+=o.proposal_slots;self.certificates+=o.certificates;
    }
}
#[derive(Debug,Clone,PartialEq,Eq)]
pub enum ProjectionOutcome {
    Certified(BoxCertificate),
    Witness(Vec<usize>),
    Scores(Vec<i64>),
    Unsupported,
}
fn key(mut id:usize,mask:usize,n:usize)->usize {
    let mut result=0;let mut radix=1;
    for a in (0..6).rev(){
        let v=id%n;id/=n;
        if mask&(1<<a)!=0{result+=v*radix;radix*=n;}
    }
    result
}
// Embed each intersection marginal in one of the original four observers.
// Every resulting candidate correction is the sum of its four row weights.
fn weights(n:usize,x:&[i64],work:&mut ProjectionWork)->Vec<i64>{
    let m=n*n;let size=m*m*m;let mut w=vec![0;4*m*m];
    for (s,sign) in TERMS{
        let width=n.pow(s.count_ones());
        let mut sums=vec![0i64;width];
        for (id,&v) in x.iter().enumerate(){
            sums[key(id,s,n)]+=v;work.marginal_slots+=1;
        }
        let family=OBS.iter().position(|&t|s&t==s).unwrap();
        let t=OBS[family];
        // Decode a four-coordinate row key into the full six-axis address.
        for q in 0..m*m{
            let mut source=q;let mut id=0;let mut radix=1;
            for a in (0..6).rev(){
                if t&(1<<a)!=0{id+=(source%n)*radix;source/=n;}
                radix*=n;
            }
            w[family*m*m+q]+=sign*(width as i64)*sums[key(id,s,n)];
            work.marginal_slots+=1;
        }
    }
    debug_assert_eq!(x.len(),size);
    w
}
fn interval(t:&Topology,live:&[bool],uncovered:&[bool],w:&[i64],
            work:&mut ProjectionWork)->Option<(i128,i128,i128,Vec<i128>)>{
    if live.len()!=t.cols.len()||uncovered.len()!=t.rows.len()||w.len()!=uncovered.len(){return None;}
    if w.iter().zip(uncovered).any(|(&v,&u)|!u&&v!=0){return None;}
    let rhs=w.iter().map(|&v|v as i128).sum();
    let mut lo=0;let mut hi=0;let mut a=vec![0i128;live.len()];
    for (i,&v) in live.iter().enumerate(){
        work.interval_slots+=1;
        if !v{continue;}
        if t.cols[i].iter().any(|&q|!uncovered[q]){return None;}
        a[i]=t.cols[i].iter().map(|&q|w[q] as i128).sum();
        lo+=a[i].min(0);hi+=a[i].max(0);
    }
    Some((rhs,lo,hi,a))
}
fn inside(rhs:i128,lo:i128,hi:i128)->bool{lo<=rhs&&rhs<=hi}

fn replay(t:&Topology,live:&[bool],uncovered:&[bool],cert:&BoxCertificate,
          work:&mut ProjectionWork)->bool{
    let Some((rhs,lo,hi,a))=interval(t,live,uncovered,&cert.weights,work) else{return false;};
    match cert.deduction{
        Deduction::Contradiction=>!inside(rhs,lo,hi),
        Deduction::Force{candidate,value}=>{
            if !live.get(candidate).copied().unwrap_or(false){return false;}
            let v=a[candidate];let other=if value{0}else{v};
            !inside(rhs,lo-v.min(0)+other,hi-v.max(0)+other)
        }
    }
}
pub fn verify_box(order:usize,live:&[bool],uncovered:&[bool],cert:&BoxCertificate)->bool{
    let Ok(t)=Topology::new(order)else{return false;};
    replay(&t,live,uncovered,cert,&mut ProjectionWork::default())
}

/// Exact positive lower bound on squared residual energy over the real box:
/// E >= gap^2 / norm_squared. Store the unsquared gap to avoid overflow.
#[derive(Debug,Clone,PartialEq,Eq)]
pub struct BoxEnergyBound {pub gap:u128,pub norm_squared:u128}

pub fn box_energy_bound(order:usize,live:&[bool],uncovered:&[bool],cert:&BoxCertificate)
    ->Option<BoxEnergyBound>{
    if cert.deduction!=Deduction::Contradiction{return None;}
    let t=Topology::new(order).ok()?;
    let (rhs,lo,hi,_)=interval(&t,live,uncovered,&cert.weights,&mut ProjectionWork::default())?;
    let gap=if rhs<lo{(lo-rhs) as u128}else if rhs>hi{(rhs-hi) as u128}else{return None;};
    let mut norm_squared=0u128;
    for &w in &cert.weights{
        let v=(w as i128).unsigned_abs();
        norm_squared=norm_squared.checked_add(v.checked_mul(v)?)?;
    }
    if norm_squared==0{return None;}
    Some(BoxEnergyBound{gap,norm_squared})
}

pub(crate) fn project(t:&Topology,order:usize,live:&[bool],fixed:&[bool],rounds:u64)
    ->(ProjectionOutcome,ProjectionWork){
    let mut work=ProjectionWork::default();
    let m=t.side;let size=t.cols.len();
    if order>4||rounds==0||live.len()!=size||fixed.len()!=size{
        return (ProjectionOutcome::Unsupported,work);
    }
    let mut uncovered=vec![true;t.rows.len()];
    for (i,&v) in fixed.iter().enumerate(){
        if !v{continue;}
        if live[i]||t.cols[i].iter().any(|&q|!uncovered[q]){
            return (ProjectionOutcome::Unsupported,work);
        }
        for q in t.cols[i]{uncovered[q]=false;}
    }
    if live.iter().enumerate().any(|(i,&v)|v&&t.cols[i].iter().any(|&q|!uncovered[q])){
        return (ProjectionOutcome::Unsupported,work);
    }
    let scale=4096*m as i64;let center=scale/m as i64;
    let mut x:Vec<i64>=(0..size).map(|i|if fixed[i]{scale}else if live[i]{center}else{0}).collect();
    for _ in 0..rounds.min(64){
        work.rounds+=1;
        let z:Vec<i64>=x.iter().map(|&v|v-center).collect();
        let full=weights(order,&z,&mut work);
        let mut masked=full.clone();
        for (q,w) in masked.iter_mut().enumerate(){if !uncovered[q]{*w=0;}}
        let (rhs,lo,hi,a)=interval(t,live,&uncovered,&masked,&mut work).unwrap();
        let mut deduction=None;
        if !inside(rhs,lo,hi){deduction=Some(Deduction::Contradiction);}
        else{
            for (i,&v) in live.iter().enumerate(){
                work.interval_slots+=1;
                if !v{continue;}
                let ai=a[i];let l=lo-ai.min(0);let h=hi-ai.max(0);
                let zero=inside(rhs,l,h);let one=inside(rhs,l+ai,h+ai);
                if zero!=one{deduction=Some(Deduction::Force{candidate:i,value:one});break;}
            }
        }
        if let Some(deduction)=deduction{
            let cert=BoxCertificate{weights:masked,deduction};
            assert!(replay(t,live,&uncovered,&cert,&mut work));
            work.certificates+=1;
            return (ProjectionOutcome::Certified(cert),work);
        }
        let mut next=vec![0i64;size];let denom=size as i64;
        for i in 0..size{
            work.correction_slots+=1;
            let v=t.cols[i].iter().map(|&q|full[q]).sum::<i64>();
            let rounded=v.signum()*((v.abs()+denom/2)/denom);
            next[i]=if fixed[i]{scale}else if live[i]{(x[i]-rounded).clamp(0,scale)}else{0};
        }
        let mut board=vec![0usize;m*m];let mut valid=true;
        for cell in 0..m*m{
            let mut best=None;
            for d in 0..m{
                let i=cell*m+d;work.proposal_slots+=1;
                if !fixed[i]&&!live[i]{continue;}
                if best.map_or(true,|j:usize|next[i]>next[j]){best=Some(i);}
            }
            if let Some(i)=best{board[cell]=i%m+1;}else{valid=false;break;}
        }
        if valid&&super::verify(order,&vec![0;m*m],&board)
            && fixed.iter().enumerate().all(|(i,&v)|!v||board[i/m]==i%m+1){
            return (ProjectionOutcome::Witness(board),work);
        }
        if x==next{break;}
        x=next;
    }
    (ProjectionOutcome::Scores(x),work)
}
pub fn project_masked(order:usize,live:&[bool],fixed:&[bool],rounds:u64)
    ->(ProjectionOutcome,ProjectionWork){
    if order>4{return (ProjectionOutcome::Unsupported,ProjectionWork::default());}
    let Ok(t)=Topology::new(order)else{return (ProjectionOutcome::Unsupported,ProjectionWork::default());};
    project(&t,order,live,fixed,rounds)
}

#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn projector_fixes_solution(){
        for n in [2usize,3,4]{
            let t=Topology::new(n).unwrap();let m=t.side;
            let mut x=vec![-1;t.cols.len()];
            for r in 0..m{for c in 0..m{x[(r*m+c)*m+(r*n+r/n+c)%m]=m as i64-1;}}
            assert!(weights(n,&x,&mut ProjectionWork::default()).iter().all(|&w|w==0));
        }
    }
    #[test]
    fn signed_bound_replay(){
        let t=Topology::new(2).unwrap();let mut live=vec![true;64];
        for &i in &t.rows[0]{live[i]=false;}
        let fixed=vec![false;64];
        let (result,_)=project(&t,2,&live,&fixed,24);
        let ProjectionOutcome::Certified(c)=result else{panic!("expected contradiction");};
        assert_eq!(c.deduction,Deduction::Contradiction);
        assert!(verify_box(2,&live,&vec![true;64],&c));
        let bound=box_energy_bound(2,&live,&vec![true;64],&c).unwrap();
        assert!(bound.gap>0&&bound.norm_squared>0);
        assert!(!verify_box(2,&vec![true;64],&vec![true;64],&c));
    }
}
