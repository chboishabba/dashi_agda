//! Non-backtracking squarefree frontier coefficient propagation.
//! Each cell factor is multiplied once per layer. Expired internal rows
//! are checked and forgotten; equal remaining keys merge immediately.
//! Positive support is accumulated before saturation, not recovered from
//! the first two witnesses. Exponential frontier width remains possible.
use super::*;
use std::collections::BTreeMap;
pub(super) type Key=[u64;6];
pub(super) type Support=[u64;12];
fn set(k:&mut Key,i:usize){k[i/64]|=1u64<<(i%64);}
pub(super) fn test(k:&Key,i:usize)->bool{k[i/64]&(1u64<<(i%64))!=0}
fn mark(k:&mut Support,i:usize){k[i/64]|=1u64<<(i%64);}
pub(super) fn union(a:&mut Support,b:&Support){for j in 0..12{a[j]|=b[j];}}
#[derive(Debug,Clone,PartialEq,Eq)]
pub(super) struct Coeff{pub(super) ws:Witnesses,pub(super) support:Support}
pub(super) type Layer=BTreeMap<Key,Coeff>;
pub(super) type Relation=BTreeMap<u128,Coeff>;
const STATE_CAP:usize=50_000;
pub(super) fn charge(left:&mut u64)->Option<()>{*left=left.checked_sub(1)?;Some(())}

// Shared contraction of a fixed partition of candidates into fibres.
// Each fibre contributes exactly one candidate; all other incidences
// become occupancy coordinates. Required internal rows expire.
pub(super) fn region_layer(t:&Topology,s:&Residual,cells:&[usize],required:&[usize],
                           left:&mut u64,w:&mut Work)->Option<Layer>{
    let h=t.side*t.side;
    let mut last=vec![None;4*h];
    let mut factors=Vec::new();
    for (step,&q) in cells.iter().enumerate(){
        let mut factor=Vec::new();
        for &i in &t.rows[q]{
            charge(left)?;w.transfer_factor_slots+=1;
            if !s.live[i]{continue;}
            let mut key=[0;6];
            for p in t.cols[i].iter().copied().filter(|&p|p!=q){set(&mut key,p);last[p]=Some(step);}
            factor.push((i,key));
        }
        if factor.is_empty(){return Some(BTreeMap::new());}
        factors.push(factor);
    }
    let mut expiry=vec![[0;6];cells.len()];
    for &q in required{
        charge(left)?;w.transfer_factor_slots+=1;
        if q>=4*h||!s.uncovered[q]{return None;}
        let Some(k)=last[q]else{return Some(BTreeMap::new());};
        set(&mut expiry[k],q);
    }
    let mut layer=Layer::new();
    layer.insert([0;6],Coeff{ws:vec![vec![]],support:[0;12]});
    for (step,factor) in factors.iter().enumerate(){
        let mut next=Layer::new();
        w.transfer_layers+=1;
        for (key,coeff) in &layer{
            for &(i,mask) in factor{
                charge(left)?;w.transfer_transitions+=1;
                if (0..6).any(|j|key[j]&mask[j]!=0){continue;}
                let mut k=[0;6];
                for j in 0..6{k[j]=key[j]|mask[j];}
                if (0..6).any(|j|k[j]&expiry[step][j]!=expiry[step][j]){continue;}
                for j in 0..6{k[j]&=!expiry[step][j];}
                w.transfer_accepted+=1;
                if let Some(old)=next.get_mut(&k){
                    w.transfer_merges+=1;
                    union(&mut old.support,&coeff.support);mark(&mut old.support,i);
                    if old.ws.len()<2{plus(&mut old.ws,prepend(coeff.ws.clone(),i));}
                }else{
                    if next.len()>=STATE_CAP{return None;}
                    let mut support=coeff.support;mark(&mut support,i);
                    next.insert(k,Coeff{ws:prepend(coeff.ws.clone(),i),support});
                }
                w.transfer_peak_states=w.transfer_peak_states.max((layer.len()+next.len()) as u64);
            }
        }
        layer=next;
        if layer.is_empty(){break;}
    }
    Some(layer)
}
fn local_relation(t:&Topology,s:&Residual,order:usize,b:usize,reverse:bool,left:&mut u64,w:&mut Work)
    ->Option<Relation>{
    let n=t.side;let h=n*n;
    let mut cells:Vec<usize>=(b*order*n..(b+1)*order*n).filter(|&q|s.uncovered[q]).collect();
    if reverse{cells.reverse();}
    let required:Vec<usize>=(h..4*h).filter(|&q|s.uncovered[q]&&band::region(t,q,order)==Some(b)).collect();
    let layer=region_layer(t,s,&cells,&required,left,w)?;
    let mut out=Relation::new();
    for (key,c) in layer{
        charge(left)?;w.transfer_factor_slots+=1;
        let mut mask=0u128;
        for q in 0..4*h{
            if test(&key,q){
                if !(2*h..3*h).contains(&q){return None;}
                mask|=1u128<<(q-2*h);
            }
        }
        if out.insert(mask,c).is_some(){return None;}
    }
    Some(out)
}
fn compile(t:&Topology,s:&Residual,order:usize,reverse:bool,left:&mut u64,w:&mut Work)
    ->Option<Vec<Relation>>{
    if !(1..=3).contains(&order){return None;}
    let mut out=Vec::new();
    for b in 0..order{
        let relation=local_relation(t,s,order,b,reverse,left,w)?;
        w.transfer_keys+=relation.len() as u64;
        out.push(relation);
    }
    Some(out)
}
pub(super) fn tables(rs:&[Relation])->Vec<band::Table>{
    rs.iter().map(|r|r.iter().map(|(&k,v)|(k,v.ws.clone())).collect()).collect()
}
pub(super) fn evaluate(t:&Topology,s:&Residual,rs:&[Relation],ts:&[band::Table],left:&mut u64,w:&mut Work)
    ->Option<(Witnesses,Support)>{
    let refs:Vec<&Relation>=rs.iter().collect();
    evaluate_refs(t,s,&refs,ts,left,w)
}
pub(super) fn evaluate_refs(t:&Topology,s:&Residual,rs:&[&Relation],ts:&[band::Table],left:&mut u64,w:&mut Work)
    ->Option<(Witnesses,Support)>{
    let mut ws=Vec::new();let mut support=[0;12];
    band::compatible(ts,band::boundary(t,s),left,w,|keys|{
        let mut local=vec![vec![]];
        for &(b,k) in keys{
            union(&mut support,&rs[b][&k].support);
            if ws.len()<2{local=times(&local,&ts[b][&k]);}
        }
        plus(&mut ws,local);
        true // support consumer requires ALL productive keys
    })?;
    Some((ws,support))
}
pub(super) fn produce(t:&Topology,s:&Residual,order:usize,left:&mut u64,w:&mut Work)
    ->Option<(band::BandProof,Witnesses,Support)>{
    let rs=compile(t,s,order,false,left,w)?;
    let ts=tables(&rs);
    let (ws,support)=evaluate(t,s,&rs,&ts,left,w)?;
    Some((band::BandProof{tables:ts},ws,support))
}
pub(super) fn replay(t:&Topology,s:&Residual,order:usize,p:&band::BandProof,left:&mut u64,w:&mut Work)
    ->Option<(Witnesses,Support)>{
    let rs=compile(t,s,order,true,left,w)?;
    if rs.len()!=p.tables.len(){return None;}
    for (b,(r,tab)) in rs.iter().zip(&p.tables).enumerate(){
        if r.len()!=tab.len(){return None;}
        let local=band::sub(t,s,order,b);
        for (&key,ws) in tab{
            charge(left)?;w.transfer_replay_keys+=1;
            if !(1..=2).contains(&ws.len())||r.get(&key)?.ws.len()!=ws.len(){return None;}
            let mut seen=Vec::new();
            for v in ws{
                if !band::local_witness(t,&local,key,v){return None;}
                let mut v=v.clone();v.sort_unstable();
                if seen.contains(&v){return None;}seen.push(v);
            }
        }
    }
    evaluate(t,s,&rs,&p.tables,left,w)
}

#[derive(Debug,Clone,PartialEq,Eq)]
pub struct TransferReport{
    pub status:Status,pub witnesses:Vec<Vec<usize>>,pub support:Vec<bool>,
    pub proof:Option<Proof>,pub work:Work,
}
pub(super) fn unresolved(w:Work)->TransferReport{
    TransferReport{status:Status::BudgetExhausted,witnesses:vec![],support:vec![],proof:None,work:w}
}
// Exact local key: the authoritative live candidates and uncovered
// internal rows of THIS band, in original incidence order. Global target
// column-digit bits are not part of this key: they are used at join time.
// A change to any other band can reuse this relation only if this key
// remains literally equal. Two immutable entries per band permit rollback.
#[derive(Debug,Clone,PartialEq,Eq)]
struct LocalKey { live:Vec<bool>, internal:Vec<bool> }
struct Cached { key:LocalKey, relation:std::sync::Arc<Relation> }
pub struct TransferSession { order:usize, bands:Vec<Vec<Cached>> }
impl TransferSession {
    pub fn new(order:usize)->Result<Self,InputError>{
        if !(1..=3).contains(&order){return Err(InputError::UnsupportedOrder);}
        Ok(Self{order,bands:(0..order).map(|_|Vec::new()).collect()})
    }
    pub fn solve(&mut self,clues:&[usize],budget:u64)->Result<TransferReport,InputError>{
        solve_with(self.order,clues,budget,Some(self))
    }
    fn acquire(&mut self,t:&Topology,s:&Residual,left:&mut u64,w:&mut Work)
        ->Option<(band::BandProof,Witnesses,Support)>{
        let mut relations=Vec::new();
        for b in 0..self.order{
            let local=band::sub(t,s,self.order,b);
            let key=LocalKey{live:local.live,internal:local.uncovered};
            let slots=key.live.len()+key.internal.len();
            *left=left.checked_sub(slots as u64)?;
            w.transfer_cache_slots+=slots as u64;
            let entries=&mut self.bands[b];
            let mut hit=None;
            for (j,e) in entries.iter().enumerate(){
                *left=left.checked_sub(slots as u64)?;
                w.transfer_cache_slots+=slots as u64;
                if e.key==key{hit=Some(j);break;}
            }
            if let Some(j)=hit{
                let e=entries.remove(j);
                relations.push(e.relation.clone());
                entries.push(e);w.transfer_cache_hits+=1;
                continue;
            }
            w.transfer_cache_misses+=1;
            let forward=local_relation(t,s,self.order,b,false,left,w)?;
            let backward=local_relation(t,s,self.order,b,true,left,w)?;
            if forward.len()!=backward.len(){return None;}
            for (k,v) in &forward{
                charge(left)?;w.transfer_replay_keys+=1;
                let r=backward.get(k)?;
                if r.ws.len()!=v.ws.len()||r.support!=v.support{return None;}
            }
            let relation=std::sync::Arc::new(forward);
            if entries.len()==2{entries.remove(0);w.transfer_cache_evictions+=1;}
            entries.push(Cached{key,relation:relation.clone()});
            relations.push(relation);
        }
        let refs:Vec<&Relation>=relations.iter().map(|r|r.as_ref()).collect();
        let ts:Vec<band::Table>=refs.iter().map(|r|r.iter().map(|(&k,v)|(k,v.ws.clone())).collect()).collect();
        let (ws,support)=evaluate_refs(t,s,&refs,&ts,left,w)?;
        Some((band::BandProof{tables:ts},ws,support))
    }
}

/// No speculative search or fallback: deterministic singleton prefix,
/// forward coefficient contraction, reverse-order replay, all-support join.
/// A bounded refusal returns no support conclusions.
pub fn solve_transfer(order:usize,clues:&[usize],budget:u64)->Result<TransferReport,InputError>{
    solve_with(order,clues,budget,None)
}
fn solve_with(order:usize,clues:&[usize],budget:u64,mut session:Option<&mut TransferSession>)->Result<TransferReport,InputError>{
    solve_terminal(order,clues,budget,|t,s,left,w|{
        let (p,ws,bits)=if let Some(cache)=session.as_deref_mut(){
            cache.acquire(t,s,left,w)?
        }else{
            let (p,ws,bits)=produce(t,s,order,left,w)?;
            let (checked,checked_bits)=replay(t,s,order,&p,left,w)?;
            if checked!=ws||checked_bits!=bits{return None;}
            (p,ws,bits)
        };
        Some((Node::Transfer(p),ws,bits))
    })
}
pub(super) fn solve_terminal<F>(order:usize,clues:&[usize],mut budget:u64,mut acquire:F)->Result<TransferReport,InputError>
where F:FnMut(&Topology,&Residual,&mut u64,&mut Work)->Option<(Node,Witnesses,Support)>{
    let n=side_for(order)?;validate(n,clues)?;
    if order>3{return Err(InputError::UnsupportedOrder);}
    let t=Topology::new(order)?;let mut w=Work::default();
    let Some((mut s,mut fixed))=clues_root(&t,clues,&mut w)else{
        return Ok(TransferReport{status:Status::Unsatisfiable,witnesses:vec![],support:vec![false;t.cols.len()],proof:Some(Proof{nodes:vec![],root:0}),work:w});
    };
    let mut prefix=Vec::new();
    let (terminal,ws,support)=loop{
        if charge(&mut budget).is_none(){return Ok(unresolved(w));}
        match s.best(&t,&mut w){
            None=>break (Node::Done,vec![vec![]],[0;12]),
            Some((q,v)) if v.is_empty()=>break (Node::Dead(q),vec![],[0;12]),
            Some((q,v)) if v.len()==1=>{
                let i=v[0];prefix.push((q,i));fixed.push(i);
                s=s.choose(&t,i,&mut w).expect("singleton");
            }
            Some(_)=>{
                let Some(result)=acquire(&t,&s,&mut budget,&mut w)else{return Ok(unresolved(w));};
                break result;
            }
        }
    };
    let witnesses=boards(order,clues,&fixed,ws).expect("transfer witness");
    let mut bits:Vec<bool>=(0..t.cols.len()).map(|i|support[i/64]&(1u64<<(i%64))!=0).collect();
    if !witnesses.is_empty(){for i in fixed{bits[i]=true;}}
    let mut nodes=vec![terminal];
    for (q,i) in prefix.into_iter().rev(){let child=nodes.len()-1;nodes.push(Node::Branch{fibre:q,edges:vec![(i,child)]});}
    let root=nodes.len()-1;
    Ok(TransferReport{status:status(&witnesses),witnesses,support:bits,proof:Some(Proof{nodes,root}),work:w})
}

/// Replay the full support consumer from the serialized terminal proof.
/// Only a forced singleton prefix and one transfer terminal are allowed.
/// This deliberately rejects speculative branch, split and legacy band
/// nodes, whose capped witnesses are not a full-support certificate.
pub fn verify_transfer_support(order:usize,clues:&[usize],p:&Proof,mut budget:u64)
    ->Option<(Status,Vec<Vec<usize>>,Vec<bool>)>{
    let n=side_for(order).ok()?;validate(n,clues).ok()?;
    if order>3{return None;}
    let t=Topology::new(order).ok()?;
    if !reverse_incidence(&t,order){return None;}
    let mut w=Work::default();
    let Some((mut s,mut fixed))=receiver_root(&t,clues)else{
        return (p.nodes.is_empty()&&p.root==0).then(||(Status::Unsatisfiable,vec![],vec![false;t.cols.len()]));
    };
    if p.nodes.is_empty()||p.root!=p.nodes.len()-1||p.nodes.len()>n*n+1{return None;}
    let mut id=p.root;
    let (ws,support)=loop{
        charge(&mut budget)?;
        match p.nodes.get(id)?{
            Node::Branch{fibre,edges}=>{
                if edges.len()!=1||!s.uncovered.get(*fibre).copied().unwrap_or(false){return None;}
                let (i,child)=edges[0];
                if child.checked_add(1)?!=id||receiver_choices(&t,&s,*fibre,&mut w)!=vec![i]{return None;}
                s=receiver_select(&t,&s,i,&mut w)?;fixed.push(i);id=child;
            }
            Node::Done if id==0=>{
                if s.uncovered.iter().any(|&v|v)||s.live.iter().any(|&v|v){return None;}
                break (vec![vec![]],[0;12]);
            }
            Node::Dead(q) if id==0=>{
                if !s.uncovered.get(*q).copied().unwrap_or(false)||!receiver_choices(&t,&s,*q,&mut w).is_empty(){return None;}
                break (vec![],[0;12]);
            }
            Node::Transfer(tab) if id==0=>break replay(&t,&s,order,tab,&mut budget,&mut w)?,
            Node::Regional(tab) if id==0=>break super::regional::replay(&t,&s,order,tab,&mut budget,&mut w)?,
            Node::QuadraticRegional(tab) if id==0=>break super::quadratic::replay(&t,&s,order,tab,&mut budget,&mut w)?,
            _=>return None,
        }
    };
    let witnesses=boards(order,clues,&fixed,ws)?;
    let mut bits:Vec<bool>=(0..t.cols.len()).map(|i|support[i/64]&(1u64<<(i%64))!=0).collect();
    if !witnesses.is_empty(){for i in fixed{bits[i]=true;}}
    Some((status(&witnesses),witnesses,bits))
}

#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn hard_no_speculative_search(){
        let clues:Vec<usize>=b"100007090030020008009600500005300900010080002600004000300000010040000007007000300".iter().map(|&d|(d-b'0')as usize).collect();
        let r=solve_transfer(3,&clues,10_000_000).unwrap();
        assert_eq!(r.status,Status::Unique);
        assert_eq!(r.support.iter().filter(|&&v|v).count(),81);
        assert!(r.work.transfer_merges>0);
        let p=r.proof.unwrap();
        assert!(p.nodes.iter().any(|n|matches!(n,Node::Transfer(_))));
        let wire=p.encode().unwrap();
        let decoded=Proof::decode(&wire).unwrap();
        assert_eq!(verify_proof(3,&clues,&decoded,10_000_000),Some((r.status,r.witnesses.clone())));
        assert_eq!(verify_transfer_support(3,&clues,&decoded,10_000_000),Some((r.status,r.witnesses,r.support)));
    }
    #[test]
    fn cached_exact_revision_and_rollback(){
        let mut session=TransferSession::new(2).unwrap();
        let a=[0;16];let mut b=a;b[0]=1;
        let r=session.solve(&a,1_000_000).unwrap();
        assert_eq!(r.status,Status::Multiple);
        let s=session.solve(&a,1_000_000).unwrap();
        assert_eq!(s.work.transfer_cache_hits,2);
        assert_eq!(s.work.transfer_transitions,0);
        let changed=session.solve(&b,1_000_000).unwrap();
        let reference=solve_transfer(2,&b,1_000_000).unwrap();
        assert_eq!(changed.status,reference.status);assert_eq!(changed.support,reference.support);
        let reopened=session.solve(&a,1_000_000).unwrap();
        assert_eq!(reopened.work.transfer_cache_hits,2);
        assert_eq!(reopened.support,r.support);
        let proof=reopened.proof.unwrap();
        assert_eq!(verify_transfer_support(2,&a,&proof,1_000_000),Some((reopened.status,reopened.witnesses,reopened.support)));
    }
    #[test]
    fn support_and_budget(){
        let r=solve_transfer(2,&[0;16],1_000_000).unwrap();
        assert_eq!(r.status,Status::Multiple);assert!(r.support.iter().all(|&v|v));
        let r=solve_transfer(2,&[0;16],0).unwrap();
        assert_eq!(r.status,Status::BudgetExhausted);assert!(r.proof.is_none()&&r.support.is_empty());
        let clues:Vec<usize>=b"1003200000000000".iter().map(|&d|(d-b'0')as usize).collect();
        let r=solve_transfer(2,&clues,1_000_000).unwrap();
        assert_eq!(r.support.iter().filter(|&&v|v).count(),30);assert!(r.support[59]);
    }
}
