//! Exact band boundary tables. Only column-digit fibres cross horizontal
//! band boundaries. All other constraints are enforced inside the band.
//! Cap multiplicities at two, retaining actual distinct local witnesses.
use super::*;
pub type Table=BTreeMap<u128,Vec<Vec<usize>>>;
#[derive(Debug,Clone,PartialEq,Eq)]
pub struct BandProof {pub tables:Vec<Table>}

pub(super) fn region(t:&Topology,q:usize,order:usize)->Option<usize>{
    let m=t.side;let m2=m*m;
    if q<2*m2{Some((q%m2)/(m*order))}
    else if q<3*m2{None}
    else{Some((q-3*m2)/(m*order))}
}
fn bit(t:&Topology,i:usize)->u128{1u128<<(t.cols[i][2]-2*t.side*t.side)}
pub(super) fn boundary(t:&Topology,s:&Residual)->u128{
    let m2=t.side*t.side;
    (0..m2).fold(0,|a,q|if s.uncovered[2*m2+q]{a|(1u128<<q)}else{a})
}
pub(super) fn sub(t:&Topology,s:&Residual,order:usize,b:usize)->Residual{
    let mut u=s.uncovered.clone();
    for (q,v) in u.iter_mut().enumerate(){*v&=region(t,q,order)==Some(b);}
    let live=s.live.iter().enumerate().map(|(i,&v)|v&&region(t,t.cols[i][0],order)==Some(b)).collect();
    Residual{live,uncovered:u}
}
fn pay(left:&mut u64,w:&mut Work)->Option<()>{
    if *left==0{return None;}*left-=1;w.band_visits+=1;Some(())
}
fn insert(tab:&mut Table,mask:u128,chosen:&[usize],w:&mut Work)->Option<()>{
    if w.band_witnesses>=100_000{return None;}
    let v=tab.entry(mask).or_default();
    if v.len()<2{let mut a=chosen.to_vec();a.sort_unstable();v.push(a);w.band_witnesses+=1;}
    Some(())
}
// Producer: minimum-support local exact-cover enumeration. Column-digit
// coordinates are secondary (at most once), included in boundary mask.
fn enumerate(t:&Topology,s:&Residual,mask:u128,chosen:&mut Vec<usize>,
             tab:&mut Table,left:&mut u64,w:&mut Work)->Option<()>{
    pay(left,w)?;
    let Some((q,choices))=s.best(t,w)else{insert(tab,mask,chosen,w)?;return Some(());};
    for i in choices{
        let mut next=s.clone();w.mask_slots+=(s.live.len()+s.uncovered.len()) as u64;
        for k in t.cols[i]{
            next.uncovered[k]=false;
            for &j in &t.rows[k]{next.live[j]=false;w.incidence_slots+=1;}
        }
        let b=bit(t,i);debug_assert_eq!(mask&b,0);
        chosen.push(i);
        enumerate(t,&next,mask|b,chosen,tab,left,w)?;
        chosen.pop();
    }
    let _=q;Some(())
}
// One join traversal is shared by the count and all-support consumers.
// Returning false stops only a consumer whose result is already complete.
pub(super) fn compatible<F>(tables:&[Table],full:u128,left:&mut u64,w:&mut Work,mut accept:F)->Option<()>
where F:FnMut(&[(usize,u128)])->bool{
    if tables.iter().any(Table::is_empty){return Some(());}
    let mut order:Vec<usize>=(0..tables.len()).collect();
    order.sort_by_key(|&i|tables[i].len());
    match order.len(){
        1=>{
            pay(left,w)?;w.band_join_checks+=1;
            if tables[order[0]].contains_key(&full){accept(&[(order[0],full)]);}
        },
        2=>for &a in tables[order[0]].keys(){
            pay(left,w)?;w.band_join_checks+=1;
            if a&!full!=0{continue;}
            let b=full^a;
            if tables[order[1]].contains_key(&b)&&!accept(&[(order[0],a),(order[1],b)]){break;}
        },
        3=>for &a in tables[order[0]].keys(){
            for &b in tables[order[1]].keys(){
                pay(left,w)?;w.band_join_checks+=1;
                if a&b!=0||(a|b)&!full!=0{continue;}
                let c=full^(a|b);
                if tables[order[2]].contains_key(&c)&&
                    !accept(&[(order[0],a),(order[1],b),(order[2],c)]){return Some(());}
            }
        },
        _=>return None,
    }
    Some(())
}
fn join(tables:&[Table],full:u128,left:&mut u64,w:&mut Work)->Option<Witnesses>{
    let mut out=Vec::new();
    compatible(tables,full,left,w,|keys|{
        let mut ws=vec![vec![]];
        for &(b,key) in keys{ws=times(&ws,&tables[b][&key]);}
        plus(&mut out,ws);out.len()<2
    })?;
    Some(out)
}
pub(super) fn produce(t:&Topology,s:&Residual,order:usize,left:&mut u64,w:&mut Work)
    ->Option<(BandProof,Witnesses)>{
    if !(1..=3).contains(&order){return None;}
    let mut tables=Vec::new();
    for b in 0..order{
        let mut tab=Table::new();
        enumerate(t,&sub(t,s,order,b),0,&mut Vec::new(),&mut tab,left,w)?;
        w.band_keys+=tab.len() as u64;
        tables.push(tab);
    }
    let ws=join(&tables,boundary(t,s),left,w)?;
    Some((BandProof{tables},ws))
}

// Independent enumerator: select one candidate per uncovered CELL,
// enforce disjointness against all four original constraints, and check
// all internal obligations at the leaf. It does not use producer MRV
// fibre selection, mask transition, or its stored table.
fn cell_enum(t:&Topology,s:&Residual,cells:&[usize],at:usize,used:&mut [bool],
             mask:u128,chosen:&mut Vec<usize>,tab:&mut Table,left:&mut u64,w:&mut Work)->Option<()>{
    pay(left,w)?;
    if at==cells.len(){
        if s.uncovered.iter().enumerate().all(|(q,&v)|!v||used[q]){
            insert(tab,mask,chosen,w)?;
        }
        return Some(());
    }
    for &i in &t.rows[cells[at]]{
        w.fibre_slots+=1;
        if !s.live[i]||t.cols[i].iter().any(|&q|used[q]){continue;}
        for q in t.cols[i]{used[q]=true;}
        chosen.push(i);
        cell_enum(t,s,cells,at+1,used,mask|bit(t,i),chosen,tab,left,w)?;
        chosen.pop();
        for q in t.cols[i]{used[q]=false;}
    }
    Some(())
}
pub(super) fn local_witness(t:&Topology,s:&Residual,mask:u128,v:&[usize])->bool{
    let mut used=vec![false;t.rows.len()];let mut actual=0;
    for &i in v{
        if !s.live.get(i).copied().unwrap_or(false)||t.cols[i].iter().any(|&q|used[q]){return false;}
        for q in t.cols[i]{used[q]=true;}actual|=bit(t,i);
    }
    actual==mask&&s.uncovered.iter().enumerate().all(|(q,&u)|!u||used[q])
}
pub(super) fn replay(t:&Topology,s:&Residual,order:usize,p:&BandProof,left:&mut u64,w:&mut Work)->Option<Witnesses>{
    if !(1..=3).contains(&order)||p.tables.len()!=order{return None;}
    for (b,table) in p.tables.iter().enumerate(){
        let local=sub(t,s,order,b);let mut actual=Table::new();
        let mut cells:Vec<usize>=(0..t.side*t.side).filter(|&q|local.uncovered[q]).collect();
        cells.sort_by_key(|&q|t.rows[q].iter().filter(|&&i|local.live[i]).count());
        cell_enum(t,&local,&cells,0,&mut vec![false;t.rows.len()],0,&mut Vec::new(),&mut actual,left,w)?;
        if actual.len()!=table.len(){return None;}
        for (&key,ws) in table{
            if !(1..=2).contains(&ws.len())||actual.get(&key)?.len()!=ws.len(){return None;}
            let mut seen=Vec::new();
            for v in ws{
                if !local_witness(t,&local,key,v){return None;}
                let mut canon=v.clone();canon.sort_unstable();
                if seen.contains(&canon){return None;}seen.push(canon);
            }
        }
    }
    join(&p.tables,boundary(t,s),left,w)
}

// The capped-count payload is NOT an all-support payload. Reopen only
// globally productive keys whose local count saturated at two.
fn reopen_cells(t:&Topology,s:&Residual,cells:&[usize],at:usize,used:&mut [bool],
                mask:u128,chosen:&mut Vec<usize>,needed:&std::collections::BTreeSet<u128>,
                support:&mut [bool],left:&mut u64,w:&mut Work)->Option<()>{
    pay(left,w)?;w.band_reopen_visits+=1;
    let mut possible=false;
    for &key in needed{
        pay(left,w)?;w.band_reopen_signature_checks+=1;
        if mask&!key==0{possible=true;break;}
    }
    if !possible{return Some(());}
    if at==cells.len(){
        if needed.contains(&mask)&&s.uncovered.iter().enumerate().all(|(q,&v)|!v||used[q]){
            for &i in chosen.iter(){support[i]=true;w.band_support_slots+=1;}
        }
        return Some(());
    }
    for &i in &t.rows[cells[at]]{
        w.fibre_slots+=1;
        if !s.live[i]||t.cols[i].iter().any(|&q|used[q]){continue;}
        for q in t.cols[i]{used[q]=true;}
        chosen.push(i);
        reopen_cells(t,s,cells,at+1,used,mask|bit(t,i),chosen,needed,support,left,w)?;
        chosen.pop();for q in t.cols[i]{used[q]=false;}
    }
    Some(())
}

fn support(t:&Topology,s:&Residual,order:usize,p:&BandProof,left:&mut u64,w:&mut Work)->Option<Vec<bool>>{
    use std::collections::BTreeSet;
    let mut productive:Vec<BTreeSet<u128>>=(0..order).map(|_|BTreeSet::new()).collect();
    compatible(&p.tables,boundary(t,s),left,w,|keys|{
        for &(b,key) in keys{productive[b].insert(key);}
        true // all compatible keys are necessary, even after finding two boards
    })?;
    let mut out=vec![false;t.cols.len()];
    for b in 0..order{
        let mut needed=BTreeSet::new();
        w.band_productive_keys+=productive[b].len() as u64;
        for &key in &productive[b]{
            let ws=&p.tables[b][&key];
            if ws.len()==1{
                for &i in &ws[0]{out[i]=true;w.band_support_slots+=1;}
            }else{needed.insert(key);}
        }
        if needed.is_empty(){continue;}
        let local=sub(t,s,order,b);
        let mut cells:Vec<usize>=(0..t.side*t.side).filter(|&q|local.uncovered[q]).collect();
        cells.sort_by_key(|&q|t.rows[q].iter().filter(|&&i|local.live[i]).count());
        reopen_cells(t,&local,&cells,0,&mut vec![false;t.rows.len()],0,&mut Vec::new(),
                     &needed,&mut out,left,w)?;
    }
    Some(out)
}

#[derive(Debug,Clone,PartialEq,Eq)]
pub struct SupportReport {
    pub status:Status,
    /// Full original candidate support, including clues and forced prefix.
    pub support:Vec<bool>,
    pub witnesses:Vec<Vec<usize>>,
    pub work:Work,
}

/// Whole-board support consumer, not just capped counting. Uses the same
/// boundary producer and independent table receiver. Every unreturned
/// support bit is false only after complete productive-key reopening.
/// None is budget/engineering refusal; it never asserts exclusion.
pub fn analyze_support(order:usize,clues:&[usize],mut budget:u64)
    ->Result<Option<SupportReport>,InputError>{
    let m=side_for(order)?;validate(m,clues)?;
    if order>3{return Err(InputError::UnsupportedOrder);}
    let t=Topology::new(order)?;let mut w=Work::default();
    let Some((mut s,mut fixed))=clues_root(&t,clues,&mut w)else{
        return Ok(Some(SupportReport{status:Status::Unsatisfiable,support:vec![false;t.cols.len()],witnesses:vec![],work:w}));
    };
    loop{
        let Some((_,v))=s.best(&t,&mut w)else{break;};
        if v.is_empty(){return Ok(Some(SupportReport{status:Status::Unsatisfiable,support:vec![false;t.cols.len()],witnesses:vec![],work:w}));}
        if v.len()!=1{break;}
        if budget==0{return Ok(None);}budget-=1;
        fixed.push(v[0]);s=s.choose(&t,v[0],&mut w).expect("singleton");
    }
    let Some((p,_))=produce(&t,&s,order,&mut budget,&mut w)else{return Ok(None);};
    let Some(ws)=replay(&t,&s,order,&p,&mut budget,&mut w)else{return Ok(None);};
    let Some(mut bits)=support(&t,&s,order,&p,&mut budget,&mut w)else{return Ok(None);};
    let witnesses=boards(order,clues,&fixed,ws).expect("verified joined witnesses");
    if !witnesses.is_empty(){for i in fixed{bits[i]=true;}}
    Ok(Some(SupportReport{status:status(&witnesses),support:bits,witnesses,work:w}))
}

#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn complete_support_is_not_two_witness_support(){
        let r=analyze_support(2,&[0;16],10_000_000).unwrap().unwrap();
        assert_eq!(r.status,Status::Multiple);
        assert!(r.support.iter().all(|&v|v)); // every candidate occurs in some empty-grid solution
        assert!(r.work.band_reopen_visits>0);
        let t=Topology::new(2).unwrap();
        let mut naive=vec![false;t.cols.len()];
        for b in &r.witnesses{for (cell,&d) in b.iter().enumerate(){naive[cell*4+d-1]=true;}}
        assert_ne!(naive,r.support);
        assert!(analyze_support(2,&[0;16],0).unwrap().is_none());
    }
    #[test]
    fn actual_cap_two_boundary_collision(){
        let clues:Vec<usize>=b"1003200000000000".iter().map(|&v|(v-b'0') as usize).collect();
        let got=analyze_support(2,&clues,10_000_000).unwrap().unwrap();
        assert_eq!(got.support.iter().filter(|&&v|v).count(),30);
        assert!(got.support[59]); // missing from the independent cap-two-only control
    }
    #[test]
    fn hard_band_geometry(){
        let t=Topology::new(3).unwrap();let mut w=Work::default();
        let clues:Vec<usize>=b"100007090030020008009600500005300900010080002600004000300000010040000007007000300".iter().map(|&d|(d-b'0') as usize).collect();
        let (mut s,mut fixed)=clues_root(&t,&clues,&mut w).unwrap();
        while let Some((_,v))=s.best(&t,&mut w){if v.len()!=1{break;}fixed.push(v[0]);s=s.choose(&t,v[0],&mut w).unwrap();}
        let (p,ws)=produce(&t,&s,3,&mut 1_000_000,&mut w).unwrap();
        assert_eq!(p.tables.iter().map(Table::len).collect::<Vec<_>>(),vec![136,250,6582]);
        assert_eq!(w.band_join_checks,34_000);
        assert_eq!(ws.len(),1);
        assert_eq!(replay(&t,&s,3,&p,&mut 10_000_000,&mut Work::default()),Some(ws.clone()));
        assert_eq!(boards(3,&clues,&fixed,ws).unwrap()[0][68],5);
        let mut bad=p.clone();bad.tables[0].pop_first();
        assert!(replay(&t,&s,3,&bad,&mut 10_000_000,&mut Work::default()).is_none());
    }
}
