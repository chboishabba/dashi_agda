//! DASHI exact-cover reference kernel. No uncharged spectral pruning.
//! Candidate order is (row, column, digit), all zero-based internally.
//! Input and witness boards use 0=blank, 1..=side for digits.
mod hall;
mod spectral;
pub mod masked;
pub mod phase;
pub mod projection;
pub mod conditional;
pub mod certified;
pub use certified::{solve_certified,solve_certified_banded,verify_proof,CertifiedReport};
pub use certified::transfer::{solve_transfer,verify_transfer_support,TransferReport,TransferSession};
pub use certified::character::{character_count,CharacterReport,CharacterWork};
pub use certified::regional::{solve_regional,solve_interface,selected_box_coefficient,RegionalSession};
pub use certified::quadratic::solve_quadratic_regional;
pub use spectral::{spectral_dimensions, spectral_energy, Spectrum};
pub use hall::HallWork;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InputError { UnsupportedOrder, WrongLength, InvalidDigit }

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Status { Unsatisfiable, Unique, Multiple, BudgetExhausted }

#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct Metrics {
    pub search_nodes: u64,
    pub forced: u64,
    pub branch_points: u64,
    pub branch_attempts: u64,
    pub clue_attempts: u64,
    pub constraint_scans: u64,
    pub candidate_scans: u64,
    pub support_updates: u64,
    pub removed: u64,
    pub restored: u64,
    pub hall: HallWork,
    pub separator: HallWork,
    pub masked: masked::MaskWork,
    pub projection: projection::ProjectionWork,
    pub conditional: conditional::ConditionalWork,
    pub conditional_removed: u64,
    pub conditional_forced: u64,
    pub projection_witnesses: u64,
    pub projection_orderings: u64,
    pub masked_snapshot_slots: u64,
    pub masked_forced: u64,
    pub masked_excluded: u64,
    pub masked_contradictions: u64,
    pub joint_fibre_scans: u64,
    pub joint_candidate_scans: u64,
    pub joint_incidence_checks: u64,
    pub joint_inclusions: u64,
    pub joint_removed: u64,
    pub joint_reopen_invalidations: u64,
    pub joint_reopen_incidence_slots: u64,
    pub joint_reopen_candidate_scans: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Report {
    pub status: Status,
    pub witnesses: Vec<Vec<usize>>,
    pub metrics: Metrics,
}

#[derive(Debug)]
struct Topology {
    side: usize,
    cols: Vec<[usize; 4]>,
    rows: Vec<Vec<usize>>,
    units: Vec<Vec<usize>>,
}

fn side_for(order: usize) -> Result<usize, InputError> {
    // Explicit engineering bound; the mathematics is not restricted to 81.
    if !(1..=9).contains(&order) { return Err(InputError::UnsupportedOrder); }
    Ok(order * order)
}

impl Topology {
    fn new(order: usize) -> Result<Self, InputError> {
        let side = side_for(order)?;
        let m = side * side;
        let mut cols = Vec::with_capacity(m * side);
        let mut rows = vec![Vec::with_capacity(side); 4 * m];
        for r in 0..side {
            for c in 0..side {
                for d in 0..side {
                    let b = (r / order) * order + c / order;
                    let q = [r * side + c, m + r * side + d,
                             2 * m + c * side + d, 3 * m + b * side + d];
                    let id = cols.len();
                    cols.push(q);
                    for k in q { rows[k].push(id); }
                }
            }
        }
        let mut units = vec![Vec::with_capacity(side); 3 * side];
        for r in 0..side {
            for c in 0..side {
                let b=(r/order)*order+c/order;
                for u in [r,side+c,2*side+b] { units[u].push(r*side+c); }
            }
        }
        Ok(Self { side, cols, rows, units })
    }
}

fn validate(side: usize, clues: &[usize]) -> Result<(), InputError> {
    if clues.len() != side * side { return Err(InputError::WrongLength); }
    if clues.iter().any(|&d| d > side) { return Err(InputError::InvalidDigit); }
    Ok(())
}

/// Independent witness receiver: does not trust the incidence or search state.
pub fn verify(order: usize, clues: &[usize], board: &[usize]) -> bool {
    let Ok(n) = side_for(order) else { return false; };
    if validate(n, clues).is_err() || validate(n, board).is_err() ||
       board.contains(&0) { return false; }
    if clues.iter().zip(board).any(|(&c, &d)| c != 0 && c != d) { return false; }
    let mut row = vec![false; n * n];
    let mut col = row.clone();
    let mut bx = row.clone();
    for r in 0..n {
        for c in 0..n {
            let d = board[r*n+c]-1;
            let b = (r/order)*order+c/order;
            let (i,j,k) = (r*n+d,c*n+d,b*n+d);
            if row[i] || col[j] || bx[k] { return false; }
            row[i]=true; col[j]=true; bx[k]=true;
        }
    }
    true
}

#[derive(Clone, Copy)]
struct Checkpoint { trail: usize, selected: usize }

struct State<'a> {
    topo: &'a Topology,
    live: Vec<u64>,
    covered: Vec<bool>,
    count: Vec<usize>,
    selected: Vec<usize>,
    trail: Vec<usize>,
    dirty: Vec<bool>,
    dirty_fibres: Vec<bool>,
    dirty_digits: Vec<bool>,
    masked_budget: u64,
    projection_budget: u64,
    conditional_budget: u64,
    order: usize,
    masked_seeds: Vec<masked::Certificate>,
    metrics: Metrics,
}

enum Observation { Done, Contradiction, Fibre(usize) }
enum HallProgress { Stable, Changed, Contradiction }

impl<'a> State<'a> {
    fn new(topo: &'a Topology) -> Self {
        let size = topo.cols.len();
        Self { topo, live: vec![u64::MAX; (size+63)/64],
            covered: vec![false; topo.rows.len()],
            count: topo.rows.iter().map(Vec::len).collect(),
            selected: vec![], trail: vec![], dirty: vec![], dirty_fibres: vec![], dirty_digits: vec![], masked_budget: 0, projection_budget: 0, conditional_budget: 0, order: 0, masked_seeds: vec![], metrics: Metrics::default() }
    }
    fn live(&self, id: usize) -> bool {
        self.live[id/64] & (1u64 << (id%64)) != 0
    }
    fn mark(&mut self, id: usize, value: bool) {
        let bit = 1u64 << (id%64);
        if value { self.live[id/64] |= bit; }
        else { self.live[id/64] &= !bit; }
    }
    fn checkpoint(&self) -> Checkpoint {
        Checkpoint { trail: self.trail.len(), selected: self.selected.len() }
    }
    fn mark_units(&mut self, id: usize) {
        if !self.dirty_digits.is_empty() { self.dirty_digits[id%self.topo.side]=true; }
        if !self.dirty_fibres.is_empty() {
            for q in self.topo.cols[id] { self.dirty_fibres[q]=true; }
        }
        if self.dirty.is_empty() { return; }
        let n=self.topo.side;
        for q in &self.topo.cols[id][1..] {
            self.dirty[(*q-n*n)/n]=true;
        }
    }
    fn remove(&mut self, id: usize) -> bool {
        if !self.live(id) { return false; }
        self.mark(id,false);
        self.trail.push(id);
        self.metrics.removed += 1;
        for q in self.topo.cols[id] {
            self.count[q]-=1;
            self.metrics.support_updates += 1;
        }
        self.mark_units(id);
        true
    }
    fn select(&mut self, id: usize) -> bool {
        if !self.live(id) { return false; }
        let columns = self.topo.cols[id];
        if columns.iter().any(|&q| self.covered[q]) { return false; }
        self.selected.push(id);
        for q in columns { self.covered[q] = true; }
        for q in columns {
            for i in 0..self.topo.rows[q].len() {
                let candidate = self.topo.rows[q][i];
                self.metrics.candidate_scans += 1;
                self.remove(candidate);
            }
        }
        true
    }
    fn reopen(&mut self, cp: Checkpoint) {
        // Restoring p-only edges may reopen q→p even if q itself did not
        // change. Collect restored destination fibres before reversing.
        let mut destinations=Vec::new();
        if !self.dirty_fibres.is_empty() {
            for &id in &self.trail[cp.trail..] {
                destinations.extend_from_slice(&self.topo.cols[id]);
                self.metrics.joint_reopen_incidence_slots+=4;
            }
            destinations.sort_unstable();
            destinations.dedup();
        }
        while self.selected.len() > cp.selected {
            let id = self.selected.pop().unwrap();
            for q in self.topo.cols[id] { self.covered[q] = false; }
        }
        while self.trail.len() > cp.trail {
            let id = self.trail.pop().unwrap();
            self.mark(id, true);
            self.mark_units(id);
            self.metrics.restored += 1;
            for q in self.topo.cols[id] {
                self.count[q] += 1;
                self.metrics.support_updates += 1;
            }
        }
        // Every nonempty q with support(q)⊆support(p) is incident to some
        // surviving candidate of p. Reopen just this incidence neighbourhood.
        for p in destinations {
            for &id in &self.topo.rows[p] {
                self.metrics.joint_reopen_candidate_scans+=1;
                if !self.live(id) { continue; }
                for q in self.topo.cols[id] {
                    self.metrics.joint_reopen_incidence_slots+=1;
                    if !self.dirty_fibres[q] {
                        self.dirty_fibres[q]=true;
                        self.metrics.joint_reopen_invalidations+=1;
                    }
                }
            }
        }
    }
    fn observe(&mut self) -> Observation {
        let mut best = None;
        for q in 0..self.count.len() {
            self.metrics.constraint_scans += 1;
            if self.covered[q] { continue; }
            if self.count[q] == 0 { return Observation::Contradiction; }
            if best.map_or(true, |p: usize| self.count[q] < self.count[p]) {
                best = Some(q);
            }
        }
        best.map_or(Observation::Done, Observation::Fibre)
    }
    fn alternatives(&mut self, q: usize) -> Vec<usize> {
        let mut out = Vec::with_capacity(self.count[q]);
        for &id in &self.topo.rows[q] {
            self.metrics.candidate_scans += 1;
            if self.live(id) { out.push(id); }
        }
        assert_eq!(out.len(), self.count[q]);
        out
    }
    // For any two uncovered constraints q,p, support(q)⊆support(p)
    // implies every completion covers p through q. The candidate incidence
    // intersection gives all such p without enumerating all fibre pairs.
    fn joint_step(&mut self) -> bool {
        for q in 0..self.dirty_fibres.len() {
            self.metrics.joint_fibre_scans+=1;
            if !self.dirty_fibres[q] { continue; }
            self.dirty_fibres[q]=false;
            if self.covered[q] || self.count[q]<2 { continue; }
            let mut shared=[usize::MAX;4];
            let mut started=false;
            for &id in &self.topo.rows[q] {
                self.metrics.joint_candidate_scans+=1;
                if !self.live(id) { continue; }
                let cols=self.topo.cols[id];
                if !started { shared=cols; started=true; }
                else {
                    for p in &mut shared {
                        if *p==usize::MAX { continue; }
                        self.metrics.joint_incidence_checks+=1;
                        if !cols.contains(p) { *p=usize::MAX; }
                    }
                }
            }
            assert!(started);
            let mut changed=false;
            for p in shared {
                if p==usize::MAX || p==q || self.covered[p] { continue; }
                self.metrics.joint_inclusions+=1;
                for i in 0..self.topo.rows[p].len() {
                    let id=self.topo.rows[p][i];
                    self.metrics.joint_candidate_scans+=1;
                    if !self.live(id) { continue; }
                    self.metrics.joint_incidence_checks+=1;
                    if !self.topo.cols[id].contains(&q) && self.remove(id) {
                        self.metrics.joint_removed+=1;
                        changed=true;
                    }
                }
            }
            if changed { return true; }
        }
        false
    }
    // All three observer families share the original authoritative live mask.
    // A deletion dirties exactly the incident units; undo dirties them again.
    // Process one productive dirty unit and return to singleton propagation.
    fn hall_step(&mut self) -> HallProgress {
        let n=self.topo.side;
        let m=n*n;
        for unit in 0..self.dirty.len() {
            self.metrics.hall.unit_scans += 1;
            if !self.dirty[unit] { continue; }
            self.dirty[unit]=false;
            let mut available=0u128;
            for d in 0..n {
                self.metrics.hall.graph_slots += 1;
                if !self.covered[m+unit*n+d] { available |= 1u128<<d; }
            }
            let mut cells=Vec::new();
            let mut graph=Vec::new();
            for &cell in &self.topo.units[unit] {
                self.metrics.hall.graph_slots += 1;
                if self.covered[cell] { continue; }
                let mut row=0u128;
                for d in 0..n {
                    self.metrics.hall.graph_slots += 1;
                    if self.live(cell*n+d) { row |= 1u128<<d; }
                }
                cells.push(cell);
                graph.push(row);
            }
            match hall::analyze(&graph,available,n,&mut self.metrics.hall) {
                hall::Outcome::Deficient(cut) => {
                    debug_assert!(cut.digits.count_ones()<cut.cells.count_ones());
                    return HallProgress::Contradiction;
                }
                hall::Outcome::Tight(cuts) => {
                    let mut changed=false;
                    for cut in cuts {
                        for (i,&cell) in cells.iter().enumerate() {
                            self.metrics.hall.exclusion_slots+=1;
                            if cut.cells&(1u128<<i)!=0 { continue; }
                            let mut forbidden=graph[i]&cut.digits;
                            while forbidden!=0 {
                                let d=forbidden.trailing_zeros() as usize;
                                forbidden &= forbidden-1;
                                self.metrics.hall.exclusion_slots+=1;
                                if self.remove(cell*n+d) {
                                    changed=true;
                                    self.metrics.hall.removed+=1;
                                }
                            }
                        }
                    }
                    if changed { return HallProgress::Changed; }
                }
            }
        }
        HallProgress::Stable
    }
    // Fixed-digit row/column separator. Every completion induces a balanced
    // perfect matching on its uncovered row-digit and column-digit fibres.
    // Parallel observers (boxes) remain live through the same candidate trail.
    fn separator_step(&mut self) -> HallProgress {
        let n=self.topo.side;
        let m=n*n;
        for d in 0..self.dirty_digits.len() {
            self.metrics.separator.unit_scans+=1;
            if !self.dirty_digits[d] {continue;}
            self.dirty_digits[d]=false;
            let mut available=0u128;
            let mut rows=Vec::new();
            let mut graph=Vec::new();
            for c in 0..n {
                self.metrics.separator.graph_slots+=1;
                if !self.covered[2*m+c*n+d] {available|=1u128<<c;}
            }
            for r in 0..n {
                self.metrics.separator.graph_slots+=1;
                if self.covered[m+r*n+d] {continue;}
                let mut adj=0u128;
                for c in 0..n {
                    self.metrics.separator.graph_slots+=1;
                    if self.live((r*n+c)*n+d) {adj|=1u128<<c;}
                }
                rows.push(r);
                graph.push(adj);
            }
            match hall::analyze(&graph,available,n,&mut self.metrics.separator) {
                hall::Outcome::Deficient(_)=>return HallProgress::Contradiction,
                hall::Outcome::Tight(cuts)=>{
                    let mut changed=false;
                    for cut in cuts {
                        for (i,&r) in rows.iter().enumerate() {
                            self.metrics.separator.exclusion_slots+=1;
                            if cut.cells&(1u128<<i)!=0 {continue;}
                            let mut bad=graph[i]&cut.digits;
                            while bad!=0 {
                                let c=bad.trailing_zeros() as usize;
                                bad&=bad-1;
                                self.metrics.separator.exclusion_slots+=1;
                                if self.remove((r*n+c)*n+d) {
                                    self.metrics.separator.removed+=1;
                                    changed=true;
                                }
                            }
                        }
                    }
                    if changed {return HallProgress::Changed;}
                }
            }
        }
        HallProgress::Stable
    }
    // Bounded global field-work allowance for the optional affine producer.
    // The independent receiver is applied before changing the original trail.
    fn admit_masked(&mut self,cert:masked::Certificate)->HallProgress {
        match cert.deduction {
            masked::Deduction::Contradiction=>{
                self.metrics.masked_contradictions+=1;
                HallProgress::Contradiction
            }
            masked::Deduction::Force{candidate,value}=>{
                if value {
                    assert!(self.select(candidate));
                    self.metrics.masked_forced+=1;
                } else {
                    assert!(self.remove(candidate));
                    self.metrics.masked_excluded+=1;
                }
                HallProgress::Changed
            }
        }
    }
    fn masked_step(&mut self) -> HallProgress {
        if self.masked_budget==0 {return HallProgress::Stable;}
        let live:Vec<bool>=(0..self.topo.cols.len()).map(|i|self.live(i)).collect();
        let uncovered:Vec<bool>=self.covered.iter().map(|&v|!v).collect();
        self.metrics.masked_snapshot_slots+=(live.len()+uncovered.len()) as u64;
        // These are equation seeds, not cached conclusions. They can survive
        // rollback and sibling branches because each is replayed on this mask.
        let slots=(live.len()+uncovered.len()) as u64;
        for seed in &self.masked_seeds {
            if slots>self.masked_budget {break;}
            self.masked_budget-=slots;
            let mut work=masked::MaskWork::default();
            let cert=masked::transport(self.topo,&live,&uncovered,seed,&mut work);
            self.metrics.masked.add(&work);
            if let Some(cert)=cert {return self.admit_masked(cert);}
        }
        for p in [3,2] {
            let (out,work)=masked::acquire(self.topo,&live,&uncovered,p,self.masked_budget)
                .expect("native state satisfies residual incidence");
            self.masked_budget=self.masked_budget.saturating_sub(work.matrix_slots+work.pivot_scans+work.row_slots);
            self.metrics.masked.add(&work);
            match out {
                masked::MaskOutcome::Certified(cert)=>{
                    if !self.masked_seeds.iter().any(|old|old.prime==cert.prime&&old.weights==cert.weights){
                        if self.masked_seeds.len()==32 {self.masked_seeds.remove(0);}
                        self.masked_seeds.push(cert.clone());
                    }
                    return self.admit_masked(cert);
                },
                masked::MaskOutcome::BudgetExhausted=>{
                    self.masked_budget=0;
                    return HallProgress::Stable;
                }
                masked::MaskOutcome::NoDeduction=>{
                    if self.masked_budget==0 {break;}
                }
            }
        }
        HallProgress::Stable
    }
    // Scores may reorder the exhaustive alternatives; only independently
    // replayed box deductions may prune. A projected witness prioritizes
    // its candidate, but is not counted twice or used to assert uniqueness.
    fn projection_step(&mut self,choices:&mut [usize])->HallProgress{
        if self.projection_budget==0{return HallProgress::Stable;}
        let live:Vec<bool>=(0..self.topo.cols.len()).map(|i|self.live(i)).collect();
        let mut fixed=vec![false;live.len()];
        for &i in &self.selected{fixed[i]=true;}
        let (result,work)=projection::project(self.topo,self.order,&live,&fixed,self.projection_budget.min(24));
        self.projection_budget=self.projection_budget.saturating_sub(work.rounds);
        self.metrics.projection.add(&work);
        match result{
            projection::ProjectionOutcome::Certified(cert)=>match cert.deduction{
                masked::Deduction::Contradiction=>HallProgress::Contradiction,
                masked::Deduction::Force{candidate,value}=>{
                    if value{assert!(self.select(candidate));}else{assert!(self.remove(candidate));}
                    HallProgress::Changed
                }
            },
            projection::ProjectionOutcome::Witness(board)=>{
                self.metrics.projection_witnesses+=1;
                let n=self.topo.side;
                choices.sort_by_key(|&id|(board[id/n]!=id%n+1,id));
                self.metrics.projection_orderings+=1;
                HallProgress::Stable
            }
            projection::ProjectionOutcome::Scores(scores)=>{
                choices.sort_by_key(|&id|(std::cmp::Reverse(scores[id]),id));
                self.metrics.projection_orderings+=1;
                HallProgress::Stable
            }
            projection::ProjectionOutcome::Unsupported=>{
                self.projection_budget=0;HallProgress::Stable
            }
        }
    }
    // Coarse-to-fine: inexpensive singleton refutations first, then
    // bounded dual acquisition. Every literal is checked before changing
    // the parent; hypothesis selections never leak into its journal.
    fn conditional_step(&mut self)->bool{
        if self.conditional_budget==0||self.order>4{return false;}
        let live:Vec<bool>=(0..self.topo.cols.len()).map(|i|self.live(i)).collect();
        let uncovered:Vec<bool>=self.covered.iter().map(|&v|!v).collect();
        for cap in [0u64,1024]{
            for (i,&v) in live.iter().enumerate(){
                if !v{continue;}
                for assumed in [true,false]{
                    if self.conditional_budget==0{return false;}
                    self.conditional_budget-=1;
                    let (cert,work)=conditional::acquire(self.topo,&live,&uncovered,i,assumed,cap.min(self.conditional_budget));
                    self.conditional_budget=self.conditional_budget.saturating_sub(work.dual_rounds);
                    self.metrics.conditional.add(&work);
                    if cert.is_some(){
                        if assumed{assert!(self.remove(i));self.metrics.conditional_removed+=1;}
                        else{assert!(self.select(i));self.metrics.conditional_forced+=1;}
                        return true;
                    }
                }
            }
        }
        false
    }
    fn board(&self) -> Vec<usize> {
        let n = self.topo.side;
        let mut out = vec![0; n*n];
        for &id in &self.selected { out[id/n] = id%n+1; }
        out
    }
}

struct Frame { cp: Checkpoint, choices: Vec<usize>, next: usize }

fn next_branch(state: &mut State<'_>, stack: &mut Vec<Frame>) -> bool {
    while let Some(frame) = stack.last_mut() {
        state.reopen(frame.cp);
        if let Some(&candidate) = frame.choices.get(frame.next) {
            frame.next += 1;
            state.metrics.branch_attempts += 1;
            assert!(state.select(candidate));
            return true;
        }
        stack.pop();
    }
    false
}

/// Exhaustive deterministic minimum-support exact-cover search, stopped at two
/// witnesses or a search-node budget. BudgetExhausted is never an UNSAT claim.
/// Counters include contraction and rollback, but not all machine instructions.
pub fn solve(order: usize, clues: &[usize], node_budget: u64) -> Result<Report, InputError> {
    solve_mode(order,clues,node_budget,false,false,false,0,0,0)
}

/// Same terminal contract and node budget as the reference, with certified
/// balanced matching support closure before each unresolved branch.
pub fn solve_hall(order: usize, clues: &[usize], node_budget: u64) -> Result<Report, InputError> {
    solve_mode(order,clues,node_budget,true,false,false,0,0,0)
}

/// Hall closure plus support-inclusion transport between overlapping fibres.
pub fn solve_joint(order: usize, clues: &[usize], node_budget: u64) -> Result<Report, InputError> {
    solve_mode(order,clues,node_budget,true,true,false,0,0,0)
}

/// Joint closure plus fixed-digit row/column separator matching.
pub fn solve_separator(order: usize, clues: &[usize], node_budget: u64) -> Result<Report, InputError> {
    solve_mode(order,clues,node_budget,true,true,true,0,0,0)
}

/// Separator closure plus bounded, replay-checked affine field acquisition.
/// Field budget is cumulative across branches; exhaustion falls back to search.
pub fn solve_spectral(order: usize, clues: &[usize], node_budget: u64, field_budget:u64)
    -> Result<Report, InputError> {
    solve_mode(order,clues,node_budget,true,true,true,field_budget,0,0)
}

#[derive(Debug,Clone,Copy,PartialEq,Eq)]
pub enum ConstructStatus { Witness, Contradiction, Unresolved }

#[derive(Debug,Clone,PartialEq,Eq)]
pub struct ConstructReport {
    pub status:ConstructStatus,
    pub witness:Option<Vec<usize>>,
    pub metrics:Metrics,
}

/// Standalone spectral-only construction. No branching or matching/field
/// elimination. Each deduction uses the original shared exact-cover trail.
/// A witness is existence only, never a uniqueness declaration.
pub fn construct_projected(order:usize,clues:&[usize],mut round_budget:u64)
    ->Result<ConstructReport,InputError>{
    let n=side_for(order)?;validate(n,clues)?;
    let topo=Topology::new(order)?;
    let mut state=State::new(&topo);
    for (cell,&d) in clues.iter().enumerate(){
        if d==0{continue;}
        state.metrics.clue_attempts+=1;
        if !state.select(cell*n+d-1){
            return Ok(ConstructReport{status:ConstructStatus::Contradiction,witness:None,metrics:state.metrics});
        }
    }
    let (status,witness)=loop{
        if state.selected.len()==n*n{
            let board=state.board();assert!(verify(order,clues,&board));
            break (ConstructStatus::Witness,Some(board));
        }
        if round_budget==0{break (ConstructStatus::Unresolved,None);}
        let live:Vec<bool>=(0..topo.cols.len()).map(|i|state.live(i)).collect();
        let mut fixed=vec![false;live.len()];
        for &i in &state.selected{fixed[i]=true;}
        let (out,work)=projection::project(&topo,order,&live,&fixed,round_budget.min(64));
        round_budget=round_budget.saturating_sub(work.rounds);
        state.metrics.projection.add(&work);
        match out{
            projection::ProjectionOutcome::Certified(cert)=>match cert.deduction{
                masked::Deduction::Contradiction=>break (ConstructStatus::Contradiction,None),
                masked::Deduction::Force{candidate,value}=>{
                    if value{assert!(state.select(candidate));}else{assert!(state.remove(candidate));}
                }
            },
            projection::ProjectionOutcome::Witness(board)=>{
                assert!(verify(order,clues,&board));
                state.metrics.projection_witnesses+=1;
                break (ConstructStatus::Witness,Some(board));
            },
            projection::ProjectionOutcome::Scores(_)|projection::ProjectionOutcome::Unsupported=>
                break (ConstructStatus::Unresolved,None),
        }
    };
    Ok(ConstructReport{status,witness,metrics:state.metrics})
}

/// Constructive projected spectral acquisition, before modular acquisition.
pub fn solve_projected(order:usize,clues:&[usize],node_budget:u64,field_budget:u64,projection_budget:u64)
    ->Result<Report,InputError>{
    solve_mode(order,clues,node_budget,true,true,true,field_budget,projection_budget,0)
}

/// Adds conditional moment certificates before exhaustive fallback.
pub fn solve_conditioned(order:usize,clues:&[usize],node_budget:u64,field_budget:u64,
                         projection_budget:u64,conditional_budget:u64)->Result<Report,InputError>{
    solve_mode(order,clues,node_budget,true,true,true,field_budget,projection_budget,conditional_budget)
}

fn solve_mode(order: usize, clues: &[usize], node_budget: u64, use_hall: bool, use_joint: bool, use_separator: bool, field_budget:u64,projection_budget:u64,conditional_budget:u64) -> Result<Report, InputError> {
    let n = side_for(order)?;
    validate(n, clues)?;
    let topo = Topology::new(order)?;
    let mut state = State::new(&topo);
    state.masked_budget=field_budget;
    state.projection_budget=projection_budget;
    state.conditional_budget=conditional_budget;
    state.order=order;
    if use_hall { state.dirty=vec![true;3*n]; }
    if use_joint { state.dirty_fibres=vec![true;4*n*n]; }
    if use_separator { state.dirty_digits=vec![true;n]; }
    let mut witnesses = Vec::new();
    let mut stack = Vec::new();
    for (cell, &digit) in clues.iter().enumerate() {
        if digit == 0 { continue; }
        state.metrics.clue_attempts += 1;
        if !state.select(cell*n+digit-1) {
            return Ok(Report { status: Status::Unsatisfiable, witnesses, metrics: state.metrics });
        }
    }
    let status = loop {
        if state.metrics.search_nodes >= node_budget { break Status::BudgetExhausted; }
        state.metrics.search_nodes += 1;
        match state.observe() {
            Observation::Done => {
                let board = state.board();
                assert!(verify(order, clues, &board));
                witnesses.push(board);
                if witnesses.len() == 2 { break Status::Multiple; }
            }
            Observation::Contradiction => {}
            Observation::Fibre(q) => {
                let mut choices = state.alternatives(q);
                if choices.len() == 1 {
                    state.metrics.forced += 1;
                    assert!(state.select(choices[0]));
                    continue;
                }
                if state.joint_step() { continue; }
                match state.hall_step() {
                    HallProgress::Changed => continue,
                    HallProgress::Contradiction => {},
                    HallProgress::Stable => match state.separator_step() {
                        HallProgress::Changed => continue,
                        HallProgress::Contradiction => {},
                        HallProgress::Stable => match state.projection_step(&mut choices) {
                            HallProgress::Changed=>continue,
                            HallProgress::Contradiction=>{},
                            HallProgress::Stable=>match state.masked_step() {
                                HallProgress::Changed=>continue,
                                HallProgress::Contradiction=>{},
                                HallProgress::Stable=>{
                                    if state.conditional_step(){continue;}
                                    state.metrics.branch_points+=1;
                                    stack.push(Frame { cp: state.checkpoint(), choices, next: 0 });
                                }
                            }
                        }
                    }
                }
            }
        }
        if !next_branch(&mut state, &mut stack) {
            break if witnesses.is_empty() { Status::Unsatisfiable } else { Status::Unique };
        }
    };
    Ok(Report { status, witnesses, metrics: state.metrics })
}

#[cfg(test)]
mod tests {
    use super::*;
    fn digits(s: &str) -> Vec<usize> {
        s.bytes().map(|b| (b-b'0') as usize).collect()
    }
    #[test]
    fn topology_and_reopen() {
        for order in [1,2,3,4] {
            let t = Topology::new(order).unwrap();
            let n = t.side;
            assert_eq!(t.cols.len(), n*n*n);
            assert_eq!(t.rows.len(), 4*n*n);
            assert!(t.rows.iter().all(|r| r.len() == n));
            let mut s = State::new(&t);
            let cp = s.checkpoint();
            let before = (s.live.clone(), s.covered.clone(), s.count.clone());
            assert!(s.select(0));
            assert!(!s.select(0));
            s.reopen(cp);
            assert_eq!((s.live,s.covered,s.count), before);
            assert!(s.selected.is_empty() && s.trail.is_empty());
            assert_eq!(s.metrics.removed,s.metrics.restored);
        }
    }
    #[test]
    fn spectral_only_classic_witness(){
        let c=digits(concat!("530070000","600195000","098000060",
            "800060003","400803001","700020006","060000280","000419005","000080079"));
        let r=construct_projected(3,&c,1500).unwrap();
        assert_eq!(r.status,ConstructStatus::Witness);
        assert!(verify(3,&c,&r.witness.unwrap()));
        assert_eq!(r.metrics.branch_attempts,0);
        assert_eq!(construct_projected(3,&c,0).unwrap().status,ConstructStatus::Unresolved);
    }
    #[test]
    fn classic_unique() {
        let c = digits(concat!("530070000","600195000","098000060",
            "800060003","400803001","700020006","060000280","000419005","000080079"));
        let r = solve(3,&c,100_000).unwrap();
        assert_eq!(r.status,Status::Unique);
        assert_eq!(r.witnesses[0],digits(concat!("534678912","672195348","198342567",
            "859761423","426853791","713924856","961537284","287419635","345286179")));
        assert!(verify(3,&c,&r.witnesses[0]));
        assert_eq!(r,solve(3,&c,100_000).unwrap());
    }
    #[test]
    fn distinct_outcomes_and_input_errors() {
        let c = vec![0;16];
        let r = solve(2,&c,100_000).unwrap();
        assert_eq!(r.status,Status::Multiple);
        assert_ne!(r.witnesses[0],r.witnesses[1]);
        assert!(r.witnesses.iter().all(|b| verify(2,&c,b)));
        assert_eq!(solve(2,&c,0).unwrap().status,Status::BudgetExhausted);
        let mut bad = c.clone(); bad[0]=1; bad[1]=1;
        assert_eq!(solve(2,&bad,100).unwrap().status,Status::Unsatisfiable);
        assert_eq!(solve(0,&[],1),Err(InputError::UnsupportedOrder));
        assert_eq!(solve(2,&[],1),Err(InputError::WrongLength));
        bad[0]=5;
        assert_eq!(solve(2,&bad,1),Err(InputError::InvalidDigit));
    }
    // Independent brute-force cell-order receiver, not the exact-cover solver.
    fn enumerate4(board: &mut [usize;16], p: usize, out: &mut Vec<[usize;16]>) {
        if p==16 { out.push(*board); return; }
        let (r,c)=(p/4,p%4);
        for d in 1..=4 {
            if (0..p).any(|i| board[i]==d &&
                (i/4==r || i%4==c || (i/8==r/2 && (i%4)/2==c/2))) { continue; }
            board[p]=d;
            enumerate4(board,p+1,out);
            board[p]=0;
        }
    }
    #[test]
    fn independent_4x4_oracle() {
        let mut all=vec![];
        enumerate4(&mut [0;16],0,&mut all);
        assert_eq!(all.len(),288);
        for seed in 0..256usize {
            let mut clues=all[seed%all.len()];
            for (i,d) in clues.iter_mut().enumerate() {
                if (seed.rotate_left((i%8) as u32) ^ (i*13)) & 3 != 0 { *d=0; }
            }
            if seed%5==0 { clues[seed%16]=seed%4+1; }
            let expected=all.iter().filter(|b| clues.iter().zip(b.iter())
                .all(|(&c,&d)| c==0 || c==d)).count();
            let r=solve(2,&clues,100_000).unwrap();
            assert_eq!(r.status,match expected {0=>Status::Unsatisfiable,1=>Status::Unique,_=>Status::Multiple});
            assert_eq!(r.witnesses.len(),expected.min(2));
            assert!(r.witnesses.iter().all(|b| verify(2,&clues,b)));
            let h=solve_hall(2,&clues,100_000).unwrap();
            assert_eq!(h.status,r.status);
            assert_eq!(h.witnesses.len(),r.witnesses.len());
            assert!(h.witnesses.iter().all(|b| verify(2,&clues,b)));
            let j=solve_joint(2,&clues,100_000).unwrap();
            assert_eq!(j.status,r.status);
            assert_eq!(j.witnesses.len(),r.witnesses.len());
            assert!(j.witnesses.iter().all(|b| verify(2,&clues,b)));
            let sep=solve_separator(2,&clues,100_000).unwrap();
            assert_eq!(sep.status,r.status);
            assert_eq!(sep.witnesses.len(),r.witnesses.len());
            assert!(sep.witnesses.iter().all(|b| verify(2,&clues,b)));
            let sp=solve_spectral(2,&clues,100_000,2_000_000).unwrap();
            assert_eq!(sp.status,r.status);
            assert_eq!(sp.witnesses.len(),r.witnesses.len());
            assert!(sp.witnesses.iter().all(|b|verify(2,&clues,b)));
            assert_eq!(solve_spectral(2,&clues,100_000,0).unwrap(),sep);
            let pr=solve_projected(2,&clues,100_000,0,128).unwrap();
            assert_eq!(pr.status,r.status);
            assert_eq!(pr.witnesses.len(),r.witnesses.len());
            assert!(pr.witnesses.iter().all(|b|verify(2,&clues,b)));
            assert_eq!(solve_projected(2,&clues,100_000,0,0).unwrap(),sep);
            let c=solve_conditioned(2,&clues,100_000,0,0,128).unwrap();
            assert_eq!(c.status,r.status);
            assert_eq!(c.witnesses.len(),r.witnesses.len());
            assert!(c.witnesses.iter().all(|b|verify(2,&clues,b)));
            assert_eq!(solve_conditioned(2,&clues,100_000,0,0,0).unwrap(),sep);
        }
    }
    #[test]
    fn separator_fish_and_reopen() {
        let t=Topology::new(3).unwrap();
        let mut s=State::new(&t);
        s.dirty_digits=vec![true;9];
        // Digit zero in rows zero and four is restricted to columns one/six.
        for r in [0,4] {for c in 0..9 {
            if c!=1 && c!=6 {assert!(s.remove((r*9+c)*9));}
        }}
        let cp=s.checkpoint();
        let before=(s.live.clone(),s.count.clone(),s.covered.clone());
        assert!(matches!(s.separator_step(),HallProgress::Changed));
        assert_eq!(s.metrics.separator.removed,14);
        for r in 0..9 {if r!=0 && r!=4 {
            assert!(!s.live((r*9+1)*9));
            assert!(!s.live((r*9+6)*9));
        }}
        s.reopen(cp);
        assert_eq!((s.live.clone(),s.count.clone(),s.covered.clone()),before);
        assert!(s.dirty_digits[0]);
        assert!(matches!(s.separator_step(),HallProgress::Changed));
    }
    #[test]
    fn joint_locked_candidate_and_reopen() {
        let t=Topology::new(2).unwrap();
        let mut s=State::new(&t);
        s.dirty_fibres=vec![true;64];
        // Digit 0 in row 0 is restricted to box 0.
        assert!(s.remove(2*4));
        assert!(s.remove(3*4));
        let cp=s.checkpoint();
        let before=(s.live.clone(),s.count.clone(),s.covered.clone());
        assert!(s.joint_step());
        assert!(!s.live(4*4) && !s.live(5*4));
        assert!(s.metrics.joint_removed>=2);
        s.reopen(cp);
        assert_eq!((s.live.clone(),s.count.clone(),s.covered.clone()),before);
        assert!(s.dirty_fibres[16] || s.dirty_fibres[48]);
        assert!(s.joint_step());
    }
    #[test]
    fn hall_overlap_and_reopen() {
        let t=Topology::new(2).unwrap();
        let mut s=State::new(&t);
        s.dirty=vec![true;12];
        // r0c0/r0c1 reserve digits 0,1; the other two cells must lose them.
        for cell in [0,1] { for d in [2,3] { assert!(s.remove(cell*4+d)); } }
        let cp=s.checkpoint();
        let before=(s.live.clone(),s.count.clone(),s.covered.clone());
        assert!(matches!(s.hall_step(),HallProgress::Changed));
        assert!(!s.live(2*4) && !s.live(3*4+1));
        assert!(s.metrics.hall.removed>=4);
        s.reopen(cp);
        assert_eq!((s.live.clone(),s.count.clone(),s.covered.clone()),before);
        assert!(s.dirty[0]);
        assert!(matches!(s.hall_step(),HallProgress::Changed));
    }
    #[test]
    fn sixteen_and_one() {
        let n=16;
        let board:Vec<usize>=(0..n*n).map(|i| ((i/n)*4+(i/n)/4+i%n)%n+1).collect();
        let mut c=board.clone(); c[0]=0;
        let r=solve(4,&c,100).unwrap();
        assert_eq!(r.status,Status::Unique);
        assert_eq!(r.witnesses,vec![board]);
        assert_eq!(solve(1,&[0],10).unwrap().status,Status::Unique);
    }
}
