//! Exact balanced all-different support filtering.
//! A matching is only a producer; every deletion is admitted by a tight Hall
//! cut checked against the original live adjacency. No floating-point pruning.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Cut { pub cells: u128, pub digits: u128 }

#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct HallWork {
    pub unit_scans: u64,
    pub graph_slots: u64,
    pub augment_edges: u64,
    pub reach_steps: u64,
    pub certificate_rows: u64,
    pub exclusion_slots: u64,
    pub tight_cuts: u64,
    pub deficiencies: u64,
    pub removed: u64,
}

pub(crate) enum Outcome { Deficient(Cut), Tight(Vec<Cut>) }

fn bits(mut b: u128) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if b == 0 { None } else {
            let i = b.trailing_zeros() as usize;
            b &= b-1;
            Some(i)
        }
    })
}

fn augment(i: usize, graph: &[u128], owner: &mut [Option<usize>],
           visited_digits: &mut u128, visited_cells: &mut u128,
           work: &mut HallWork) -> bool {
    *visited_cells |= 1u128 << i;
    for d in bits(graph[i]) {
        work.augment_edges += 1;
        let bit = 1u128 << d;
        if *visited_digits & bit != 0 { continue; }
        *visited_digits |= bit;
        let old = owner[d];
        if old.map_or(true, |j| augment(j, graph, owner, visited_digits, visited_cells, work)) {
            owner[d] = Some(i);
            return true;
        }
    }
    false
}

fn neighbourhood(graph: &[u128], cells: u128, work: &mut HallWork) -> u128 {
    let mut out = 0;
    for i in bits(cells) {
        work.certificate_rows += 1;
        out |= graph[i];
    }
    out
}

pub(crate) fn analyze(graph: &[u128], available: u128, width: usize,
                      work: &mut HallWork) -> Outcome {
    assert!(width <= 81 && graph.len() == available.count_ones() as usize);
    assert_eq!(available >> width, 0);
    assert!(graph.iter().all(|&row| row & !available == 0));
    let k = graph.len();
    let mut owner = vec![None; width];
    for i in 0..k {
        let (mut digits, mut cells) = (0,0);
        if !augment(i, graph, &mut owner, &mut digits, &mut cells, work) {
            // A failed augmentation reaches one more cell than matched digits.
            assert_eq!(neighbourhood(graph,cells,work), digits);
            assert!(digits.count_ones() < cells.count_ones());
            work.deficiencies += 1;
            return Outcome::Deficient(Cut { cells, digits });
        }
    }
    // i -> j means i can take j's currently matched digit. An unmatched
    // edge can occur in a perfect matching iff it is on an alternating cycle.
    let mut reach = vec![0u128; k];
    for (i, &row) in graph.iter().enumerate() {
        reach[i] = 1u128 << i;
        for d in bits(row) {
            work.reach_steps += 1;
            reach[i] |= 1u128 << owner[d].expect("balanced perfect matching");
        }
    }
    for j in 0..k {
        let r = reach[j];
        for i in 0..k {
            work.reach_steps += 1;
            if reach[i] & (1u128 << j) != 0 { reach[i] |= r; }
        }
    }
    // Every closed reachability set reserves its matched digits. Emit a
    // checked cut only if at least one outside edge enters that set.
    let mut cuts: Vec<Cut> = Vec::new();
    for j in 0..k {
        let cells = reach[j];
        if cuts.iter().any(|c| c.cells == cells) { continue; }
        let digits = neighbourhood(graph,cells,work);
        assert_eq!(digits.count_ones(),cells.count_ones());
        let mut useful = false;
        for (i,&row) in graph.iter().enumerate() {
            work.exclusion_slots += 1;
            if cells & (1u128 << i) == 0 && row & digits != 0 { useful = true; }
        }
        if useful {
            work.tight_cuts += 1;
            cuts.push(Cut { cells, digits });
        }
    }
    Outcome::Tight(cuts)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn oracle(graph: &[u128], i: usize, used: u128, path: &mut Vec<usize>,
              support: &mut [u128]) -> bool {
        if i==graph.len() {
            for (j,&d) in path.iter().enumerate() { support[j] |= 1u128<<d; }
            return true;
        }
        let mut exists=false;
        for d in bits(graph[i]&!used) {
            path.push(d);
            exists |= oracle(graph,i+1,used|(1u128<<d),path,support);
            path.pop();
        }
        exists
    }
    #[test]
    fn all_four_by_four_graphs() {
        for code in 0..65536u32 {
            let graph:Vec<u128>=(0..4).map(|i| ((code>>(4*i))&15) as u128).collect();
            let mut support=vec![0;4];
            let feasible=oracle(&graph,0,0,&mut vec![],&mut support);
            match analyze(&graph,15,4,&mut HallWork::default()) {
                Outcome::Deficient(cut) => {
                    assert!(!feasible);
                    assert!(cut.digits.count_ones()<cut.cells.count_ones());
                }
                Outcome::Tight(cuts) => {
                    assert!(feasible);
                    let mut actual=graph.clone();
                    for cut in cuts {
                        for (i,row) in actual.iter_mut().enumerate() {
                            if cut.cells&(1u128<<i)==0 { *row &= !cut.digits; }
                        }
                    }
                    assert_eq!(actual,support,"graph {code}");
                }
            }
        }
    }
    #[test]
    fn sparse_digit_addresses() {
        let g=[(1u128<<80)|(1<<4), (1u128<<80)|(1<<4), (1u128<<80)|(1<<4)|(1<<63)];
        let Outcome::Tight(cuts)=analyze(&g,(1u128<<80)|(1<<4)|(1<<63),81,&mut HallWork::default())
            else { panic!("feasible") };
        assert!(cuts.iter().any(|c| c.cells==3 && c.digits==(1u128<<80)|(1<<4)));
    }
}
