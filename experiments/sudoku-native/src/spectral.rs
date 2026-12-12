//! Exact full-carrier spectral energy, using tensor ANOVA instead of complex FFT.
//! All five bands are integer-scaled squared norms, not heuristic probabilities.
//! The Boolean feasibility and clue constraints remain separate.
use super::{side_for,InputError};

const OBS: [usize;4]=[15,51,60,53];

fn multiplicity(s:usize)->usize {
    OBS.iter().filter(|&&t| s&t==s).count()
}

#[derive(Debug,Clone,PartialEq,Eq)]
pub struct Spectrum {
    pub dimensions:[usize;5],
    /// N * squared norm of the band of z = side*x - 1.
    pub mass:[i128;5],
    pub eigenvalues:[usize;5],
    pub exact_energy:i128,
    pub marginal_visits:u64,
}

pub fn spectral_dimensions(order:usize)->Result<[usize;5],InputError> {
    side_for(order)?;
    let mut dims=[0;5];
    for s in 0usize..64 {
        dims[multiplicity(s)]+=(order-1).pow(s.count_ones());
    }
    Ok(dims)
}

/// Full-carrier reference. Input is a Boolean indicator for each (r,c,d),
/// not a partially filled board. Cost is explicit: O(64*6*N) reference work.
/// No masked eigenbasis, floating point, or implied pruning.
pub fn spectral_energy(order:usize,x:&[u8])->Result<Spectrum,InputError> {
    let m=side_for(order)?;
    let size=m*m*m;
    if x.len()!=size {return Err(InputError::WrongLength);}
    if x.iter().any(|&v|v>1) {return Err(InputError::InvalidDigit);}
    let mut mass=[0i128;5];
    let mut weights=[0i128;64];
    let mut visits=0u64;
    let total=(size as i128)*x.iter().map(|&v|{
        let z=m as i128*v as i128-1; z*z
    }).sum::<i128>();
    for s in 0usize..64 {
        let k=multiplicity(s);
        if k==0 {continue;}
        let width=order.pow(s.count_ones());
        let mut sums=vec![0i128;width];
        for (id,&v) in x.iter().enumerate() {
            let mut a=id;
            let mut idx=0;
            let mut radix=1;
            // id=(row*side+column)*side+digit; decode low to high.
            for axis in (0..6).rev() {
                let coord=a%order; a/=order;
                if s&(1<<axis)!=0 {idx+=coord*radix;radix*=order;}
            }
            sums[idx]+=m as i128*v as i128-1;
            visits+=1;
        }
        let projected=width as i128*sums.iter().map(|&z|z*z).sum::<i128>();
        let proper=(0..s).filter(|&u|u&s==u).map(|u|weights[u]).sum::<i128>();
        let w=projected-proper;
        assert!(w>=0);
        weights[s]=w;
        mass[k]+=w;
    }
    mass[0]=total-mass.iter().sum::<i128>();
    assert!(mass[0]>=0);
    let weighted=mass.iter().enumerate().map(|(k,&w)|k as i128*w).sum::<i128>();
    let denom=m as i128*size as i128;
    assert_eq!(weighted%denom,0);
    Ok(Spectrum{dimensions:spectral_dimensions(order)?,mass,
        eigenvalues:[0,m,2*m,3*m,4*m],exact_energy:weighted/denom,
        marginal_visits:visits})
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Topology;
    #[test]
    fn nine_by_nine_spectrum() {
        assert_eq!(spectral_dimensions(3).unwrap(),[480,188,48,12,1]);
        let t=Topology::new(3).unwrap();
        let mut x=vec![0u8;729];
        for r in 0..9 {for c in 0..9 {
            let d=(r*3+r/3+c)%9;
            x[(r*9+c)*9+d]=1;
        }}
        let z=spectral_energy(3,&x).unwrap();
        assert_eq!(z.exact_energy,0);
        assert_eq!(&z.mass[1..],&[0;4]);
        assert!(z.mass[0]>0);
        x[0]=0;
        assert_eq!(spectral_energy(3,&x).unwrap().exact_energy,4);
        for seed in 0..16 {
            for (i,v) in x.iter_mut().enumerate() {
                *v=((i.wrapping_mul(17+seed) ^ (i>>2) ^ seed)&1) as u8;
            }
            let direct=t.rows.iter().map(|r|{
                let v=r.iter().map(|&i|x[i] as i128).sum::<i128>()-1;v*v
            }).sum::<i128>();
            assert_eq!(spectral_energy(3,&x).unwrap().exact_energy,direct);
        }
    }
    #[test]
    fn energy_is_flat_on_compatible_partial_selections() {
        let mut x=vec![0u8;729];
        assert_eq!(spectral_energy(3,&x).unwrap().exact_energy,324);
        for id in [0,10,20] {
            x[id]=1;
        }
        assert_eq!(spectral_energy(3,&x).unwrap().exact_energy,312);
    }
}
