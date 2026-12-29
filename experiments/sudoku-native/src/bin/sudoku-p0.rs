//! Local P0 acceptance / comparison runner. No CI and no unverified speed
//! promotion. Times include allocation, clue admission and witness checks;
//! proof encoding, decoding and replay are reported separately.
use dashi_sudoku::{solve,solve_hall,solve_joint,solve_separator,solve_spectral,
    solve_projected,solve_conditioned,solve_certified,solve_certified_banded,
    verify,verify_proof,solve_transfer,verify_transfer_support,TransferSession,character_count,solve_regional,solve_interface,solve_quadratic_regional,RegionalSession,Status,certified::Proof};
use std::{env,fs,time::Instant};

fn main()->Result<(),Box<dyn std::error::Error>>{
    let args:Vec<String>=env::args().collect();
    let order:usize=args.get(1).map(String::as_str).unwrap_or("3").parse()?;
    if !(1..=4).contains(&order){return Err("order must be 1..=4".into());}
    let n=order*order;
    let fixture=if order==3{
        "530070000600195000098000060800060003400803001700020006060000280000419005000080079\n100007090030020008009600500005300900010080002600004000300000010040000007007000300".to_string()
    }else if order==2{"0000000000000000\n1003200000000000\n1100000000000000".to_string()}
    else{(0..n*n).map(|i|char::from_digit(((i/n)*order+(i/n)/order+i%n) as u32+1,36).unwrap()).collect()};
    let source=if let Some(path)=args.get(2){fs::read_to_string(path)?}else{fixture};
    let visits:u64=args.get(3).map(String::as_str).unwrap_or("100000").parse()?;
    let band_budget:u64=args.get(4).map(String::as_str).unwrap_or("1000000").parse()?;
    for (idx,line) in source.lines().enumerate(){
        let clues:Vec<usize>=line.chars().filter(|c|!c.is_whitespace()).map(|c|
            if c=='.'{Ok(0)}else{c.to_digit(36).map(|v|v as usize).ok_or("bad digit")}).collect::<Result<_,_>>()?;
        if clues.is_empty(){continue;}
        if clues.len()!=n*n||clues.iter().any(|&d|d>n){return Err(format!("bad puzzle {}",idx+1).into());}
        let mut terminal=None;
        let mut compare=|status:Status,witnesses:&[Vec<usize>]|{
            assert!(witnesses.iter().all(|b|verify(order,&clues,b)));
            if status!=Status::BudgetExhausted{
                if let Some(old)=terminal{assert_eq!(old,status,"terminal mismatch puzzle {}",idx+1);}
                terminal=Some(status);
            }
        };
        for mode in ["baseline","hall","joint","separator","spectral","projected","conditioned"]{
            let start=Instant::now();
            let r=match mode{
                "baseline"=>solve(order,&clues,visits),
                "hall"=>solve_hall(order,&clues,visits),
                "joint"=>solve_joint(order,&clues,visits),
                "separator"=>solve_separator(order,&clues,visits),
                "spectral"=>solve_spectral(order,&clues,visits,2_000_000),
                "projected"=>solve_projected(order,&clues,visits,2_000_000,256),
                _=>solve_conditioned(order,&clues,visits,2_000_000,256,4096),
            }.map_err(|e|format!("input: {e:?}"))?;
            compare(r.status,&r.witnesses);
            println!("puzzle={} mode={} status={:?} total_us={} metrics={:?}",idx+1,mode,r.status,start.elapsed().as_micros(),r.metrics);
        }
        if order<=3{
            let start=Instant::now();
            let character=character_count(order,&clues,band_budget,20).map_err(|e|format!("input: {e:?}"))?;
            compare(character.status,&[]);
            println!("puzzle={} mode=character status={:?} rank={} count={:?} total_us={} work={:?}",idx+1,character.status,character.rank,character.count,start.elapsed().as_micros(),character.work);
            let start=Instant::now();
            let r=solve_transfer(order,&clues,band_budget).map_err(|e|format!("input: {e:?}"))?;
            compare(r.status,&r.witnesses);
            if character.count.is_some()&&r.status!=Status::BudgetExhausted{assert_eq!(r.support,character.support);}
            let solve_us=start.elapsed().as_micros();
            if let Some(p)=r.proof{
                let start=Instant::now();let wire=p.encode().ok_or("transfer proof wire cap")?;
                let encode_us=start.elapsed().as_micros();
                let start=Instant::now();let decoded=Proof::decode(&wire).ok_or("transfer proof decode")?;
                let decode_us=start.elapsed().as_micros();
                let start=Instant::now();
                let got=verify_transfer_support(order,&clues,&decoded,10_000_000).ok_or("transfer support replay refusal")?;
                assert_eq!(got,(r.status,r.witnesses,r.support));
                println!("puzzle={} mode=transfer status={:?} solve_us={} wire_bytes={} encode_us={} decode_us={} replay_us={} work={:?}",
                    idx+1,r.status,solve_us,wire.len(),encode_us,decode_us,start.elapsed().as_micros(),r.work);
            }else{assert_eq!(r.status,Status::BudgetExhausted);
                println!("puzzle={} mode=transfer status=BudgetExhausted solve_us={} work={:?}",idx+1,solve_us,r.work);}
            let start=Instant::now();
            let regional=solve_regional(order,&clues,band_budget).map_err(|e|format!("input: {e:?}"))?;
            compare(regional.status,&regional.witnesses);
            let solve_us=start.elapsed().as_micros();
            if let Some(p)=regional.proof{
                let start=Instant::now();let wire=p.encode().ok_or("regional wire cap")?;
                let encode_us=start.elapsed().as_micros();
                let start=Instant::now();let decoded=Proof::decode(&wire).ok_or("regional decode")?;
                let decode_us=start.elapsed().as_micros();
                let start=Instant::now();
                let got=verify_transfer_support(order,&clues,&decoded,10_000_000).ok_or("regional replay")?;
                assert_eq!(got,(regional.status,regional.witnesses,regional.support));
                println!("puzzle={} mode=regional status={:?} solve_us={} wire_bytes={} encode_us={} decode_us={} replay_us={} work={:?}",idx+1,regional.status,solve_us,wire.len(),encode_us,decode_us,start.elapsed().as_micros(),regional.work);
            }else{
                assert_eq!(regional.status,Status::BudgetExhausted);
                println!("puzzle={} mode=regional status=BudgetExhausted solve_us={} work={:?}",idx+1,solve_us,regional.work);
            }
            let start=Instant::now();
            let r=solve_interface(order,&clues,band_budget).map_err(|e|format!("input: {e:?}"))?;
            compare(r.status,&r.witnesses);
            let solve_us=start.elapsed().as_micros();
            if let Some(p)=r.proof{
                let start=Instant::now();let wire=p.encode().ok_or("interface wire cap")?;
                let encode_us=start.elapsed().as_micros();
                let start=Instant::now();let decoded=Proof::decode(&wire).ok_or("interface decode")?;
                let decode_us=start.elapsed().as_micros();
                let start=Instant::now();let got=verify_transfer_support(order,&clues,&decoded,10_000_000).ok_or("interface replay")?;
                assert_eq!(got,(r.status,r.witnesses,r.support));
                println!("puzzle={} mode=interface status={:?} solve_us={} wire_bytes={} encode_us={} decode_us={} replay_us={} work={:?}",idx+1,r.status,solve_us,wire.len(),encode_us,decode_us,start.elapsed().as_micros(),r.work);
            }else{assert_eq!(r.status,Status::BudgetExhausted);
                println!("puzzle={} mode=interface status=BudgetExhausted solve_us={} work={:?}",idx+1,solve_us,r.work);}
            let start=Instant::now();
            let r=solve_quadratic_regional(order,&clues,band_budget).map_err(|e|format!("input: {e:?}"))?;
            compare(r.status,&r.witnesses);
            let solve_us=start.elapsed().as_micros();
            if let Some(p)=r.proof{
                let start=Instant::now();let wire=p.encode().ok_or("quadratic wire cap")?;
                let encode_us=start.elapsed().as_micros();
                let start=Instant::now();let decoded=Proof::decode(&wire).ok_or("quadratic decode")?;
                let decode_us=start.elapsed().as_micros();
                let start=Instant::now();let got=verify_transfer_support(order,&clues,&decoded,band_budget.max(10_000_000)).ok_or("quadratic replay")?;
                assert_eq!(got,(r.status,r.witnesses,r.support));
                println!("puzzle={} mode=quadratic-regional status={:?} solve_us={} wire_bytes={} encode_us={} decode_us={} replay_us={} work={:?}",idx+1,r.status,solve_us,wire.len(),encode_us,decode_us,start.elapsed().as_micros(),r.work);
            }else{assert_eq!(r.status,Status::BudgetExhausted);
                println!("puzzle={} mode=quadratic-regional status=BudgetExhausted solve_us={} work={:?}",idx+1,r.status,solve_us,r.work);}
            let mut regional_session=RegionalSession::new(order).map_err(|e|format!("input: {e:?}"))?;
            for pass in 0..2{
                let start=Instant::now();
                let r=regional_session.solve(&clues,band_budget).map_err(|e|format!("input: {e:?}"))?;
                compare(r.status,&r.witnesses);
                println!("puzzle={} mode=regional-session pass={} status={:?} solve_us={} work={:?}",idx+1,pass,r.status,start.elapsed().as_micros(),r.work);
            }
            let mut session=TransferSession::new(order).map_err(|e|format!("input: {e:?}"))?;
            for pass in 0..2{
                let start=Instant::now();
                let cached=session.solve(&clues,band_budget).map_err(|e|format!("input: {e:?}"))?;
                compare(cached.status,&cached.witnesses);
                println!("puzzle={} mode=transfer-session pass={} status={:?} solve_us={} work={:?}",idx+1,pass,cached.status,start.elapsed().as_micros(),cached.work);
            }
        }
        for banded in [false,true]{
            let start=Instant::now();
            let r=if banded{solve_certified_banded(order,&clues,visits,0,band_budget)}else{solve_certified(order,&clues,visits,0)}
                .map_err(|e|format!("input: {e:?}"))?;
            compare(r.status,&r.witnesses);
            let solve_us=start.elapsed().as_micros();
            if let Some(proof)=r.proof{
                let start=Instant::now();let wire=proof.encode().ok_or("proof wire cap")?;
                let encode_us=start.elapsed().as_micros();
                let start=Instant::now();let p=Proof::decode(&wire).ok_or("proof decode")?;
                let decode_us=start.elapsed().as_micros();
                let start=Instant::now();
                let got=verify_proof(order,&clues,&p,10_000_000).ok_or("proof replay refusal")?;
                assert_eq!(got,(r.status,r.witnesses));
                let replay_us=start.elapsed().as_micros();
                println!("puzzle={} mode={} status={:?} solve_us={} wire_bytes={} encode_us={} decode_us={} replay_us={} work={:?}",
                    idx+1,if banded{"banded"}else{"certified"},r.status,solve_us,wire.len(),encode_us,decode_us,replay_us,r.work);
            }else{
                assert_eq!(r.status,Status::BudgetExhausted);
                println!("puzzle={} mode={} status=BudgetExhausted solve_us={} work={:?}",idx+1,if banded{"banded"}else{"certified"},solve_us,r.work);
            }
        }
    }
    Ok(())
}
