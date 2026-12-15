// HyperLean experiment, 2026-12-14. Apache-2.0. New binary in the private
// copy of slean-kcheck. The slean sources and their notices stay intact.
//! A tape has an ordinary NDJSON prefix followed by alternative theorem
//! records. These are competing answers to exactly one theorem. The tape
//! itself is not an export and no candidate is inserted into the base.
#![forbid(unsafe_code)]

use slean_export::{ExportDecl, ReadOptions};
use slean_kernel::{build_env, nbe, tc, CheckOptions, Failure};
use slean_term::decl::{ConstantInfo, TheoremVal};
use std::collections::HashSet;
use std::path::Path;
use std::thread;
use std::time::Instant;

#[global_allocator]
static GLOBAL: slean_kernel::alloc::HugePageAlloc = slean_kernel::alloc::HugePageAlloc;

fn theorem(decl: &ExportDecl) -> Result<&TheoremVal, String> {
    match decl {
        ExportDecl::Constant(ConstantInfo::Thm(t)) => Ok(t),
        _ => Err("a candidate was not a theorem".into()),
    }
}

fn run() -> Result<(), String> {
    let args: Vec<_> = std::env::args().collect();
    let [_, mode, file, count, threads] = args.as_slice() else {
        return Err("expected warm|reset tape.ndjson count threads".into());
    };
    let reset = match mode.as_str() {
        "warm" => false,
        "reset" => true,
        _ => return Err("unknown session mode".into()),
    };
    let count = count.parse::<usize>().map_err(|_| "bad count")?;
    let threads = threads.parse::<usize>().map_err(|_| "bad threads")?;
    if !(1..=16384).contains(&count) || !(1..=32).contains(&threads) {
        return Err("invalid count or thread bound".into());
    }
    let start = Instant::now();
    let mut input = slean_export::read_file_with(
        Path::new(file), threads, ReadOptions { defer_index: true },
    ).map_err(|e| format!("parse: {e}"))?;
    let parsed = start.elapsed().as_nanos();
    let cut = input.decls.len().checked_sub(count).filter(|&k| k != 0).ok_or("empty base")?;
    let alternatives = input.decls.split_off(cut);
    let template = theorem(&alternatives[0])?;
    let mut values = HashSet::new();
    for decl in &alternatives {
        let next = theorem(decl)?;
        if next.cval != template.cval || next.all != template.all {
            return Err("target drift".into());
        }
        if !values.insert(next.value) {
            return Err("duplicate candidate value".into());
        }
    }
    let env = build_env(&input.store, &input.decls).map_err(|e| format!("bad base: {e}"))?;
    if env.get(template.cval.name).is_some() {
        return Err("target already installed".into());
    }
    let opts = CheckOptions { threads, ..Default::default() };
    let base = thread::scope(|s| {
        s.spawn(|| input.store.build_deferred_index());
        nbe::check_nbe_with_env(&input.store, &env, &input.decls, &opts)
    });
    base.result.map_err(|e| format!("base check failed: {e}"))?;
    let verified = start.elapsed().as_nanos();
    let size = tc::STACK_SIZE;
    let status = thread::scope(|scope| {
        thread::Builder::new().stack_size(size).spawn_scoped(scope, || {
            // The environment cannot see the scratch slot at cut. Every
            // candidate has the same name, type, universes and visibility.
            let mut worker = nbe::Worker::<false>::new(&input.store, &env);
            worker.set_stack_room(size);
            input.decls.push(alternatives[0].clone());
            let mut rejected = Vec::new();
            let mut declines = Vec::new();
            let mut timings = Vec::with_capacity(count);
            let begin = Instant::now();
            for (index, candidate) in alternatives.into_iter().enumerate() {
                let tick = Instant::now();
                if reset && index > 0 {
                    worker.reset();
                }
                input.decls[cut] = candidate;
                if let Err(error) = worker.check(&input.decls, cut) {
                    match error.failure {
                        Failure::Reject => rejected.push(index),
                        Failure::Decline => declines.push(index),
                    }
                    worker.reset();
                }
                timings.push(tick.elapsed().as_nanos());
            }
            let elapsed = begin.elapsed().as_nanos();
            println!(
                "{{\"mode\":\"{mode}\",\"base\":{cut},\"count\":{count},\"distinct\":{},\"parsedNs\":{parsed},\"verifiedNs\":{verified},\"checksNs\":{elapsed},\"rejected\":{rejected:?},\"declined\":{declines:?},\"timesNs\":{timings:?}}}",
                values.len()
            );
            !rejected.is_empty() || !declines.is_empty()
        }).expect("worker spawn failed").join().expect("worker panicked")
    });
    if status {
        std::process::exit(1);
    }
    Ok(())
}

fn main() {
    if let Err(error) = run() {
        eprintln!("refused: {error}");
        std::process::exit(2);
    }
}
