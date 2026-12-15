// Historical work hints can affect order only. Build a total partition of
// post-reorder positions, then run expensive windows first. A single very
// heavy declaration goes in its own window. Neighbours stay together.
fn weighted_windows(
    file: &std::path::Path,
    n: u32,
    workers: usize,
) -> std::io::Result<Vec<std::ops::Range<u32>>> {
    use std::cmp::Reverse;
    use std::io::{Error, ErrorKind};

    let data = std::fs::read(file)?;
    if !data.starts_with(b"HLWND001") || data.len() != 8 + n as usize * 4 {
        return Err(Error::new(ErrorKind::InvalidData, "wrong cost vector or length"));
    }
    let costs: Vec<u64> = data[8..].chunks_exact(4).map(|b| {
        u64::from(u32::from_le_bytes([b[0], b[1], b[2], b[3]])).max(1)
    }).collect();
    let tiles = std::env::var("HYPER_TILES").ok()
        .and_then(|s| s.parse::<u64>().ok()).unwrap_or(16).clamp(1, 512);
    let budget = (costs.iter().sum::<u64>() / (workers as u64 * tiles)).max(1);
    let mut windows = Vec::new();
    let mut begin = 0;
    let mut spent = 0;
    for (position, cost) in (0..n).zip(costs) {
        if begin < position && (spent + cost > budget || position - begin >= 512) {
            windows.push((spent, begin..position));
            begin = position;
            spent = 0;
        }
        spent += cost;
    }
    if begin < n {
        windows.push((spent, begin..n));
    }
    windows.sort_unstable_by_key(|(work, range)| (Reverse(*work), range.start));
    let runs: Vec<_> = windows.into_iter().map(|(_, range)| range).collect();

    // This check stays enabled in optimized builds. No historical cost or
    // malformed file may suppress, repeat or inject a declaration.
    let mut seen = vec![false; n as usize];
    for i in runs.iter().cloned().flatten() {
        assert!(!seen[i as usize], "duplicate job");
        seen[i as usize] = true;
    }
    assert!(seen.iter().all(|&present| present), "missing job");
    Ok(runs)
}
