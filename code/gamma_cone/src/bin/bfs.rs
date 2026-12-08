// Exact sphere sizes of Gamma = <a, nu> w.r.t. {a, a^-1, nu}, sorted-vector BFS (three spheres kept).
// Usage: bfs <radius> <budget_MB> [dump_excess_examples]
// Memory budget enforced inside: we estimate bytes from vector capacities and stop cleanly.
// For every element of every sphere: compare true length d with l_R(g) (lower bound) and record d - l_R.
use gamma_cone::*;
use std::io::Write;

fn mem_bytes(vs: &[&Vec<u128>]) -> usize { vs.iter().map(|v| v.capacity() * 16).sum() }

fn contains(v: &Vec<u128>, x: &u128) -> bool { v.binary_search(x).is_ok() }

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let radius: usize = args.get(1).map(|x| x.parse().unwrap()).unwrap_or(16);
    let budget_mb: usize = args.get(2).map(|x| x.parse().unwrap()).unwrap_or(1500);
    let ndump: usize = args.get(3).map(|x| x.parse().unwrap()).unwrap_or(0);
    let budget = budget_mb * 1024 * 1024;
    assert!(radius <= 29, "window/encoding sized for radius <= 29");
    let t0 = std::time::Instant::now();
    let mut prev: Vec<u128> = vec![];
    let mut cur: Vec<u128> = vec![encode(&St::id())];
    let mut sph: Vec<u64> = vec![1];
    let mut exc_hist: Vec<Vec<u64>> = vec![vec![1]];
    let mut dumped = 0usize;
    let mut out = std::fs::File::create("bfs_out.txt").unwrap();
    writeln!(out, "d 1 excess_hist [1]").unwrap();
    for d in 1..=radius {
        // projected memory: next is at most 2*|cur| + candidates chunk
        let chunk = 1usize << 22;
        let proj = 16 * (prev.len() + cur.len() + 3 * cur.len() + 3 * chunk);
        if proj + mem_bytes(&[&prev, &cur]) > budget {
            eprintln!("budget: projected {} MB > {} MB at depth {}; stopping cleanly", (proj + mem_bytes(&[&prev, &cur])) >> 20, budget_mb, d);
            break;
        }
        let mut acc: Vec<u128> = Vec::with_capacity(2 * cur.len() + 16);
        let mut buf: Vec<u128> = Vec::with_capacity(3 * chunk);
        for part in cur.chunks(chunk) {
            buf.clear();
            for &c in part { let g = decode(c); for s in 0..3u8 { buf.push(encode(&g.apply(s))); } }
            buf.sort_unstable(); buf.dedup();
            for &h in buf.iter() { if !contains(&cur, &h) && !contains(&prev, &h) { acc.push(h); } }
            if acc.len() > acc.capacity() - 3 * chunk { acc.sort_unstable(); acc.dedup(); }
            if mem_bytes(&[&prev, &cur, &acc, &buf]) > budget { eprintln!("budget exceeded inside depth {}; stopping", d); std::process::exit(3); }
        }
        acc.sort_unstable(); acc.dedup(); acc.shrink_to_fit();
        // check l_R and record excess
        let mut hist = vec![0u64; 8];
        for &c in acc.iter() {
            let g = decode(c);
            debug_assert!(encode(&g) == c);
            assert!(parity_ok(&g));
            let (l, _, _) = lr(&g);
            let e = d as i32 - l;
            assert!(e >= 0, "lower bound violated");
            hist[(e as usize).min(7)] += 1;
            if e > 0 && dumped < ndump { dumped += 1; let (vlo, vhi) = hull(&g);
                let xs: Vec<i8> = (vlo..vhi).map(|j| g.x[(j + OFF) as usize]).collect();
                println!("EXC d={} lR={} s={} k={} hull_edges=[{},{}) x={:?}", d, l, g.s, g.k, vlo, vhi, xs); }
        }
        while hist.len() > 1 && *hist.last().unwrap() == 0 { hist.pop(); }
        sph.push(acc.len() as u64);
        eprintln!("d={} sphere={} excess_hist={:?} t={:.1}s mem~{}MB", d, acc.len(), hist, t0.elapsed().as_secs_f64(), mem_bytes(&[&prev, &cur, &acc]) >> 20);
        writeln!(out, "d {} {} excess_hist {:?}", d, acc.len(), hist).unwrap(); out.flush().unwrap();
        exc_hist.push(hist);
        prev = cur; cur = acc;
    }
    println!("spheres {:?}", sph);
}
