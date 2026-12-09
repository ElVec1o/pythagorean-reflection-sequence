// devlaw: checks for the deviation-depth law.
//   bfs D            sphere sizes of the ladder model (symbolic group), depth <= D (guard D<=24)
//   min CMAX [all]   exact min over nonzero m of Phi(mu*m), mu = c t^2 - e t + c, by Dijkstra,
//                    for all coprime (c,e), 2<=c<=CMAX, 0<e<2c; compares with the law.
//   len a0,a1,...    exact word length of the translation with rung charges a_j (BFS in model)
use std::collections::{BinaryHeap, HashMap, HashSet};
use std::cmp::Reverse;

fn gcd(a: i64, b: i64) -> i64 { if b == 0 { a.abs() } else { gcd(b, a % b) } }

// ---------- ladder model ----------
// position p in Z: even p = rotation column, odd p = reflection column.
// rung between even p and p+1 (index p/2); free K_{2,2} between odd p and p+1.
#[derive(Clone, PartialEq, Eq, Hash)]
struct El { p: i32, s: i8, ch: Vec<(i32, i32)> } // charges sorted by rung index, nonzero only

fn add_charge(ch: &mut Vec<(i32, i32)>, r: i32, d: i32) {
    match ch.binary_search_by_key(&r, |x| x.0) {
        Ok(i) => { ch[i].1 += d; if ch[i].1 == 0 { ch.remove(i); } }
        Err(i) => ch.insert(i, (r, d)),
    }
}
fn step(e: &El, g: u8) -> El {
    let mut n = e.clone();
    let even = e.p.rem_euclid(2) == 0;
    match g {
        0 => { // h
            if even { add_charge(&mut n.ch, e.p.div_euclid(2), e.s as i32); n.p = e.p + 1; }
            else { add_charge(&mut n.ch, (e.p - 1).div_euclid(2), -(e.s as i32)); n.p = e.p - 1; }
        }
        1 => { n.p = if even { e.p - 1 } else { e.p + 1 }; } // x
        _ => { n.p = if even { e.p - 1 } else { e.p + 1 }; n.s = -e.s; } // y
    }
    n
}
fn bfs(dmax: usize) {
    assert!(dmax <= 24, "guard: depth <= 24");
    let id = El { p: 0, s: 1, ch: vec![] };
    let mut prev: HashSet<El> = HashSet::new();
    let mut cur: HashSet<El> = HashSet::new();
    cur.insert(id);
    print!("1");
    for _d in 1..=dmax {
        let mut next: HashSet<El> = HashSet::new();
        for e in cur.iter() {
            for g in 0..3u8 {
                let n = step(e, g);
                if !prev.contains(&n) && !cur.contains(&n) { next.insert(n); }
            }
        }
        print!(" {}", next.len());
        prev = cur; cur = next;
    }
    println!();
}
// exact length of translation with charges a (rungs 0..), by BFS from identity, bounded
fn len_exact(a: &[i32], cap: usize) -> Option<usize> {
    let mut target = El { p: 0, s: 1, ch: vec![] };
    for (i, &v) in a.iter().enumerate() { if v != 0 { target.ch.push((i as i32, v)); } }
    // allow all shifts of the target: record min over shifts in [-span, span]
    let span = a.len() as i32 + 2;
    let mut targets: HashSet<El> = HashSet::new();
    for sh in -span..=span { for sg in [1i32, -1] {
        let mut t = target.clone(); for c in t.ch.iter_mut() { c.0 += sh; c.1 *= sg; } targets.insert(t);
    } }
    let id = El { p: 0, s: 1, ch: vec![] };
    let mut prev: HashSet<El> = HashSet::new();
    let mut cur: HashSet<El> = HashSet::new();
    cur.insert(id);
    let bound: i32 = a.iter().map(|x| x.abs()).max().unwrap();
    for d in 1..=cap {
        let mut next: HashSet<El> = HashSet::new();
        for e in cur.iter() {
            for g in 0..3u8 {
                let n = step(e, g);
                // prune: charges never need to exceed the max target magnitude (+1), positions bounded
                if n.ch.iter().any(|c| c.1.abs() > bound + 1 || c.0.abs() > span + 1) { continue; }
                if n.p.abs() > 2 * span + 4 { continue; }
                if !prev.contains(&n) && !cur.contains(&n) { next.insert(n); }
            }
        }
        if next.iter().any(|e| targets.contains(e)) { return Some(d); }
        if next.len() > 30_000_000 { eprintln!("guard: frontier too large"); return None; }
        prev = cur; cur = next;
    }
    None
}

// ---------- Phi and the law ----------
fn law2(c: i64, e: i64) -> i64 { // = K(T) = 2 n_T
    if e >= c { 6 * (c + e) } else { 12 * c + 2 * std::cmp::min(e, 3 * (c - e)) }
}
// Dijkstra over states (m_{j-2}, m_{j-1}, btilde_{j-1}) ; start: all zero, before support.
// Returns (min Phi, argmin m)
fn min_phi(c: i64, e: i64, budget: i64) -> (i64, Vec<i64>) {
    // bound on |m_j|: |m_j| <= ||b||_1 /(c sin theta), ||b||_1 <= budget/4
    let cs = e as f64 / (2.0 * c as f64);
    let sn = (1.0 - cs * cs).sqrt();
    let bm = ((budget as f64 / 4.0) / (c as f64 * sn)).floor() as i64 + 1;
    // state: (m2, m1, bt, started) m2=m_{j-2}, m1=m_{j-1}; bt = btilde_{j-1}
    type St = (i64, i64, i64);
    let mut dist: HashMap<St, i64> = HashMap::new();
    let mut par: HashMap<St, (St, i64)> = HashMap::new();
    let mut pq: BinaryHeap<Reverse<(i64, St)>> = BinaryHeap::new();
    // first coefficient m_0 = v != 0 (WLOG v>0): b_0 = c v
    for v in 1..=bm {
        let b = c * v; let cost = 4 * b + b;
        let st = (0, v, b);
        if cost <= budget { dist.insert(st, cost); pq.push(Reverse((cost, st))); }
    }
    let mut best = i64::MAX; let mut best_st: Option<St> = None;
    while let Some(Reverse((d, st))) = pq.pop() {
        if dist.get(&st).copied().unwrap_or(i64::MAX) < d { continue; }
        if d >= best { break; }
        let (m2, m1, bt) = st;
        // option: terminate here (m_j = m_{j+1} = 0): remaining b_j = -e m1 + c m2, b_{j+1} = c m1
        if m1 != 0 {
            let b1 = (c * m2 - e * m1).abs().max(1);
            let b2 = (c * m1).abs();
            let tot = d + 4 * b1 + (b1 - bt).abs() + 4 * b2 + (b2 - b1).abs() + b2;
            if tot < best { best = tot; best_st = Some(st); }
        }
        for v in -bm..=bm {
            let b = (c * v - e * m1 + c * m2).abs().max(1);
            let nd = d + 4 * b + (b - bt).abs();
            if nd > budget { continue; }
            let ns = (m1, v, b);
            if nd < dist.get(&ns).copied().unwrap_or(i64::MAX) {
                dist.insert(ns, nd); par.insert(ns, (st, v)); pq.push(Reverse((nd, ns)));
            }
        }
    }
    let mut m = vec![];
    if let Some(mut s) = best_st {
        loop { m.push(s.1); match par.get(&s) { Some(&(p, _)) => s = p, None => break } }
        m.reverse();
    }
    (best, m)
}


// ---------- BFS in the quotient W_T (zeta root of c t^2 - e t + c), exact arithmetic ----------
// value = sum a_r zeta^r, stored as (X + Y sqrt(-D)) / (2c)^N, D = 4c^2 - e^2.
fn quot(c: i128, e: i128, dmax: usize, generic: &[u64]) {
    assert!(dmax <= 34, "guard: depth <= 34");
    let n = dmax / 2 + 3;
    let dd = 4 * c * c - e * e;
    let mut pw: Vec<(i128, i128)> = vec![(0, 0); n + 1]; // (e + i sqrt D)^k (2c)^(n-k)
    for k in 0..=n {
        let (mut x, mut y) = (1i128, 0i128);
        for _ in 0..k { let nx = x * e - y * dd; let ny = x + y * e; x = nx; y = ny; }
        let mut sc = 1i128; for _ in 0..(n - k) { sc *= 2 * c; }
        pw[k] = (x * sc, y * sc);
    }
    let pack = |p: i32, s: i8, x: i128, y: i128| -> [u64; 3] {
        let m80: u128 = (1u128 << 80) - 1;
        let xu = (x as u128) & m80; let yu = (y as u128) & m80;
        let lo = xu as u64; let mid = yu as u64;
        let hi = ((xu >> 64) as u64) | (((yu >> 64) as u64) << 16) | (((p + 64) as u64) << 32) | ((if s > 0 { 1u64 } else { 0 }) << 40);
        [lo, mid, hi]
    };
    type S = (i32, i8, i128, i128);
    let stepq = |st: &S, g: u8| -> S {
        let (p, s, x, y) = *st;
        let even = p.rem_euclid(2) == 0;
        match g {
            0 => {
                let (r, sg, np) = if even { (p.div_euclid(2), s as i128, p + 1) } else { ((p - 1).div_euclid(2), -(s as i128), p - 1) };
                let (px, py) = pw[r.unsigned_abs() as usize];
                let py = if r < 0 { -py } else { py };
                (np, s, x + sg * px, y + sg * py)
            }
            1 => (if even { p - 1 } else { p + 1 }, s, x, y),
            _ => (if even { p - 1 } else { p + 1 }, -s, x, y),
        }
    };
    let unpack = |k: &[u64; 3]| -> S {
        let ext = |lo: u64, hi16: u64| -> i128 {
            let v: u128 = (lo as u128) | ((hi16 as u128) << 64);
            if hi16 & 0x8000 != 0 { (v | (!0u128 << 80)) as i128 } else { v as i128 }
        };
        let x = ext(k[0], k[2] & 0xffff); let y = ext(k[1], (k[2] >> 16) & 0xffff);
        let p = ((k[2] >> 32) & 0xff) as i32 - 64; let s = if (k[2] >> 40) & 1 == 1 { 1 } else { -1 };
        (p, s, x, y)
    };
    let mut prev: HashSet<[u64; 3]> = HashSet::new();
    let mut cur: HashSet<[u64; 3]> = HashSet::new();
    cur.insert(pack(0, 1, 0, 0));
    println!("c={} e={} law n_T={}", c, e, law2(c as i64, e as i64) / 2);
    for d in 1..=dmax {
        let gsz = generic.get(d).copied().unwrap_or(0);
        let mut next: HashSet<[u64; 3]> = HashSet::with_capacity(gsz as usize + 16);
        for kk in cur.iter() {
            let st = unpack(kk);
            for g in 0..3u8 {
                let ns = stepq(&st, g);
                let k = pack(ns.0, ns.1, ns.2, ns.3);
                if !prev.contains(&k) && !cur.contains(&k) { next.insert(k); }
            }
        }
        if next.len() as u64 != gsz {
            println!("depth {}: quotient sphere {} generic {} deficit {}  <-- first deviation", d, next.len(), gsz, gsz as i64 - next.len() as i64);
            return;
        }
        prev = cur; cur = next;
    }
    println!("no deviation through depth {}", dmax);
}
fn read_bfile(path: &str) -> Vec<u64> {
    std::fs::read_to_string(path).unwrap().lines().filter(|l| !l.starts_with('#') && !l.trim().is_empty())
        .map(|l| l.split_whitespace().nth(1).unwrap().parse().unwrap()).collect()
}

// ---------- quotient BFS for a MONIC reciprocal mu of degree n<=8: value in Z[t]/(mu) ----------
fn quotm(mu: &[i64], dmax: usize, generic: &[u64]) {
    assert!(dmax <= 22, "guard");
    let n = mu.len() - 1; assert!(mu[n] == 1 && mu[0] == 1 && n <= 8);
    let big = dmax / 2 + 3;
    // t^k mod mu for k>=0 ; t^{-1} = -(mu_1 + mu_2 t + ... + t^{n-1})
    let mul_t = |v: &[i64; 8]| -> [i64; 8] { let mut w = [0i64; 8]; for i in 0..n - 1 { w[i + 1] = v[i]; } let top = v[n - 1]; for i in 0..n { w[i] -= top * mu[i]; } w };
    let mul_ti = |v: &[i64; 8]| -> [i64; 8] { let mut w = [0i64; 8]; for i in 1..n { w[i - 1] = v[i]; } let low = v[0]; for i in 0..n - 1 { w[i] -= low * mu[i + 1]; } w[n - 1] -= low; w };
    let mut pos = vec![[0i64; 8]; big + 1]; let mut neg = vec![[0i64; 8]; big + 1];
    pos[0][0] = 1; neg[0][0] = 1;
    for k in 1..=big { pos[k] = mul_t(&pos[k - 1]); neg[k] = mul_ti(&neg[k - 1]); }
    type S = (i32, i8, [i64; 8]);
    let stepq = |st: &S, g: u8| -> S {
        let (p, s, mut v) = *st;
        let even = p.rem_euclid(2) == 0;
        match g {
            0 => {
                let (r, sg, np) = if even { (p.div_euclid(2), s as i64, p + 1) } else { ((p - 1).div_euclid(2), -(s as i64), p - 1) };
                let w = if r >= 0 { pos[r as usize] } else { neg[(-r) as usize] };
                for i in 0..8 { v[i] += sg * w[i]; }
                (np, s, v)
            }
            1 => (if even { p - 1 } else { p + 1 }, s, v),
            _ => (if even { p - 1 } else { p + 1 }, -s, v),
        }
    };
    let mut prev: HashSet<S> = HashSet::new();
    let mut cur: HashSet<S> = HashSet::new();
    cur.insert((0, 1, [0; 8]));
    for d in 1..=dmax {
        let mut next: HashSet<S> = HashSet::new();
        for st in cur.iter() { for g in 0..3u8 { let ns = stepq(st, g); if !prev.contains(&ns) && !cur.contains(&ns) { next.insert(ns); } } }
        let gsz = generic.get(d).copied().unwrap_or(0);
        if next.len() as u64 != gsz { println!("mu={:?}: depth {}: quotient sphere {} generic {} deficit {} <-- first deviation", mu, d, next.len(), gsz, gsz as i64 - next.len() as i64); return; }
        prev = cur; cur = next;
    }
    println!("mu={:?}: no deviation through depth {}", mu, dmax);
}
// brute force min Phi(mu*m) over deg m <= dm, |m_i| <= cm (independent of the Dijkstra)
fn phi(b: &[i64]) -> i64 {
    let lo = b.iter().position(|&x| x != 0).unwrap(); let hi = b.iter().rposition(|&x| x != 0).unwrap();
    let mut tot = 0; let mut last = 0;
    for j in lo..=hi { let v = b[j].abs().max(1); tot += 4 * v + (v - last).abs(); last = v; }
    tot + last
}
fn brute(mu: &[i64], dm: usize, cm: i64) -> (i64, Vec<i64>) {
    let mut best = (i64::MAX, vec![]);
    let base = (2 * cm + 1) as u64; let total = base.pow(dm as u32 + 1);
    for code in 0..total {
        let mut m = vec![0i64; dm + 1]; let mut x = code;
        for i in 0..=dm { m[i] = (x % base) as i64 - cm; x /= base; }
        if m[0] <= 0 { continue; }
        let mut b = vec![0i64; dm + mu.len()];
        for (i, &mi) in m.iter().enumerate() { for (j, &uj) in mu.iter().enumerate() { b[i + j] += mi * uj; } }
        let f = phi(&b); if f < best.0 { best = (f, m); }
    }
    best
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    match args.get(1).map(|s| s.as_str()) {
        Some("bfs") => bfs(args[2].parse().unwrap()),
        Some("len") => {
            let a: Vec<i32> = args[2].split(',').map(|s| s.parse().unwrap()).collect();
            let cap: usize = args.get(3).map(|s| s.parse().unwrap()).unwrap_or(40);
            println!("{:?} -> {:?}", a, len_exact(&a, cap));
        }
        Some("min") => {
            let cmax: i64 = args[2].parse().unwrap();
            let verbose = args.len() > 3;
            let (mut n, mut bad) = (0u64, 0u64);
            for c in 2..=cmax { for e in 1..2 * c {
                if gcd(c, e) != 1 { continue; }
                let l = law2(c, e);
                let (mn, m) = min_phi(c, e, l + 8);
                n += 1;
                if mn != l { bad += 1; println!("MISMATCH c={} e={} law={} min={} m={:?}", c, e, l, mn, m); }
                else if verbose { println!("c={} e={} K={} m={:?}", c, e, mn, m); }
            } }
            println!("pairs={} mismatches={}", n, bad);
        }
        Some("quot") => {
            let c: i128 = args[2].parse().unwrap(); let e: i128 = args[3].parse().unwrap();
            let d: usize = args[4].parse().unwrap(); let g = read_bfile(&args[5]);
            quot(c, e, d, &g);
        }
        Some("quotm") => {
            let mu: Vec<i64> = args[2].split(',').map(|s| s.parse().unwrap()).collect();
            let d: usize = args[3].parse().unwrap(); let g = read_bfile(&args[4]);
            quotm(&mu, d, &g);
        }
        Some("brute") => { // brute CMAX : compare brute force (deg<=5,|m|<=3) with law, c<=CMAX
            let cmax: i64 = args[2].parse().unwrap(); let mut bad = 0; let mut n = 0;
            for c in 2..=cmax { for e in 1..2 * c { if gcd(c, e) != 1 { continue; }
                let (f, m) = brute(&[c, -e, c], 5, 3); n += 1;
                if f != law2(c, e) { bad += 1; println!("BRUTE MISMATCH c={} e={} law={} brute={} m={:?}", c, e, law2(c, e), f, m); }
            } }
            println!("brute: pairs={} mismatches={}", n, bad);
        }
        Some("brutemu") => {
            let mu: Vec<i64> = args[2].split(',').map(|s| s.parse().unwrap()).collect();
            println!("{:?}", brute(&mu, args[3].parse().unwrap(), args[4].parse().unwrap()));
        }
        _ => eprintln!("usage: devlaw bfs D | min CMAX [v] | len a0,a1,.. [cap]"),
    }
}
