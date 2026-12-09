// Independent brute-force check of Theorem W: |g|_w = ca*E(g) + cnu*V(g) on Gamma.
// Elements: (s, k, P) with P = sum p_m t^m (sparse, sorted), affine map z -> s t^k z + P.
// Right multiplication: g*a: k+1, P += s(t^k - t^{k+1}); g*a^-1: k-1, P += s(t^k - t^{k-1}); g*nu: s -> -s.
// Formula E,V from gamma.tex Definition (x_j = prefix sums of p, phi_j=(x_j+tau_j)/2).
use std::collections::HashMap;
use std::env;

type P = Vec<(i16, i16)>; // sorted by exponent, nonzero coeffs
#[derive(Clone, PartialEq, Eq, Hash)]
struct El { s: i8, k: i16, p: P }

fn add(p: &P, m: i16, c: i16) -> P {
    let mut out: P = Vec::with_capacity(p.len() + 1);
    let mut done = false;
    for &(e, v) in p {
        if !done && e >= m {
            if e == m { let nv = v + c; if nv != 0 { out.push((e, nv)); } done = true; continue; }
            else { if c != 0 { out.push((m, c)); } done = true; }
        }
        out.push((e, v));
    }
    if !done && c != 0 { out.push((m, c)); }
    out
}
fn mul(g: &El, gen: u8) -> El {
    match gen {
        0 => { let p = add(&add(&g.p, g.k, g.s as i16), g.k + 1, -(g.s as i16)); El { s: g.s, k: g.k + 1, p } }
        1 => { let p = add(&add(&g.p, g.k, g.s as i16), g.k - 1, -(g.s as i16)); El { s: g.s, k: g.k - 1, p } }
        _ => El { s: -g.s, k: g.k, p: g.p.clone() },
    }
}
// returns (E, V)
fn formula(g: &El) -> (i64, i64) {
    let k = g.k as i64;
    let (mut lo, mut hi) = (0i64.min(k), 0i64.max(k));
    if let (Some(f), Some(l)) = (g.p.first(), g.p.last()) { lo = lo.min(f.0 as i64); hi = hi.max(l.0 as i64); }
    lo -= 2; hi += 2;
    let n = (hi - lo + 1) as usize;
    let mut x = vec![0i64; n]; // x_j at index j-lo
    let mut pi = 0; let mut run = 0i64;
    for j in lo..=hi {
        while pi < g.p.len() && g.p[pi].0 as i64 == j { run += g.p[pi].1 as i64; pi += 1; }
        x[(j - lo) as usize] = run; // x_j = sum_{m<=j} p_m
    }
    assert!(run == 0, "P(1)!=0");
    let xj = |j: i64| -> i64 { x[(j - lo) as usize] };
    let tau = |j: i64| -> i64 { if 0 <= j && j < k { 1 } else if k <= j && j < 0 { -1 } else { 0 } };
    let phi = |j: i64| -> i64 { let v = xj(j) + tau(j); assert!(v % 2 == 0, "parity"); v / 2 };
    // hull
    let (mut l, mut r) = (0i64.min(k), 0i64.max(k));
    for j in lo..hi { if xj(j) != 0 { l = l.min(j); r = r.max(j + 1); } }
    let mut e = 0;
    for j in l..r { let a = xj(j).abs(); e += if a == 0 { 2 } else { a }; }
    let mut v = 0;
    for u in (lo + 1)..hi {
        let c = phi(u) - phi(u - 1) - if u == 0 { 1 } else { 0 };
        v += (c + if u == k && g.s == 1 { 1 } else { 0 }).abs();
    }
    (e, v)
}

struct Res { checked: u64, mism: u64, spheres: Vec<u64>, hist: HashMap<(i64, i64), u64>, ex: Vec<String> }

fn run(ca: u32, cn: u32, rad: u32, want_hist: bool) -> Res {
    let mut dist: HashMap<El, u32> = HashMap::new();
    let mut buckets: Vec<Vec<El>> = vec![Vec::new(); rad as usize + 1];
    let id = El { s: 1, k: 0, p: vec![] };
    dist.insert(id.clone(), 0);
    buckets[0].push(id);
    let mut res = Res { checked: 0, mism: 0, spheres: vec![0; rad as usize + 1], hist: HashMap::new(), ex: vec![] };
    for d in 0..=rad {
        let b = std::mem::take(&mut buckets[d as usize]);
        for g in b {
            if dist[&g] != d { continue; }
            res.spheres[d as usize] += 1;
            let (e, v) = formula(&g);
            let f = ca as i64 * e + cn as i64 * v;
            res.checked += 1;
            if f != d as i64 {
                res.mism += 1;
                if res.ex.len() < 5 { res.ex.push(format!("s={} k={} P={:?} dijkstra={} E={} V={} formula={}", g.s, g.k, g.p, d, e, v, f)); }
            }
            if want_hist { *res.hist.entry((e, v)).or_insert(0) += 1; }
            for gen in 0..3u8 {
                let w = if gen == 2 { cn } else { ca };
                let nd = d + w;
                if nd > rad { continue; }
                let h = mul(&g, gen);
                match dist.get(&h) {
                    Some(&o) if o <= nd => {}
                    _ => { dist.insert(h.clone(), nd); buckets[nd as usize].push(h); }
                }
            }
        }
        assert!(dist.len() < 3_500_000, "ball too large");
    }
    res
}

fn main() {
    // args: R0 then triples ca,cn,R
    let a: Vec<String> = env::args().collect();
    let r0: u32 = a[1].parse().unwrap();
    let r11 = run(1, 1, r0, true);
    println!("(1,1) R={} elements={} mismatches={}", r0, r11.checked, r11.mism);
    for e in &r11.ex { println!("  COUNTEREXAMPLE {}", e); }
    for t in &a[2..] {
        let v: Vec<u32> = t.split(',').map(|x| x.parse().unwrap()).collect();
        let (ca, cn, rad) = (v[0], v[1], v[2]);
        let (res, h);
        if ca == 1 && cn == 1 { res = run(1, 1, r0, false); h = r0; } else { res = run(ca, cn, rad, false); h = rad; }
        // predicted sphere sizes from (1,1)-ball histogram, valid for n<=r0
        let mut pred = vec![0u64; r0 as usize + 1];
        for (&(e, vv), &c) in &r11.hist {
            let n = ca as i64 * e + cn as i64 * vv;
            if n <= r0 as i64 { pred[n as usize] += c; }
        }
        let lim = h.min(r0) as usize;
        let sm = (0..=lim).all(|n| pred[n] == res.spheres[n]);
        println!("({},{}) R={} elements={} mismatches={} series_match_to_{}={}  {}",
            ca, cn, h, res.checked, res.mism, lim, sm,
            if res.mism == 0 && sm { "PASS" } else { "FAIL" });
        println!("  spheres: {:?}", res.spheres);
        if !sm { println!("  pred:    {:?}", &pred[..=lim]); }
        for e in &res.ex { println!("  COUNTEREXAMPLE {}", e); }
    }
}
