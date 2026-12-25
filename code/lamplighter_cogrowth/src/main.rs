//! Cogrowth of F wr Z for S'_F = {f t^{+-1} f'} ("switch, step, switch") against the closed form.
//!
//! brute  : words counted in the group itself (states = lamps + position, literal generators),
//!          a(2h) = sum_g c_h(g)^2 because the generating set is symmetric.  Done for S'_F and for S_F.
//! dp     : exact big-integer DP over closed paths, state (left end, right end, position), weight m^(2n-#vertices).
//! closed : a'(2n) = m^(4n-1) [q^n] (1+q)^(2n) (1 - 2(m-1) q/(1-q) + 2(m-1)^2 sum k m^-k q^k/(1-q^k)),
//!          which is 1 + (A(mz)-1)/m with A as in Proposition lgen, by Lagrange inversion of q/(1+q)^2 = m^2 z^2.
//! asym   : floating point return probability against the asymptotics printed in Pak's survey.
//! The allocator aborts the program above 1 GB.
use std::alloc::{GlobalAlloc, Layout, System};
use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};
use std::io::Write;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::time::Instant;

const CAP: usize = 1_000_000_000;
static USED: AtomicUsize = AtomicUsize::new(0);
static PEAK: AtomicUsize = AtomicUsize::new(0);
struct Capped;
unsafe impl GlobalAlloc for Capped {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        let u = USED.fetch_add(l.size(), Relaxed) + l.size();
        if u > CAP {
            std::process::abort();
        }
        PEAK.fetch_max(u, Relaxed);
        System.alloc(l)
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        USED.fetch_sub(l.size(), Relaxed);
        System.dealloc(p, l)
    }
}
#[global_allocator]
static A: Capped = Capped;

// ---------- big naturals, little endian, no trailing zeros ----------
type Big = Vec<u64>;
fn trim(a: &mut Big) {
    while a.last() == Some(&0) {
        a.pop();
    }
}
fn mul_small(a: &mut Big, k: u64) {
    let mut c = 0u128;
    for x in a.iter_mut() {
        let t = *x as u128 * k as u128 + c;
        *x = t as u64;
        c = t >> 64;
    }
    if c > 0 {
        a.push(c as u64);
    }
    trim(a);
}
fn div_small(a: &mut Big, k: u64) {
    let mut r = 0u128;
    for x in a.iter_mut().rev() {
        let t = (r << 64) | *x as u128;
        *x = (t / k as u128) as u64;
        r = t % k as u128;
    }
    assert_eq!(r, 0, "inexact division");
    trim(a);
}
fn add(a: &mut Big, b: &[u64]) {
    if a.len() < b.len() {
        a.resize(b.len(), 0);
    }
    let mut c = 0u128;
    for (i, x) in a.iter_mut().enumerate() {
        let t = *x as u128 + *b.get(i).unwrap_or(&0) as u128 + c;
        *x = t as u64;
        c = t >> 64;
    }
    if c > 0 {
        a.push(c as u64);
    }
}
fn sub(a: &mut Big, b: &[u64]) {
    let mut c = 0i128;
    for (i, x) in a.iter_mut().enumerate() {
        let t = *x as i128 - *b.get(i).unwrap_or(&0) as i128 + c;
        *x = t as u64;
        c = t >> 64;
    }
    assert!(c == 0 && b.len() <= a.len(), "negative");
    trim(a);
}
fn mul(a: &Big, b: &Big) -> Big {
    let mut r = vec![0u64; a.len() + b.len()];
    for (i, &x) in a.iter().enumerate() {
        let mut c = 0u128;
        for (j, &y) in b.iter().enumerate() {
            let t = x as u128 * y as u128 + r[i + j] as u128 + c;
            r[i + j] = t as u64;
            c = t >> 64;
        }
        r[i + b.len()] = c as u64;
    }
    trim(&mut r);
    r
}
fn pow(m: u64, e: usize) -> Big {
    let mut a = vec![1];
    for _ in 0..e {
        mul_small(&mut a, m);
    }
    a
}
fn dec(a: &Big) -> String {
    let mut a = a.clone();
    let mut parts = vec![];
    while !a.is_empty() {
        let mut r = 0u128;
        for x in a.iter_mut().rev() {
            let t = (r << 64) | *x as u128;
            *x = (t / 1_000_000_000_000_000_000) as u64;
            r = t % 1_000_000_000_000_000_000;
        }
        trim(&mut a);
        parts.push(r as u64);
    }
    let mut s = parts.pop().map_or("0".into(), |x| x.to_string());
    for p in parts.iter().rev() {
        s += &format!("{p:018}");
    }
    s
}
fn from_u128(x: u128) -> Big {
    let mut a = vec![x as u64, (x >> 64) as u64];
    trim(&mut a);
    a
}

// ---------- closed form ----------
/// a(2n) for S_F
fn closed_a(m: u64, n: usize) -> Big {
    if n == 0 {
        return vec![1];
    }
    // m^n h_k >= or < 0: positive part 2(m-1)^2 sum_{d|k} d m^(n-d), negative part 2(m-1) m^n
    let mut pows = vec![vec![1u64]];
    for i in 0..n {
        let mut p = pows[i].clone();
        mul_small(&mut p, m);
        pows.push(p);
    }
    let mut lam: Vec<Big> = vec![vec![]; n + 1];
    for d in 1..=n {
        let mut t = pows[n - d].clone();
        mul_small(&mut t, 2 * (m - 1) * (m - 1) * d as u64);
        for k in (d..=n).step_by(d) {
            add(&mut lam[k], &t);
        }
    }
    let mut binom: Big = vec![1]; // C(2n, n-k), from k = n down
    let (mut pos, mut neg): (Big, Big) = (vec![], vec![]);
    for k in (0..=n).rev() {
        if k == 0 {
            add(&mut pos, &mul(&binom, &pows[n]));
        } else {
            add(&mut pos, &mul(&binom, &lam[k]));
            let mut t = mul(&binom, &pows[n]);
            mul_small(&mut t, 2 * (m - 1));
            add(&mut neg, &t);
            let j = (n - k) as u64;
            mul_small(&mut binom, 2 * n as u64 - j);
            div_small(&mut binom, j + 1);
        }
    }
    sub(&mut pos, &neg);
    mul(&pos, &pows[n])
}
/// a'(2n) = m^(2n-1) a(2n), the remark
fn closed_sws(m: u64, n: usize) -> Big {
    if n == 0 {
        return vec![1];
    }
    mul(&closed_a(m, n), &pow(m, 2 * n - 1))
}

// ---------- brute force in the group ----------
#[derive(Default)]
struct H(u64);
impl Hasher for H {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, _: &[u8]) {
        unreachable!()
    }
    fn write_u64(&mut self, x: u64) {
        let y = (x ^ (x >> 31)).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        self.0 = y ^ (y >> 29);
    }
}
type Map = HashMap<u64, u64, BuildHasherDefault<H>>;
struct Grp {
    name: &'static str,
    m: usize,
    mul: Vec<usize>,
}
fn cyclic(name: &'static str, m: usize) -> Grp {
    Grp { name, m, mul: (0..m * m).map(|i| (i / m + i % m) % m).collect() }
}
fn s3() -> Grp {
    let p = [[0, 1, 2], [1, 2, 0], [2, 0, 1], [1, 0, 2], [0, 2, 1], [2, 1, 0]];
    let mut t = vec![];
    for a in p {
        for b in p {
            let c = [a[b[0]], a[b[1]], a[b[2]]];
            t.push(p.iter().position(|x| *x == c).unwrap());
        }
    }
    Grp { name: "S3", m: 6, mul: t }
}
/// a generator as (lamp at pos-1, lamp at pos, lamp at pos+1, move), positions relative to the walker
type Gen = ([usize; 3], i64);
fn gens(g: &Grp, sws: bool) -> Vec<Gen> {
    let inv = |f: usize| (0..g.m).find(|&x| g.mul[f * g.m + x] == 0).unwrap();
    let mut v: Vec<Gen> = vec![];
    for f in 0..g.m {
        if sws {
            for f2 in 0..g.m {
                v.push(([0, f, f2], 1));
                v.push(([f2, f, 0], -1));
            }
        } else {
            v.push(([0, f, 0], 1));
            v.push(([inv(f), 0, 0], -1));
        }
    }
    let mut w = v.clone();
    w.sort();
    w.dedup();
    assert_eq!(w.len(), if sws { 2 * g.m * g.m } else { 2 * g.m });
    // symmetric: inverse of (l,c,r;+1) is (c^-1 at -1, r^-1 at 0; -1), and conversely
    for (l, s) in &v {
        let i = if *s == 1 { ([inv(l[1]), inv(l[2]), 0], -1) } else { ([0, inv(l[0]), inv(l[1])], 1) };
        assert!(w.contains(&i));
    }
    v
}
fn brute(g: &Grp, sws: bool, out: &mut impl Write) -> usize {
    let t0 = Instant::now();
    let bits = (g.m as u64).next_power_of_two().trailing_zeros() as usize;
    let hmax = ((64 - 6) / bits - 1) / 2; // window [-hmax, hmax], 6 bits for the position
    let mask = (1u64 << bits) - 1;
    let gs = gens(g, sws);
    let off = hmax as i64;
    let mut cur = Map::default();
    cur.insert((off as u64) << 58, 1);
    let mut last = 0;
    for h in 0..=hmax.min(31) {
        let s: u128 = cur.values().map(|&c| c as u128 * c as u128).sum();
        let want = if sws { closed_sws(g.m as u64, h) } else { closed_a(g.m as u64, h) };
        let ok = from_u128(s) == want;
        writeln!(out, "brute F={} set={} n={} count={} states={} match={}", g.name, if sws { "S'" } else { "S" }, 2 * h, s, cur.len(), ok).unwrap();
        out.flush().unwrap();
        assert!(ok, "MISMATCH");
        last = 2 * h;
        let ub = (gs.len() as f64).log2() * (h + 1) as f64; // c_h fits u64, squares fit u128
        // table for up to 7/8 load, doubling during a resize, next to the current table
        let est = cur.len() * (2 * g.m + 1);
        let need = ((est * 8 / 7).next_power_of_two() * 17) * 3 / 2 + USED.load(Relaxed);
        if h == hmax || ub > 62.0 || need > CAP * 9 / 10 {
            break;
        }
        let mut nx = Map::default();
        for (&k, &c) in &cur {
            let p = (k >> 58) as i64;
            for (l, d) in &gs {
                let mut q = k;
                for (i, &f) in l.iter().enumerate() {
                    if f != 0 {
                        let sh = (p + i as i64 - 1) as usize * bits;
                        let old = (q >> sh & mask) as usize;
                        q = q & !(mask << sh) | (g.mul[old * g.m + f] as u64) << sh;
                    }
                }
                q = q & ((1 << 58) - 1) | ((p + d) as u64) << 58;
                *nx.entry(q).or_insert(0) += c;
            }
        }
        cur = nx;
    }
    println!("brute F={} {}: n<={} all match, {:.2}s", g.name, if sws { "S'" } else { "S" }, last, t0.elapsed().as_secs_f64());
    last
}

// ---------- path DP ----------
fn dp(m: u64, nmax: usize, out: &mut impl Write) {
    let t0 = Instant::now();
    let w = nmax / 2; // a closed path of length n spans at most n/2 edges
    let limbs = ((2 * m * m) as f64).log2() as usize * nmax / 64 + nmax / 64 + 2;
    let mut base = vec![vec![0usize; w + 1]; w + 1]; // (a,b) with a+b<=w: a = -lo, b = hi
    let mut tot = 0;
    for a in 0..=w {
        for b in 0..=w - a {
            base[a][b] = tot;
            tot += a + b + 1;
        }
    }
    println!("dp m={m}: {tot} states, {limbs} limbs");
    let mut cur = vec![0u64; tot * limbs];
    let mut nx = vec![0u64; tot * limbs];
    // after one step: two vertices, weight m^(2-2) = 1
    cur[(base[0][1] + 1) * limbs] = 1;
    cur[base[1][0] * limbs] = 1;
    let mut tp = Instant::now();
    let addmul = |d: &mut [u64], s: &[u64], k: u64| {
        let mut c = 0u128;
        for (x, y) in d.iter_mut().zip(s) {
            let t = *y as u128 * k as u128 + *x as u128 + c;
            *x = t as u64;
            c = t >> 64;
        }
        assert_eq!(c, 0, "limb overflow");
    };
    for n in 2..=nmax {
        nx.fill(0);
        let act = (2 * (n - 1) * (m as f64 * m as f64 * 2.0).log2().ceil() as usize / 128 + 2).min(limbs);
        for a in 0..=w {
            for b in 0..=w - a {
                for p in 0..=a + b {
                    let i = (base[a][b] + p) * limbs;
                    let s = &cur[i..i + act];
                    if s.iter().all(|&x| x == 0) {
                        continue;
                    }
                    // up
                    if p < a + b {
                        let j = (base[a][b] + p + 1) * limbs;
                        addmul(&mut nx[j..j + act], s, m * m);
                    } else if a + b < w {
                        let j = (base[a][b + 1] + p + 1) * limbs;
                        addmul(&mut nx[j..j + act], s, m);
                    }
                    // down
                    if p > 0 {
                        let j = (base[a][b] + p - 1) * limbs;
                        addmul(&mut nx[j..j + act], s, m * m);
                    } else if a + b < w {
                        let j = base[a + 1][b] * limbs;
                        addmul(&mut nx[j..j + act], s, m);
                    }
                }
            }
        }
        std::mem::swap(&mut cur, &mut nx);
        let mut s: Big = vec![];
        for a in 0..=w {
            for b in 0..=w - a {
                let i = (base[a][b] + a) * limbs;
                add(&mut s, &cur[i..i + limbs]);
            }
        }
        trim(&mut s);
        let ok = if n % 2 == 1 { s.is_empty() } else { s == closed_sws(m, n / 2) };
        if n % 2 == 0 {
            writeln!(out, "dp m={m} n={n} count={} match={ok}", dec(&s)).unwrap();
            out.flush().unwrap();
        }
        assert!(ok, "MISMATCH m={m} n={n}");
        if tp.elapsed().as_secs() >= 10 {
            println!("  n={n}/{nmax} {:.0}s", t0.elapsed().as_secs_f64());
            tp = Instant::now();
        }
    }
    println!("dp m={m}: n<={nmax} all match, {:.2}s", t0.elapsed().as_secs_f64());
}

// ---------- asymptotics for F = Z/2 ----------
fn asym(out: &mut impl Write) {
    use std::f64::consts::{LN_2, PI};
    let k = 2f64.powf(2. / 3.) * PI.powf(5. / 6.) / (3f64.sqrt() * LN_2.powf(2. / 3.));
    let c = 3. * 2f64.powf(1. / 3.) * (PI * LN_2).powf(2. / 3.); // as printed
    for e in [2, 3, 4, 5, 6, 7, 8] {
        let n = 10f64.powi(e);
        // log p(2n), p(N) = a'(N)/8^N = (1/2) sum_M 2^-M sum_{j<M} cos(j pi/M)^N
        let top = -(c / 2.) * n.cbrt();
        let mut s = 0.;
        let mm = (20. * n.cbrt()) as usize + 200;
        for mi in 2..mm {
            for j in 1..mi {
                let x = (j as f64 * PI / mi as f64).cos().abs();
                let l = 2. * n * x.ln() - mi as f64 * LN_2 - top;
                if l > -60. {
                    s += l.exp();
                }
            }
        }
        let r = s / 2. / (k * n.powf(1. / 6.));
        let l = format!("asym n=1e{e}: p(2n)/(K n^(1/6) exp(-(C/2) n^(1/3))) = {r:.6}; -ln p(2n)/n^(1/3) = {:.4} (C printed {c:.4}, C/2 {:.4})", -((s / 2.).ln() + top) / n.cbrt(), c / 2.);
        println!("{l}");
        writeln!(out, "{l}").unwrap();
    }
}

fn main() {
    let t0 = Instant::now();
    let nmax: usize = std::env::args().nth(1).map_or(360, |s| s.parse().unwrap());
    let mut out = std::fs::File::create(concat!(env!("CARGO_MANIFEST_DIR"), "/data/results.txt")).unwrap();
    for g in [cyclic("Z2", 2), cyclic("Z3", 3), cyclic("Z4", 4), s3()] {
        brute(&g, true, &mut out);
        brute(&g, false, &mut out);
    }
    asym(&mut out);
    dp(3, nmax.min(200), &mut out);
    dp(2, nmax, &mut out);
    let l = format!("ALL MATCH; total {:.1}s, peak heap {} MB", t0.elapsed().as_secs_f64(), PEAK.load(Relaxed) / 1_000_000);
    println!("{l}");
    writeln!(out, "{l}").unwrap();
}
