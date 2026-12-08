// Referee checks for collision.tex. Exact where stated; mod-p BFS otherwise.
use std::collections::{HashMap, HashSet};
use std::env;

// ---------- number theory ----------
fn mulmod(a: u64, b: u64, m: u64) -> u64 { ((a as u128 * b as u128) % m as u128) as u64 }
fn powmod(mut a: u64, mut e: u64, m: u64) -> u64 {
    let mut r = 1u64; a %= m;
    while e > 0 { if e & 1 == 1 { r = mulmod(r, a, m); } a = mulmod(a, a, m); e >>= 1; }
    r
}
fn is_prime(n: u64) -> bool {
    if n < 2 { return false; }
    for p in [2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] { if n % p == 0 { return n == p; } }
    let mut d = n - 1; let mut s = 0; while d % 2 == 0 { d /= 2; s += 1; }
    'outer: for a in [2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] {
        let mut x = powmod(a, d, n);
        if x == 1 || x == n - 1 { continue; }
        for _ in 1..s { x = mulmod(x, x, n); if x == n - 1 { continue 'outer; } }
        return false;
    }
    true
}
fn primes_below(start: u64, k: usize) -> Vec<u64> {
    let mut v = vec![]; let mut x = start;
    while v.len() < k { x -= 1; if is_prime(x) { v.push(x); } }
    v
}
fn inv(a: u64, p: u64) -> u64 { powmod(a, p - 2, p) }
fn md(x: i128, p: u64) -> u64 { let r = x % p as i128; (if r < 0 { r + p as i128 } else { r }) as u64 }

// ---------- orthoscheme ----------
// normal m_j and offset b_j (hyperplane m.x = b), legs a[0..n] = a_1..a_n
fn normal(a: &[i128], j: usize) -> (Vec<i128>, i128) {
    let n = a.len();
    let mut v = vec![0i128; n];
    if j == 0 { v[0] = 1; return (v, a[0]); }
    if j == n { v[n - 1] = 1; return (v, 0); }
    v[j - 1] = a[j]; v[j] = -a[j - 1];
    (v, 0)
}
fn qnorm(a: &[i128], j: usize) -> i128 { let (v, _) = normal(a, j); v.iter().map(|x| x * x).sum() }

// ---------- RACG W_n (generators 0..=n, i,j commute iff |i-j|>=2) ----------
fn commute(i: u8, j: u8) -> bool { (i as i32 - j as i32).abs() >= 2 }
fn racg_reduce(w: &[u8]) -> Vec<u8> {
    let mut w = w.to_vec();
    'again: loop {
        for i in 0..w.len() {
            for j in i + 1..w.len() {
                if w[j] == w[i] { w.remove(j); w.remove(i); continue 'again; }
                if !commute(w[i], w[j]) { break; }
            }
        }
        return w;
    }
}
fn inverse(w: &[u8]) -> Vec<u8> { w.iter().rev().cloned().collect() }
fn cat(a: &[u8], b: &[u8]) -> Vec<u8> { let mut v = a.to_vec(); v.extend_from_slice(b); v }

// W_n growth coefficients: 1/I(-t/(1+t)), I = independence polynomial of path on n+1 vertices
fn wn_coeffs(n: usize, dmax: usize) -> Vec<i128> {
    // independence poly coefficients
    let m = n + 1;
    // count independent k-subsets of path P_m: C(m-k+1, k)
    let binom = |a: i64, b: i64| -> i128 { if b < 0 || a < b { return 0; } let mut r: i128 = 1; for i in 0..b { r = r * (a - i) as i128 / (i + 1) as i128; } r };
    let ind: Vec<i128> = (0..=m).map(|k| binom(m as i64 - k as i64 + 1, k as i64)).collect();
    // denominator series: sum_k ind[k] (-t)^k (1+t)^{-k} ; multiply through by (1+t)^m:
    // W = (1+t)^m / sum_k ind[k] (-t)^k (1+t)^{m-k}
    let mut den = vec![0i128; m + 1];
    for k in 0..=m {
        if ind[k] == 0 { continue; }
        for j in 0..=(m - k) { den[k + j] += ind[k] * (if k % 2 == 0 { 1 } else { -1 }) * binom((m - k) as i64, j as i64); }
    }
    let mut num = vec![0i128; dmax + 1];
    for j in 0..=m.min(dmax) { num[j] = binom(m as i64, j as i64); }
    let mut w = vec![0i128; dmax + 1];
    for d in 0..=dmax {
        let mut s = num[d];
        for k in 1..=d.min(m) { s -= den[k] * w[d - k]; }
        w[d] = s / den[0];
    }
    w
}

// ---------- exact (CRT) check that the linear part of a word is the identity ----------
// returns true iff prod (q_i s_i) == (prod q_i) I exactly (|entries| <= D by orthogonality)
fn exact_linear_identity(a: &[i128], w: &[u8]) -> bool {
    let n = a.len();
    let logd: f64 = w.iter().map(|&j| (qnorm(a, j as usize) as f64).log2()).sum();
    let k = ((logd + 3.0) / 60.0).ceil() as usize + 1;
    let ps = primes_below(1u64 << 61, k);
    for &p in &ps {
        let mut m = vec![vec![0u64; n]; n];
        for i in 0..n { m[i][i] = 1; }
        let mut dd = 1u64;
        for &j in w {
            let (v, _) = normal(a, j as usize);
            let q = qnorm(a, j as usize);
            dd = mulmod(dd, md(q, p), p);
            // M <- M (qI - 2 v v^T)
            let vm: Vec<u64> = v.iter().map(|&x| md(x, p)).collect();
            let mut mv = vec![0u64; n];
            for r in 0..n { let mut s = 0u64; for c in 0..n { s = (s + mulmod(m[r][c], vm[c], p)) % p; } mv[r] = s; }
            let qm = md(q, p);
            for r in 0..n { for c in 0..n {
                let t = mulmod(2 * mv[r] % p, vm[c], p);
                m[r][c] = (mulmod(m[r][c], qm, p) + p - t) % p;
            } }
        }
        for r in 0..n { for c in 0..n {
            let want = if r == c { dd } else { 0 };
            if m[r][c] != want { return false; }
        } }
    }
    true
}

// same, but for two words: N1*D2 == N2*D1 (both linear parts equal), exact, |diff|<=2 D1 D2
fn exact_linear_equal(a: &[i128], w1: &[u8], w2: &[u8]) -> bool {
    let mut w = w1.to_vec(); w.extend(inverse(w2));
    exact_linear_identity(a, &w)
}

// ---------- mod-p BFS over the group generated by the (linear or affine) facet maps ----------
struct Gens { n: usize, aff: bool, lin: Vec<Vec<u64>>, mv: Vec<(Vec<u64>, u64)>, t0: u64, p: u64 }
fn gens(a: &[i128], aff: bool, p: u64) -> Gens {
    let n = a.len();
    let mut mv = vec![];
    for j in 0..=n {
        let (v, _) = normal(a, j); let q = qnorm(a, j);
        assert!(md(q, p) != 0);
        let c = mulmod(2, inv(md(q, p), p), p);
        mv.push((v.iter().map(|&x| md(x, p)).collect(), c));
    }
    Gens { n, aff, lin: vec![], mv, t0: md(2 * a[0], p), p }
}
// element layout: n*n linear (row-major) then n translation (if aff)
fn apply<const K: usize>(g: &Gens, x: &[u32; K], i: usize) -> [u32; K] {
    let n = g.n; let p = g.p;
    let (ref m, c) = g.mv[i];
    let mut y = *x;
    // translation update first (uses old linear): b += L t_i ; t_0 = 2a1 e1
    if g.aff && i == 0 {
        for r in 0..n { y[n * n + r] = ((x[n * n + r] as u64 + (x[r * n] as u64) * g.t0 % p) % p) as u32; }
    }
    for r in 0..n {
        let mut s = 0u64;
        for k in 0..n { s = (s + (x[r * n + k] as u64) * m[k]) % p; }
        let s = (s * c) % p;
        for k in 0..n {
            let t = (s * m[k]) % p;
            y[r * n + k] = ((x[r * n + k] as u64 + p - t) % p) as u32;
        }
    }
    let _ = &g.lin;
    y
}
fn ident<const K: usize>(n: usize) -> [u32; K] { let mut x = [0u32; K]; for i in 0..n { x[i * n + i] = 1; } x }

fn word_of(w: u128, len: usize) -> Vec<u8> { (0..len).map(|k| ((w >> (4 * k)) & 15) as u8).collect() }

// returns sphere sizes, and (if witness) first-witness words
fn bfs<const K: usize>(g: &Gens, dmax: usize, witness: bool, maxwit: usize) -> (Vec<u64>, Vec<(usize, Vec<u8>)>) {
    let n = g.n;
    let id: [u32; K] = ident(n);
    let mut sizes = vec![1u64];
    let mut wits = vec![];
    if !witness {
        let mut prev: HashSet<[u32; K]> = HashSet::new();
        let mut cur: HashSet<[u32; K]> = HashSet::new(); cur.insert(id);
        for _d in 1..=dmax {
            let mut next: HashSet<[u32; K]> = HashSet::with_capacity(cur.len() * 3);
            for x in cur.iter() { for i in 0..=n { let y = apply(g, x, i); if !prev.contains(&y) { next.insert(y); } } }
            sizes.push(next.len() as u64);
            prev = cur; cur = next;
        }
        return (sizes, wits);
    }
    let mut prev: HashMap<[u32; K], u128> = HashMap::new();
    let mut cur: HashMap<[u32; K], u128> = HashMap::new(); cur.insert(id, 0);
    for d in 1..=dmax {
        let mut next: HashMap<[u32; K], u128> = HashMap::with_capacity(cur.len() * 3);
        for (x, &w) in cur.iter() {
            for i in 0..=n {
                let y = apply(g, x, i);
                let wy = w | ((i as u128) << (4 * (d - 1)));
                let wyv = word_of(wy, d);
                if let Some(&w2) = prev.get(&y) {
                    let u = cat(&wyv, &inverse(&word_of(w2, d - 2)));
                    let r = racg_reduce(&u);
                    if !r.is_empty() && wits.len() < maxwit { wits.push((d, r)); }
                    continue;
                }
                if let Some(&w2) = next.get(&y) {
                    let u = cat(&wyv, &inverse(&word_of(w2, d)));
                    let r = racg_reduce(&u);
                    if !r.is_empty() && wits.len() < maxwit { wits.push((d, r)); }
                    continue;
                }
                // only keep reduced representatives
                if racg_reduce(&wyv).len() == d { next.insert(y, wy); }
            }
        }
        sizes.push(next.len() as u64);
        prev = cur; cur = next;
        if !wits.is_empty() && witness && wits.len() >= maxwit { break; }
    }
    (sizes, wits)
}

fn run_bfs(a: &[i128], aff: bool, dmax: usize, p: u64, witness: bool, maxwit: usize) -> (Vec<u64>, Vec<(usize, Vec<u8>)>) {
    let g = gens(a, aff, p);
    let n = a.len();
    macro_rules! go { ($k:expr) => { bfs::<$k>(&g, dmax, witness, maxwit) } }
    match (aff, n) {
        (false, 2) => go!(4), (false, 3) => go!(9), (false, 4) => go!(16), (false, 5) => go!(25), (false, 6) => go!(36),
        (true, 2) => go!(6), (true, 3) => go!(12), (true, 4) => go!(20), (true, 5) => go!(30), (true, 6) => go!(42),
        _ => panic!("unsupported"),
    }
}

fn parse_legs(s: &str) -> Vec<i128> { s.split(',').map(|x| x.trim().parse().unwrap()).collect() }
fn parse_word(s: &str) -> Vec<u8> { s.split(',').filter(|x| !x.is_empty()).map(|x| x.trim().parse().unwrap()).collect() }

fn gcd(a: i128, b: i128) -> i128 { if b == 0 { a.abs() } else { gcd(b, a % b) } }

fn main() {
    let args: Vec<String> = env::args().collect();
    let p31 = primes_below(1u64 << 31, 2);
    match args[1].as_str() {
        "wn" => { let n: usize = args[2].parse().unwrap(); let d: usize = args[3].parse().unwrap(); println!("{:?}", wn_coeffs(n, d)); }
        "racg" => { let w = parse_word(&args[2]); let r = racg_reduce(&w); println!("len {} -> {} : {:?}", w.len(), r.len(), r); }
        "exact" => { let a = parse_legs(&args[2]); let w = parse_word(&args[3]); println!("linear identity exact: {}", exact_linear_identity(&a, &w)); }
        "bfs" => {
            let aff = args[2] == "aff"; let a = parse_legs(&args[3]); let d: usize = args[4].parse().unwrap();
            let pi: usize = args.get(5).map(|x| x.parse().unwrap()).unwrap_or(0);
            let (s, _) = run_bfs(&a, aff, d, p31[pi], false, 0);
            let w = wn_coeffs(a.len(), d);
            let first = (0..=d).find(|&k| (s[k] as i128) < w[k]);
            println!("legs {:?} {} p={} sizes {:?}", a, if aff {"affine"} else {"point"}, p31[pi], s);
            println!("W_n      {:?}", w);
            println!("first deviation: {:?}", first);
        }
        "wit" => {
            // point-group witness search; exact certification of each witness
            let a = parse_legs(&args[2]); let d: usize = args[3].parse().unwrap();
            let (s, wits) = run_bfs(&a, false, d, p31[0], true, 3);
            let w = wn_coeffs(a.len(), d);
            let first = (0..s.len()).find(|&k| (s[k] as i128) < w[k]);
            println!("legs {:?} sizes {:?} first dev {:?}", a, s, first);
            for (dd, r) in wits { println!("  witness at layer {} reduced len {} exact={} : {:?}", dd, r.len(), exact_linear_identity(&a, &r), r); }
        }
        "scan" => {
            // primitive tuples with pairwise distinct entries <= m, up to reversal; point group, depth d
            let n: usize = args[2].parse().unwrap(); let m: i128 = args[3].parse().unwrap(); let d: usize = args[4].parse().unwrap();
            let w = wn_coeffs(n, d);
            let mut tup = vec![1i128; n];
            let mut tuples: Vec<Vec<i128>> = vec![];
            loop {
                let distinct = (0..n).all(|i| (i + 1..n).all(|j| tup[i] != tup[j]));
                let g = tup.iter().fold(0, |acc, &x| gcd(acc, x));
                let rev: Vec<i128> = tup.iter().rev().cloned().collect();
                if distinct && g == 1 && tup <= rev { tuples.push(tup.clone()); }
                // increment
                let mut k = n; loop { if k == 0 { break; } k -= 1; if tup[k] < m { tup[k] += 1; for j in k + 1..n { tup[j] = 1; } break; } else if k == 0 { k = usize::MAX; break; } }
                if k == usize::MAX { break; }
            }
            let total = tuples.len();
            let nth: usize = env::var("THREADS").ok().and_then(|x| x.parse().ok()).unwrap_or(6);
            let mut fails: Vec<(Vec<i128>, usize, bool)> = vec![];
            std::thread::scope(|sc| {
                let hs: Vec<_> = (0..nth).map(|ti| { let tuples = &tuples; let w = &w; let p31 = &p31; sc.spawn(move || {
                    let mut out = vec![];
                    for tup in tuples.iter().skip(ti).step_by(nth) {
                        let (s1, _) = run_bfs(tup, false, d, p31[0], false, 0);
                        let f1 = (0..=d).find(|&k| (s1[k] as i128) < w[k]);
                        if let Some(f1) = f1 {
                            let (s2, _) = run_bfs(tup, false, d, p31[1], false, 0);
                            let f2 = (0..=d).find(|&k| (s2[k] as i128) < w[k]);
                            out.push((tup.clone(), f1, f2 == Some(f1)));
                        }
                    }
                    out }) }).collect();
                for h in hs { fails.extend(h.join().unwrap()); }
            });
            fails.sort();
            println!("n={} m={} depth={} tuples(up to reversal)={} failures={}", n, m, d, total, fails.len());
            let mut hist: HashMap<usize, usize> = HashMap::new();
            for (t, f, both) in &fails {
                *hist.entry(*f).or_insert(0) += 1;
                let fam = if n == 4 {
                    let (a1, a2, a3, a4) = (t[0], t[1], t[2], t[3]);
                    let f1 = a1 * a3 == a2 * a4;
                    let f2 = a4 * (a1 * a1 - a2 * a2).abs() == 2 * a1 * a2 * a3;
                    let f3 = a1 * (a3 * a3 - a4 * a4).abs() == 2 * a2 * a3 * a4;
                    format!("fam1={} fam2={} fam3={}", f1, f2, f3)
                } else if n == 5 {
                    format!("a1a3=a2a4:{} a2a4=a3a5:{}", t[0] * t[2] == t[1] * t[3], t[1] * t[3] == t[2] * t[4])
                } else { String::new() };
                println!("  {:?} dev at {} (both primes agree: {}) {}", t, f, both, fam);
            }
            println!("histogram {:?}", hist);
        }
        "fam" => fam_checks(),
        "famw" => { let w = parse_word(&args[2]); let g: i128 = args[3].parse().unwrap(); let mut ok = true; for t in 1..=g { for s in 1..=g { let a = vec![1, t, t * s, s]; if !exact_linear_identity(&a, &w) { ok = false; } } } println!("fam1 grid {}x{} word len {} identity everywhere: {} ; at (1,2,5,7): {} ; racg len {}", g, g, w.len(), ok, exact_linear_identity(&[1,2,5,7], &w), racg_reduce(&w).len()); }
        _ => println!("?"),
    }
}

// grid identity checks for the three 4D families
fn fam_checks() {
    let r = |s: &str| -> Vec<u8> { s.chars().filter(|c| c.is_ascii_digit()).map(|c| c as u8 - b'0').collect() };
    let f1 = (r("12103214"), r("03214323"));
    let f2 = (r("101210103210"), r("032101432134"));
    let f3 = (r("121034321434"), r("034321434323"));
    // family, words, param, (T range), (S range)
    type P = fn(i128, i128) -> Vec<i128>;
    let cases: Vec<(&str, &(Vec<u8>, Vec<u8>), P, i128, i128)> = vec![
        ("fam1 (1,t,ts,s)", &f1, |t, s| vec![1, t, t * s, s], 33, 33),
        ("fam2- (2t,2t^2,s(1-t^2),2ts)", &f2, |t, s| vec![2 * t, 2 * t * t, s * (1 - t * t), 2 * t * s], 97, 49),
        ("fam2+ (2t,2t^2,s(t^2-1),2ts)", &f2, |t, s| vec![2 * t, 2 * t * t, s * (t * t - 1), 2 * t * s], 97, 49),
        ("fam3- (2ts,s(t^2-1),2t^2,2t)", &f3, |t, s| vec![2 * t * s, s * (t * t - 1), 2 * t * t, 2 * t], 97, 49),
        ("fam3+ (2ts,s(1-t^2),2t^2,2t)", &f3, |t, s| vec![2 * t * s, s * (1 - t * t), 2 * t * t, 2 * t], 97, 49),
    ];
    for (name, (w1, w2), par, tn, sn) in cases {
        let mut ok = true; let mut cnt = 0;
        for t in 2..(2 + tn) { for s in 1..(1 + sn) {
            let a = par(t, s);
            if a.iter().any(|&x| x == 0) { ok = false; }
            if !exact_linear_equal(&a, w1, w2) { ok = false; println!("  FAIL at {:?}", a); }
            cnt += 1;
        } }
        // nonvanishing off the locus
        let off = exact_linear_equal(&[1, 2, 5, 7], w1, w2);
        let u = cat(w1, &inverse(w2));
        let ur = racg_reduce(&u);
        // commutator [u, R0 u R0]
        let v = cat(&cat(&[0], &u), &[0]);
        let comm = cat(&cat(&u, &v), &cat(&inverse(&u), &inverse(&v)));
        let cr = racg_reduce(&comm);
        println!("{}: grid points {} all equal: {} | equal at (1,2,5,7): {} | |u|red={} |[u,R0uR0]|red={}", name, cnt, ok, off, ur.len(), cr.len());
    }
}
