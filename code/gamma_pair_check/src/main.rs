// Independent referee BFS (written 2026-12-09, no code reused).
// Elements of G = <R0,R1,R2> as exact affine maps z -> e * t^k * conj^d(z) + P(t),
// P in Z[t,t^-1], t a formal unit with conj(t)=1/t. Composition (g∘h) is exact.
// Spheres by the recursion S_{n+1} = (S_n * gens) \ (S_n ∪ S_{n-1}) (gens symmetric).
use std::collections::HashSet;

#[derive(Clone, Debug, PartialEq, Eq)]
struct Aff {
    d: u8,        // 1 if antiholomorphic
    e: i8,        // +-1
    k: i32,
    p: Vec<(i32, i64)>, // sorted by exponent, nonzero coefficients
}

fn compose(g: &Aff, h: &Aff) -> Aff {
    // (g∘h)(z) = e_g t^{k_g} conj^{d_g}( e_h t^{k_h} conj^{d_h} z + P_h ) + P_g
    let kh = if g.d == 1 { -h.k } else { h.k };
    let mut terms: Vec<(i32, i64)> = g.p.clone();
    for &(ex, c) in &h.p {
        let ex2 = (if g.d == 1 { -ex } else { ex }) + g.k;
        terms.push((ex2, (g.e as i64) * c));
    }
    terms.sort();
    let mut p: Vec<(i32, i64)> = Vec::new();
    for (ex, c) in terms {
        if let Some(last) = p.last_mut() {
            if last.0 == ex { last.1 += c; continue; }
        }
        p.push((ex, c));
    }
    p.retain(|&(_, c)| c != 0);
    Aff { d: g.d ^ h.d, e: g.e * h.e, k: g.k + kh, p }
}

fn id() -> Aff { Aff { d: 0, e: 1, k: 0, p: vec![] } }

fn key(g: &Aff) -> Vec<u8> {
    let mut v = Vec::with_capacity(3 + 2 * g.p.len());
    assert!(g.k.abs() < 120);
    v.push(g.d); v.push(g.e as u8); v.push(g.k as i8 as u8);
    for &(ex, c) in &g.p {
        assert!(ex.abs() < 120 && c.abs() < 120, "overflow");
        v.push(ex as i8 as u8); v.push(c as i8 as u8);
    }
    v
}

fn unkey(v: &[u8]) -> Aff {
    let mut p = Vec::new();
    let mut i = 3;
    while i < v.len() { p.push((v[i] as i8 as i32, v[i + 1] as i8 as i64)); i += 2; }
    Aff { d: v[0], e: v[1] as i8, k: v[2] as i8 as i32, p }
}

// hull formula for s=+1, d=0 elements: x_j = sum_{i<=j} p_i  (P = sum x_j (t^j - t^{j+1}))
fn hull_len(g: &Aff) -> i64 {
    assert!(g.d == 0 && g.e == 1);
    // P(1)=0 check
    let s: i64 = g.p.iter().map(|&(_, c)| c).sum();
    assert_eq!(s, 0, "P(1) != 0");
    let k = g.k;
    let lo_p = g.p.first().map(|x| x.0).unwrap_or(0);
    let hi_p = g.p.last().map(|x| x.0).unwrap_or(0);
    let lo = lo_p.min(0).min(k) - 2;
    let hi = hi_p.max(0).max(k) + 2;
    let mut x = std::collections::BTreeMap::new();
    let mut acc = 0i64;
    let mut it = g.p.iter().peekable();
    for j in lo..=hi {
        while let Some(&&(ex, c)) = it.peek() { if ex == j { acc += c; it.next(); } else { break; } }
        x.insert(j, acc);
    }
    // travel edges: 0<=j<k or k<=j<0 ; parity check
    let travel = |j: i32| (0 <= j && j < k) || (k <= j && j < 0);
    for (&j, &xj) in &x {
        assert_eq!((xj.rem_euclid(2) == 1), travel(j), "parity j={} x={} k={}", j, xj, k);
    }
    // hull: smallest interval of edges containing travel edges, support, and touching vertex 0 (or empty)
    let mut a = i32::MAX; let mut b = i32::MIN; // edge range [a,b]
    for (&j, &xj) in &x { if xj != 0 || travel(j) { a = a.min(j); b = b.max(j); } }
    if a == i32::MAX { return 0; }
    // must have vertex 0 as an end or interior point: edges a..=b cover vertices a..=b+1
    if a > 0 { a = 0; }
    if b + 1 < 0 { b = -1; }
    let mut tot = 0;
    for j in a..=b { let xj = x[&j]; tot += if xj == 0 { 2 } else { xj.abs() }; }
    tot
}

fn series(num: &[i128], den: &[i128], n: usize) -> Vec<i128> {
    assert_eq!(den[0], 1);
    let mut out = vec![0i128; n + 1];
    for i in 0..=n {
        let mut v = if i < num.len() { num[i] } else { 0 };
        for j in 1..den.len().min(i + 1) { v -= den[j] * out[i - j]; }
        out[i] = v;
    }
    out
}
fn pmul(a: &[i128], b: &[i128]) -> Vec<i128> {
    let mut r = vec![0i128; a.len() + b.len() - 1];
    for (i, x) in a.iter().enumerate() { for (j, y) in b.iter().enumerate() { r[i + j] += x * y; } }
    r
}
fn ppow(a: &[i128], e: u32) -> Vec<i128> { let mut r = vec![1i128]; for _ in 0..e { r = pmul(&r, a); } r }

fn bfs(name: &str, gens: &[Aff], radius: usize, check_hull: Option<&Aff>) -> Vec<u64> {
    let gk: Vec<Vec<u8>> = gens.iter().map(key).collect();
    // symmetric check
    for g in gens {
        let ok = gens.iter().any(|h| compose(g, h) == id());
        assert!(ok, "{}: generating set not symmetric", name);
    }
    let _ = gk;
    let mut prev: HashSet<Vec<u8>> = HashSet::new();
    let mut cur: HashSet<Vec<u8>> = HashSet::new();
    cur.insert(key(&id()));
    let mut counts = vec![1u64];
    let mut hull_checked = 0u64;
    for n in 1..=radius {
        let mut next: HashSet<Vec<u8>> = HashSet::new();
        for kk in &cur {
            let g = unkey(kk);
            for s in gens {
                let h = compose(&g, s);
                let hk = key(&h);
                if !cur.contains(&hk) && !prev.contains(&hk) { next.insert(hk); }
            }
        }
        if let Some(nu) = check_hull {
            for kk in &next {
                let g = unkey(kk);
                if g.d == 0 && g.e == 1 {
                    assert_eq!(hull_len(&g), n as i64, "{}: hull formula fails at n={} g={:?}", name, n, g);
                } else if g.d == 0 && g.e == -1 {
                    let h = compose(&g, nu);
                    assert_eq!(hull_len(&h) + 1, n as i64, "{}: |h nu|=|h|+1 fails at n={} g={:?}", name, n, g);
                } else { panic!("unexpected element"); }
                hull_checked += 1;
            }
        }
        counts.push(next.len() as u64);
        eprintln!("{} n={} sphere={}", name, n, next.len());
        prev = std::mem::replace(&mut cur, next);
    }
    if check_hull.is_some() { eprintln!("{}: hull/length formula checked on {} elements", name, hull_checked); }
    counts
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let which = args.get(1).map(|s| s.as_str()).unwrap_or("all");
    let r: usize = args.get(2).map(|s| s.parse().unwrap()).unwrap_or(12);

    let r0 = Aff { d: 1, e: 1, k: 0, p: vec![] };          // z -> conj z
    let r1 = Aff { d: 1, e: -1, k: 0, p: vec![] };         // z -> -conj z
    let r2 = Aff { d: 1, e: 1, k: 1, p: vec![(0, 1), (1, -1)] }; // z -> t conj z + 1 - t
    for g in [&r0, &r1, &r2] { assert_eq!(compose(g, g), id()); }
    let a = compose(&r2, &r0);
    let ai = compose(&r0, &r2);
    let nu = compose(&r0, &r1);
    assert_eq!(nu, compose(&r1, &r0));
    let b = compose(&compose(&nu, &a), &nu);
    let bi = compose(&compose(&nu, &ai), &nu);
    assert_eq!(compose(&a, &ai), id()); assert_eq!(compose(&b, &bi), id());
    assert_eq!(a, Aff { d: 0, e: 1, k: 1, p: vec![(0, 1), (1, -1)] });     // tz+1-t
    assert_eq!(b, Aff { d: 0, e: 1, k: 1, p: vec![(0, -1), (1, 1)] });     // tz-(1-t)
    assert_eq!(b, compose(&compose(&compose(&r0, &r1), &r2), &r1));        // b = R0R1R2R1
    assert_eq!(compose(&compose(&r0, &a), &r0), ai);                       // R0 a R0 = a^-1
    assert_eq!(compose(&compose(&r0, &nu), &r0), nu);                      // R0 nu R0 = nu
    assert_eq!(compose(&compose(&r0, &b), &r0), bi);                       // R0 b R0 = b^-1
    eprintln!("generator identities OK");

    // closed forms
    let one_m_z2 = vec![1i128, 0, -1];
    let num_h = pmul(&ppow(&one_m_z2, 4), &[1, 2, -1]);
    let den = pmul(&ppow(&[1, 0, -4, 0, 1], 2), &[1, -2, -1]);
    let sig_h = series(&num_h, &den, 20);
    let sig_s1 = series(&pmul(&num_h, &[1, 1]), &den, 20);
    let sig_p2a = series(&pmul(&num_h, &[1, 3]), &den, 20);
    let sig_alt = series(&pmul(&num_h, &[1, 2, 1]), &den, 20);
    let u: Vec<i128> = vec![1, 3, 6, 12, 24, 48, 96, 185, 356, 673, 1268, 2361, 4392, 8091, 14892, 27213, 49698];
    let opu: Vec<i128> = (0..u.len()).map(|i| u[i] + if i > 0 { u[i - 1] } else { 0 }).collect();

    let report = |name: &str, got: &[u64], want: &[i128]| {
        let ok = got.iter().enumerate().all(|(i, &c)| i >= want.len() || c as i128 == want[i]);
        println!("{}: {:?}", name, got);
        println!("{} closed form: {:?}", name, &want[..got.len().min(want.len())]);
        println!("{} MATCH={}", name, ok);
    };

    if which == "all" || which == "H" {
        let c = bfs("H(S0)", &[a.clone(), ai.clone(), b.clone(), bi.clone()], r, Some(&nu));
        report("H(S0)", &c, &sig_h);
    }
    if which == "all" || which == "Gamma_Sprime" {
        let c = bfs("Gamma(S')", &[a.clone(), ai.clone(), b.clone(), bi.clone(), nu.clone()], r, Some(&nu));
        report("Gamma(S')", &c, &sig_s1);
    }
    if which == "all" || which == "Gamma_S" {
        let c = bfs("Gamma(S)", &[a.clone(), ai.clone(), nu.clone()], r, None);
        report("Gamma(S)", &c, &u);
    }
    if which == "all" || which == "G_SR0" {
        let c = bfs("G(a,nu,R0)", &[a.clone(), ai.clone(), nu.clone(), r0.clone()], r, None);
        report("G(a,nu,R0)", &c, &opu);
    }
    if which == "all" || which == "G_p2a" {
        let c = bfs("G(paper2a)", &[r0.clone(), r1.clone(), nu.clone(), a.clone(), ai.clone(), b.clone(), bi.clone()], r, None);
        report("G(paper2a)", &c, &sig_p2a);
    }
    if which == "all" || which == "G_alt" {
        let c = bfs("G(a,b,nu,R0)", &[a.clone(), ai.clone(), b.clone(), bi.clone(), nu.clone(), r0.clone()], r, None);
        report("G(a,b,nu,R0)", &c, &sig_alt);
    }
}
