// Independent checks for REVIEW_AB (sections A, B of T2 draft). Small memory; guard on sizes.
use std::env;

#[derive(Clone, Copy)]
struct Par { e: i64, p: i64, t: i64, kappa: i64 }

fn s2(m: i64, mp: i64, pr: &Par) -> i64 {
    assert!((m - mp).rem_euclid(2) == 0);
    let mut best = i64::MAX;
    let mut pp = m.rem_euclid(2);
    while pp <= m.min(mp) {
        let c = 2 * pr.p * pp + pr.t * (m + mp - 2 * pp);
        if c < best { best = c; }
        pp += 2;
    }
    best
}
fn mk2(ml: i64, mr: i64, pr: &Par) -> i64 {
    assert!((ml - mr).rem_euclid(2) == 1);
    let mut best = i64::MAX;
    if mr >= 1 { best = best.min(s2(ml, mr - 1, pr)); }
    if ml >= 1 { best = best.min(s2(ml - 1, mr, pr)); }
    best
}
fn site2(a: i64, b: i64, pr: &Par) -> i64 {
    if (a - b).rem_euclid(2) == 0 { s2(a, b, pr) } else { mk2(a, b, pr) }
}

// roles: 0 = bulk (even>=2), 1 = travel (odd>=1). outer[i] = outermost bulk edge flag
struct Enum<'a> {
    pr: &'a Par, roles: Vec<u8>, outer: Vec<bool>, ms: Vec<i64>, b2: i64,
    coef: Vec<i128>, mism: u64, odd: u64, configs: u64, shift: bool, weight_mult: i128,
}
impl<'a> Enum<'a> {
    fn dfs(&mut self, i: usize, partial: i64, mult: i128) {
        let pr = *self.pr;
        let n = self.roles.len();
        let prev = if i == 0 { 0 } else { self.ms[i - 1] };
        if i == n {
            let w2 = partial + site2(prev, 0, &pr);
            if w2 > self.b2 { return; }
            self.configs += 1;
            if w2 % 2 != 0 { self.odd += 1; return; }
            // factorised doubled exponent (only meaningful for t>=p)
            if pr.t >= pr.p {
                let nn = pr.e + pr.p; let d = pr.t - pr.p;
                let mut f2: i64 = if self.shift { -2 * pr.t } else { 0 };
                let mut last = 0i64;
                for &m in &self.ms { f2 += 2 * nn * m + d * (m - last).abs(); last = m; }
                f2 += d * last.abs();
                if f2 != w2 { self.mism += 1; }
            }
            self.coef[(w2 / 2) as usize] += mult * self.weight_mult;
            return;
        }
        let (start, step) = if self.roles[i] == 0 { (2, 2) } else { (1, 2) };
        let mut m = start;
        loop {
            let c = partial + 2 * pr.e * m + site2(prev, m, &pr);
            if c > self.b2 { break; }
            // lower bound for remaining edges: each remaining edge costs >= 2e*minm
            let mut rest = 0; for j in i + 1..n { rest += 2 * pr.e * if self.roles[j] == 0 { 2 } else { 1 }; }
            if c + rest > self.b2 { break; }
            self.ms[i] = m;
            let lab: i128 = if self.roles[i] == 0 && m == 2 && !self.outer[i] { (pr.kappa + 1) as i128 } else { pr.kappa as i128 };
            self.dfs(i + 1, c, mult * lab);
            m += step;
        }
    }
}

fn brute(pr: &Par, b: i64) -> (Vec<i128>, u64, u64, u64) {
    let mut coef = vec![0i128; (b + 1) as usize];
    let (mut mism, mut odd, mut cfg) = (0u64, 0u64, 0u64);
    let maxe = (b / (2 * pr.e)) as usize + 1;
    // sector 0
    for p in 0..=maxe { for q in 0..=maxe {
        if 2 * pr.e * 2 * ((p + q) as i64) > 2 * b { continue; }
        let mut roles = vec![]; let mut outer = vec![];
        for i in 0..p { roles.push(0u8); outer.push(i == 0); }
        for i in 0..q { roles.push(0u8); outer.push(i == q - 1); }
        let n = roles.len();
        let mut en = Enum { pr, roles, outer, ms: vec![0; n], b2: 2 * b, coef: vec![0; (b + 1) as usize], mism: 0, odd: 0, configs: 0, shift: false, weight_mult: 1 };
        en.dfs(0, 0, 1);
        for i in 0..coef.len() { coef[i] += en.coef[i]; }
        mism += en.mism; odd += en.odd; cfg += en.configs;
    }}
    // sectors +-k
    let maxk = (b / pr.e) as usize + pr.t as usize + 2;
    for k in 1..=maxk { for p in 0..=maxe { for q in 0..=maxe {
        let mut roles = vec![]; let mut outer = vec![];
        for i in 0..p { roles.push(0u8); outer.push(i == 0); }
        for _ in 0..k { roles.push(1u8); outer.push(false); }
        for i in 0..q { roles.push(0u8); outer.push(i == q - 1); }
        let n = roles.len();
        let mut en = Enum { pr, roles, outer, ms: vec![0; n], b2: 2 * b, coef: vec![0; (b + 1) as usize], mism: 0, odd: 0, configs: 0, shift: true, weight_mult: 2 };
        en.dfs(0, 0, 1);
        for i in 0..coef.len() { coef[i] += en.coef[i]; }
        mism += en.mism; odd += en.odd; cfg += en.configs;
    }}}
    (coef, mism, odd, cfg)
}

// power series helpers (i128, truncated at len)
fn mul(a: &[i128], b: &[i128]) -> Vec<i128> { let n = a.len(); let mut c = vec![0; n]; for i in 0..n { if a[i] == 0 { continue; } for j in 0..n - i { c[i + j] += a[i] * b[j]; } } c }
fn inv(a: &[i128]) -> Vec<i128> { assert!(a[0] == 1); let n = a.len(); let mut c = vec![0i128; n]; c[0] = 1; for i in 1..n { let mut s = 0; for j in 1..=i { s += a[j] * c[i - j]; } c[i] = -s; } c }
fn mono(n: usize, k: i64, c: i128) -> Vec<i128> { let mut v = vec![0; n]; if (k as usize) < n { v[k as usize] = c; } v }
fn add(a: &[i128], b: &[i128]) -> Vec<i128> { a.iter().zip(b).map(|(x, y)| x + y).collect() }

fn closed_rational(pr: &Par, b: i64) -> Vec<i128> {
    let n = (b + 1) as usize; let k = pr.kappa as i128;
    let y = pr.e + pr.t;
    let one = mono(n, 0, 1);
    let inv1my2 = inv(&add(&one, &mono(n, 2 * y, -1)));
    let w_out = mul(&mono(n, 2 * y, k), &inv1my2);
    let w_b = add(&w_out, &mono(n, 2 * y, 1));
    let lam = add(&one, &mul(&w_out, &inv(&add(&one, &w_b.iter().map(|v| -v).collect::<Vec<_>>()))));
    let xmt_wt = mul(&mono(n, pr.e, k), &inv1my2); // x^{-T} omega_T
    let z_wt = mul(&mono(n, pr.e + pr.p, k), &inv1my2); // z omega_T
    let trav = mul(&xmt_wt, &inv(&add(&one, &z_wt.iter().map(|v| -v).collect::<Vec<_>>())));
    let inner = add(&one, &trav.iter().map(|v| 2 * v).collect::<Vec<_>>());
    mul(&mul(&lam, &lam), &inner)
}

// ---------- analytic part ----------
fn fser(lam: f64, x: f64, pr: &Par) -> f64 {
    let nn = (pr.e + pr.p) as f64; let d = (pr.t - pr.p) as f64;
    let t = x.powf(nn); let q = t * t; let rho2 = x.powf(2.0 * d);
    let c = -lam * pr.kappa as f64 * t * (1.0 - rho2);
    let mut term: f64 = 1.0; let mut s: f64 = 1.0;
    for k in 1..20000 {
        let kf = k as f64;
        term *= c * q.powf(kf - 1.0) / ((1.0 - q.powf(kf)) * (1.0 - rho2 * q.powf(kf - 1.0)));
        s += term;
        if term.abs() < 1e-19 * s.abs().max(1.0) && k > 5 { break; }
    }
    s
}
fn dense_det(lam: f64, x: f64, pr: &Par, n: usize) -> f64 {
    assert!(n <= 600);
    let nn = (pr.e + pr.p) as f64; let d = (pr.t - pr.p) as f64;
    let t = x.powf(nn); let q = t * t; let rho = x.powf(d);
    let mut a = vec![0.0f64; n * n];
    for i in 0..n { for j in 0..n {
        let dk = pr.kappa as f64 * t * q.powi(i as i32) * rho.powi((i as i64 - j as i64).abs() as i32);
        a[i * n + j] = if i == j { 1.0 } else { 0.0 } - lam * dk;
    }}
    let mut det = 1.0;
    for c in 0..n {
        let mut piv = c; for r in c + 1..n { if a[r * n + c].abs() > a[piv * n + c].abs() { piv = r; } }
        if piv != c { for j in 0..n { a.swap(c * n + j, piv * n + j); } det = -det; }
        let pv = a[c * n + c]; det *= pv; if pv == 0.0 { return 0.0; }
        for r in c + 1..n { let f = a[r * n + c] / pv; if f != 0.0 { for j in c..n { a[r * n + j] -= f * a[c * n + j]; } } }
    }
    det
}
fn zeros(pr: &Par, xmax: f64, h: f64) -> Vec<f64> {
    let mut z = vec![]; let mut x0 = h; let mut f0 = fser(1.0, x0, pr);
    while x0 + h <= xmax {
        let x1 = x0 + h; let f1 = fser(1.0, x1, pr);
        if f0 == 0.0 || f0.signum() != f1.signum() {
            let (mut a, mut b, fa) = (x0, x1, f0);
            for _ in 0..200 { let m = 0.5 * (a + b); let fm = fser(1.0, m, pr); if fm.signum() == fa.signum() { a = m; } else { b = m; } }
            z.push(0.5 * (a + b));
        }
        x0 = x1; f0 = f1;
    }
    z
}
// number of eigenvalues of D K (truncated) greater than 1 = negative inertia of L - D (tridiagonal, Sturm)
fn count_mu_gt1(x: f64, pr: &Par, n: usize) -> usize {
    let nn = (pr.e + pr.p) as f64; let d = (pr.t - pr.p) as f64;
    let t = x.powf(nn); let q = t * t; let rho = x.powf(d); let r2 = rho * rho;
    let off = -rho / (1.0 - r2);
    let mut neg = 0; let mut prev = 0.0;
    for i in 0..n {
        let diag = if i == 0 { 1.0 / (1.0 - r2) } else { (1.0 + r2) / (1.0 - r2) } - pr.kappa as f64 * t * q.powi(i as i32);
        let di = if i == 0 { diag } else { diag - off * off / prev };
        if di < 0.0 { neg += 1; }
        prev = di;
    }
    neg
}
fn phi_lim(y: f64, a: f64) -> f64 { let mut term = 1.0; let mut s = 1.0; for k in 1..400 { let kf = k as f64; term *= -y / (kf * (a + kf - 1.0)); s += term; } s }

fn main() {
    let args: Vec<String> = env::args().collect();
    let b: i64 = if args.len() > 1 { args[1].parse().unwrap() } else { 24 };
    assert!(b <= 40, "guard: budget too large");
    println!("== Part 1: raw local-cost enumeration of Def. chain, budget x^{}", b);
    let sets = [
        Par{e:1,p:1,t:0,kappa:1}, Par{e:1,p:2,t:1,kappa:2}, Par{e:2,p:3,t:1,kappa:1}, Par{e:1,p:1,t:1,kappa:2},
        Par{e:1,p:0,t:0,kappa:2}, Par{e:1,p:3,t:2,kappa:3},
        Par{e:1,p:0,t:1,kappa:1}, Par{e:1,p:0,t:1,kappa:2}, Par{e:1,p:1,t:2,kappa:2}, Par{e:1,p:0,t:3,kappa:2},
        Par{e:2,p:1,t:6,kappa:1}, Par{e:1,p:2,t:7,kappa:2}, Par{e:2,p:0,t:1,kappa:2}, Par{e:1,p:0,t:2,kappa:3},
    ];
    for pr in sets.iter() {
        let (coef, mism, odd, cfg) = brute(pr, b);
        let mut line = format!("(E,P,T,k)=({},{},{},{}) configs={} odd_exp={} fact_mismatch={}", pr.e, pr.p, pr.t, pr.kappa, cfg, odd, mism);
        if pr.t <= pr.p {
            let cl = closed_rational(pr, b);
            let bad: Vec<usize> = (0..=b as usize).filter(|&i| cl[i] != coef[i]).collect();
            line += &format!(" rational_closed_form_mismatch_at={:?} coef[{}]={}", bad, b, coef[b as usize]);
        } else { line += &format!(" coef[{}]={}", b, coef[b as usize]); }
        println!("{}", line);
        if pr.t == 0 && pr.p == 0 { println!("   first coefs {:?}", &coef[..12]); }
    }
    // gamma sigma_H check vs (1,0,0,2): compute sigma_H series
    {
        let n = (b + 1) as usize; let one = mono(n, 0, 1);
        let mut num = one.clone(); let omz2 = add(&one, &mono(n, 2, -1));
        for _ in 0..4 { num = mul(&num, &omz2); }
        num = mul(&num, &add(&add(&one, &mono(n, 1, 2)), &mono(n, 2, -1)));
        let d1 = add(&add(&one, &mono(n, 2, -4)), &mono(n, 4, 1));
        let den = mul(&mul(&d1, &d1), &add(&add(&one, &mono(n, 1, -2)), &mono(n, 2, -1)));
        let sh = mul(&num, &inv(&den));
        let cf = closed_rational(&Par{e:1,p:0,t:0,kappa:2}, b);
        println!("sigma_H == closed form (1,0,0,2): {}", sh == cf);
    }

    println!("\n== Part 2: determinant series vs dense det(I - lam D K), n=400");
    let dsets = [Par{e:1,p:0,t:1,kappa:1}, Par{e:1,p:1,t:2,kappa:2}, Par{e:2,p:0,t:1,kappa:1}, Par{e:1,p:0,t:3,kappa:2}, Par{e:3,p:0,t:2,kappa:1}, Par{e:1,p:2,t:7,kappa:2}];
    for pr in dsets.iter() {
        let mut worst: f64 = 0.0;
        for &x in &[0.3, 0.6, 0.8, 0.88] { for &l in &[0.5, 1.0, 2.0] {
            let a = fser(l, x, pr); let bb = dense_det(l, x, pr, 400);
            let rel = (a - bb).abs() / a.abs().max(1e-300).max(bb.abs());
            worst = worst.max(rel);
        }}
        println!("({},{},{},{}) max rel diff = {:.2e}", pr.e, pr.p, pr.t, pr.kappa, worst);
    }
    // Hahn-Exton: wrong-order test: replace rho^2 by Q^{a'} for a' != a and compare
    println!("\n== Part 3: zeros of F(1,.) and Sturm counts");
    for pr in [Par{e:1,p:0,t:1,kappa:1}, Par{e:1,p:1,t:2,kappa:2}, Par{e:2,p:0,t:1,kappa:1}, Par{e:1,p:0,t:3,kappa:2}].iter() {
        let z = zeros(pr, 0.975, 2e-4);
        let show: Vec<String> = z.iter().take(6).map(|v| format!("{:.10}", v)).collect();
        println!("({},{},{},{}) zeros<0.975: {}  first: {:?}", pr.e, pr.p, pr.t, pr.kappa, z.len(), show);
        let mut agree = true; let mut report = vec![];
        for &x in &[0.5, 0.7, 0.8, 0.9, 0.95, 0.97] {
            let c = count_mu_gt1(x, pr, 20000);
            let nz = z.iter().filter(|&&v| v < x).count();
            if c != nz { agree = false; }
            report.push(format!("x={}:#mu>1={} #zeros<x={}", x, c, nz));
        }
        println!("   {} agree={}", report.join(" "), agree);
    }
    // paper2a q-cosine series vs F for (1,1,2,2)
    {
        let pr = Par{e:1,p:1,t:2,kappa:2}; let mut worst: f64 = 0.0;
        for &x in &[0.2f64, 0.5, 0.67, 0.8, 0.9] { for &l in &[0.5f64, 1.0, 3.0] {
            let q = x * x; let mut term: f64 = 1.0; let mut s: f64 = 1.0;
            for k in 1..5000 { let kf = k as f64; term *= -2.0 * l * (1.0 - q) * q.powf(2.0 * kf - 1.0) / ((1.0 - q.powf(2.0 * kf - 1.0)) * (1.0 - q.powf(2.0 * kf))); s += term; if term.abs() < 1e-20 { break; } }
            let a = fser(l, x, &pr); worst = worst.max((a - s).abs() / s.abs().max(a.abs()));
        }}
        println!("paper2a series sum(-2lam(1-q))^k q^(k^2)/(q;q)_2k vs F(1,1,2,2): max rel diff {:.2e}", worst);
    }

    println!("\n== Part 4: scaling limit and [s]_Q bounds");
    for pr in [Par{e:1,p:0,t:1,kappa:1}, Par{e:2,p:0,t:1,kappa:3}, Par{e:1,p:0,t:3,kappa:1}, Par{e:3,p:0,t:2,kappa:2}, Par{e:1,p:1,t:2,kappa:2}].iter() {
        let a = (pr.t - pr.p) as f64 / (pr.e + pr.p) as f64;
        let mut out = vec![];
        for &x in &[0.99f64, 0.999, 0.9999] {
            let nn = (pr.e + pr.p) as f64; let d = (pr.t - pr.p) as f64;
            let t = x.powf(nn); let q = t * t; let rho2 = x.powf(2.0 * d); let eps = 1.0 - q;
            let mut worst: f64 = 0.0;
            for &y in &[-3.0, 1.0, 4.0, 10.0, 25.0] {
                let lam = y * eps * eps / (pr.kappa as f64 * t * (1.0 - rho2));
                worst = worst.max((fser(lam, x, pr) - phi_lim(y, a)).abs());
            }
            out.push(format!("x={}: max|F-Phi|={:.2e}", x, worst));
        }
        println!("a={:.4} {}", a, out.join("  "));
    }
    {
        let (mut minv, mut minv2, mut viol_int_sharp) = (f64::MAX, f64::MAX, 0);
        let mut viol_frac_sharp = 0;
        for iq in 1..1000 { let q: f64 = iq as f64 / 1000.0;
            for is in 1..2000 { let s = is as f64 / 100.0;
                let br = (1.0 - q.powf(s)) / (1.0 - q);
                minv = minv.min(br - s * q.powf(s / 2.0));
                if s >= 1.0 { minv2 = minv2.min(br - s * q.powf((s - 1.0) / 2.0)); }
                if s < 1.0 && br < s * q.powf((s - 1.0) / 2.0) - 1e-12 { viol_frac_sharp += 1; }
            }
            for i in 1..60 { let s = i as f64; let br = (1.0 - q.powf(s)) / (1.0 - q); if br < s * q.powf((s - 1.0) / 2.0) - 1e-12 { viol_int_sharp += 1; } }
        }
        println!("min([s]_Q - s Q^(s/2)) over grid = {:.3e} (>=0 expected)", minv);
        println!("min([s]_Q - s Q^((s-1)/2)), s>=1 = {:.3e}; violations for integers = {}; violations of sharp form for s<1 = {} (expected >0)", minv2, viol_int_sharp, viol_frac_sharp);
    }
}
