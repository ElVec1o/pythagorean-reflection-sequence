// Numerics for the q-difference function E(z) = z^{1/2} h(z), h(z) = sum_n c_n z^n,
// c_n = (-(1-q))^n q^{n(n+1)/2} / ((q;q)_n (q^2;q)_n), q = x^2, evaluated on e_m = E(x^m), m >= -1,
// by backward recurrence  x e_{m-2} = (1+q-(1-q)x^m) e_m - x e_{m+2}  (minimal solution, stable).
// Pole conditions (derived in gamma.tex):
//   cone           e_{-1} = x e_1
//   travel, sym    e_{-1} = e_1
//   travel, anti   e_{-1} = -e_1
//   bulk, even     (1+q^2) e_0 = 2x e_2
// Junction pairing at a symmetric travel pole: P = sum_{phi>=1} x^{2phi-1} e_{2phi-1} (e_{2phi} + e_{2phi-2}).
fn hser(z: f64, q: f64) -> f64 {
    let mut s = 1.0; let mut t = 1.0; let mut qn = 1.0;
    for n in 1..200 { qn *= q; // q^n
        t *= -(1.0 - q) * qn * z / ((1.0 - qn) * (1.0 - qn * q));
        s += t; if t.abs() < 1e-30 * s.abs().max(1e-300) { break; } }
    s
}
fn evals(x: f64) -> (Vec<f64>, usize) {
    // returns e_m for m = -1..=M stored at index m+1
    let q = x * x;
    let mut mm = 40usize; while x.powi(mm as i32) > 1e-18 { mm += 2; } mm += 4;
    let mut e = vec![0.0f64; mm + 6];
    for m in [mm, mm + 1, mm + 2, mm + 3] { let z = x.powi(m as i32); e[m + 1] = z.sqrt() * hser(z, q); }
    let mut m = mm as i64 - 1;
    while m >= -1 { // compute e_m from e_{m+2}, e_{m+4}:  x e_m = (1+q-(1-q)x^{m+2}) e_{m+2} - x e_{m+4}
        let z = x.powi((m + 2) as i32);
        let v = ((1.0 + q - (1.0 - q) * z) * e[(m + 3) as usize] - x * e[(m + 5) as usize]) / x;
        e[(m + 1) as usize] = v; m -= 1; }
    (e, mm)
}
fn conds(x: f64) -> [f64; 4] {
    let (e, _) = evals(x); let q = x * x; let g = |m: i64| e[(m + 1) as usize];
    [g(-1) - x * g(1), g(-1) - g(1), g(-1) + g(1), (1.0 + q * q) * g(0) - 2.0 * x * g(2)]
}
fn pairing(x: f64) -> (f64, f64) {
    let (e, mm) = evals(x); let q = x * x; let g = |m: usize| e[m + 1];
    let mut p = 0.0; let mut phi = 1usize; while 2 * phi < mm { p += x.powi(2 * phi as i32 - 1) * g(2 * phi - 1) * (g(2 * phi) + g(2 * phi - 2)); phi += 1; }
    let den = (1.0 + q * q) * g(0) - 2.0 * x * g(2);
    let c = (1.0 - q) * (1.0 - q) / den;
    (p, c)
}
fn bisect<F: Fn(f64) -> f64>(f: F, mut a: f64, mut b: f64) -> f64 { let fa = f(a); for _ in 0..80 { let m = 0.5 * (a + b); if (f(m) > 0.0) == (fa > 0.0) { a = m } else { b = m } } 0.5 * (a + b) }
fn main() {
    let xmax: f64 = std::env::args().nth(1).map(|s| s.parse().unwrap()).unwrap_or(0.99);
    let names = ["cone", "travel-sym", "travel-anti", "bulk-even"];
    let mut zs: Vec<Vec<f64>> = vec![vec![]; 4];
    let h = 1e-5; let mut x = 0.05; let mut prev = conds(x);
    while x < xmax { let x2 = x + h; let c = conds(x2);
        for i in 0..4 { if (c[i] > 0.0) != (prev[i] > 0.0) { zs[i].push(bisect(|t| conds(t)[i], x, x2)); } }
        prev = c; x = x2; }
    for i in 0..4 { println!("{} zeros in (0.05,{}): {} : {:?}", names[i], xmax, zs[i].len(), &zs[i][..zs[i].len().min(12)]); }
    for &z in zs[1].iter() { diag(z); }
    for x in [0.3, 0.5, 0.6, 0.62] { gamma_check(x, 120); }
    for (nm, ep, lo, hi) in [("F_0 (cone)", 0.0, 0.6, 0.75), ("F_+ (travel sym)", 1.0, 0.5, 0.6), ("F_- (travel anti)", -1.0, 0.85, 0.9)] { println!("first zero of {} series: {:.12}", nm, bisect(|t| fser(t, ep), lo, hi)); }
    println!("pairing at symmetric travel poles: x, q, P, C, B0=C*P, sign");
    for &z in zs[1].iter() { let (p, c) = pairing(z); println!("  x={:.10} q={:.10} P={:+.6e} C={:+.6e} B0={:+.6e}", z, z * z, p, c, c * p); }
}
// diagnostics at given x: e_{-1..3}, P, N2 = sum_{m>=0} x^m e_m^2
pub fn diag(x: f64) {
    let (e, mm) = evals(x); let g = |m: i64| e[(m + 1) as usize];
    let mut p = 0.0; let mut n2 = 0.0; let mut s01 = 0.0;
    for m in 0..(mm as i64 - 2) { let w = x.powi((m + if m % 2 == 0 { 1 } else { 0 }) as i32); p += w * g(m) * g(m + 1); n2 += x.powi(m as i32) * g(m) * g(m); s01 += x.powi(m as i32) * g(m) * g(m + 1); }
    println!("x={:.10} e-1={:+.5e} e0={:+.5e} e1={:+.5e} e2={:+.5e} e3={:+.5e} P={:+.5e} N2={:+.5e} S01={:+.5e} P/(e1 e0)={:+.5e} P/N2={:+.5e} (e2-(1+2x)e0)/e0={:+.4e}",
        x, g(-1), g(0), g(1), g(2), g(3), p, n2, s01, p / (g(1) * g(0)), p / n2, (g(2) - (1.0 + 2.0 * x) * g(0)) / g(0));
}
// Fredholm-determinant series: F_eps(x) = sum_k (-(1-q))^k x^{k^2}/(q;q)_k^2 * [1 + eps x (1-q^k)/(1-q^{k+1})], eps in {0,+1,-1}
pub fn fser(x: f64, eps: f64) -> f64 { let q = x * x; let mut s = 0.0; let mut qq = 1.0; let mut qk = 1.0;
    for k in 0..400 { if k > 0 { qk *= q; qq *= 1.0 - qk; }
        let t = (-(1.0 - q)).powi(k) * x.powi((k * k) as i32) / (qq * qq) * (1.0 + eps * x * (1.0 - qk) / (1.0 - qk * q));
        s += t; if k > 5 && t.abs() < 1e-18 { break; } } s }
// dense check of gamma = K beta = C e_{2|phi|} at a given x (truncation |phi| <= mt)
pub fn gamma_check(x: f64, mt: i64) {
    let q = x * x; let n = (2 * mt + 1) as usize; let id = |p: i64| (p + mt) as usize;
    let dbv = |p: i64| -> f64 { if p == 0 { q } else { x.powi(2 * p.abs() as i32) } };
    let mut a = vec![vec![0.0f64; n + 1]; n];
    for i in -mt..=mt { for j in -mt..=mt { a[id(i)][id(j)] = (if i == j { 1.0 } else { 0.0 }) - dbv(i) * x.powi((i - j).abs() as i32); } a[id(i)][n] = if i == 0 { 1.0 - q } else { 0.0 }; }
    for c in 0..n { let mut piv = c; for r in c..n { if a[r][c].abs() > a[piv][c].abs() { piv = r; } } a.swap(c, piv);
        for r in 0..n { if r != c { let f = a[r][c] / a[c][c]; if f != 0.0 { for k in c..=n { a[r][k] -= f * a[c][k]; } } } } }
    let beta: Vec<f64> = (0..n).map(|i| a[i][n] / a[i][i]).collect();
    let gam: Vec<f64> = (-mt..=mt).map(|i| (-mt..=mt).map(|j| x.powi((i - j).abs() as i32) * beta[id(j)]).sum()).collect();
    let (e, _) = evals(x); let g = |m: i64| e[(m + 1) as usize];
    let c = (1.0 - q) * (1.0 - q) / ((1.0 + q * q) * g(0) - 2.0 * x * g(2));
    let mut md: f64 = 0.0; for p in -6..=6i64 { md = md.max((gam[id(p)] - c * g(2 * p.abs())).abs()); }
    println!("gamma check x={} : max |gamma_phi - C e_(2|phi|)| over |phi|<=6 = {:.3e} (gamma_0 = {:.6e})", x, md, gam[id(0)]);
}
