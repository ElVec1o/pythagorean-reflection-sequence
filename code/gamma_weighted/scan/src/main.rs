// Free Green-chain family F(e, cp, ct, kappa): numeric check of the pairing formula and of the
// two-point Herglotz sign criterion 0 <= rho_B <= rho at the real travel zeros. f64 only, tiny.
fn fser(z: f64, rho: f64, q: f64) -> f64 {
    // f(z) = sum_n a_n z^n, a_n = (-(1-rho^2))^n Q^{n(n+1)/2} / ((Q;Q)_n (rho^2 Q;Q)_n)
    let mut s = 1.0; let mut term = 1.0; let mut qn = 1.0;
    for n in 1..400 {
        qn *= q;
        term *= -(1.0 - rho * rho) * qn * z / ((1.0 - qn) * (1.0 - rho * rho * qn));
        s += term;
        if term.abs() < 1e-18 * s.abs().max(1e-300) && n > 5 { break; }
    }
    s
}
struct P { e: f64, cp: f64, ct: f64, kappa: f64 }
fn consts(p: &P, x: f64) -> (f64, f64, f64) {
    let rho = x.powf(p.ct - p.cp); let t = x.powf(p.e + p.cp); (rho, t, t * t)
}
// e(eta) = E(kappa Q^eta), E(z) = z^alpha f(z), Q^alpha = rho
fn ee(p: &P, x: f64, eta: f64) -> f64 {
    let (rho, _t, q) = consts(p, x);
    let alpha = rho.ln() / q.ln();
    let z = p.kappa * q.powf(eta);
    z.powf(alpha) * fser(z, rho, q)
}
fn pole_fn(p: &P, x: f64) -> f64 { let (rho, _, _) = consts(p, x); ee(p, x, -0.5) - rho * ee(p, x, 0.5) }
fn a01(p: &P, x: f64) -> (f64, f64) {
    let (rho, t, _q) = consts(p, x);
    let theta = (1.0 - (1.0 - rho * rho) * p.kappa * t) / rho;
    let a0 = 1.0 + rho + rho * t - rho * theta * (1.0 + t + t * t);
    let pp = (1.0 + rho) - rho * t * t * (1.0 + theta);
    let a1 = -pp * (rho + (1.0 - rho * rho) * t * t / rho)
        + (1.0 - rho * rho) * (1.0 - t * t) * t * t * (1.0 + theta)
        + rho * (1.0 + t) * (1.0 - rho * t);
    (a0, a1)
}
fn solve(mut a: Vec<Vec<f64>>, mut b: Vec<f64>) -> Vec<f64> {
    let n = b.len();
    for i in 0..n {
        let mut piv = i; for r in i + 1..n { if a[r][i].abs() > a[piv][i].abs() { piv = r; } }
        a.swap(i, piv); b.swap(i, piv);
        for r in i + 1..n { let f = a[r][i] / a[i][i]; if f != 0.0 { for c in i..n { a[r][c] -= f * a[i][c]; } b[r] -= f * b[i]; } }
    }
    let mut xv = vec![0.0; n];
    for i in (0..n).rev() { let mut s = b[i]; for c in i + 1..n { s -= a[i][c] * xv[c]; } xv[i] = s / a[i][i]; }
    xv
}
fn direct(p: &P, x: f64, hh: usize) -> (f64, f64, f64) {
    // returns (Pi_direct / w_0, residual of TR=R, Delta_B-normalised formula value)
    let (rho, t, q) = consts(p, x);
    let w: Vec<f64> = (0..hh).map(|h| ee(p, x, h as f64 + 0.5)).collect();
    let r: Vec<f64> = (0..hh).map(|h| p.kappa * t * q.powi(h as i32) * w[h]).collect();
    let mut res: f64 = 0.0;
    for h in 0..hh { let mut s = 0.0; for h2 in 0..hh { s += rho.powi((h as i32 - h2 as i32).abs()) * r[h2]; }
        res = res.max((s - w[h]).abs()); }
    let db = |h: usize| if h == 0 { 0.0 } else { p.kappa * q.powi(h as i32) + if h == 1 { q } else { 0.0 } };
    let mut a = vec![vec![0.0; hh]; hh]; let mut b = vec![0.0; hh];
    for h in 0..hh { for h2 in 0..hh { a[h][h2] = (if h == h2 { 1.0 } else { 0.0 }) - db(h) * rho.powi((h as i32 - h2 as i32).abs()); }
        b[h] = if h == 0 { 0.0 } else { p.kappa * q.powi(h as i32) * rho.powi(h as i32) }; }
    let mut beta = solve(a, b); beta[0] += 1.0;
    let mut pi = 0.0;
    for hr in 0..hh { let mut l = 0.0; for hl in 0..hh { l += beta[hl] * rho.powf((hl as f64 - hr as f64 - 0.5).abs()); } pi += l * r[hr]; }
    let (a0, a1) = a01(p, x);
    let e0 = ee(p, x, 0.0); let e1 = ee(p, x, 1.0);
    let delta_b = e0 - (rho + (1.0 - rho * rho) * q / rho) * e1;
    let formula = rho.sqrt() / ((1.0 + rho) * delta_b) * (a0 * e0 + a1 * e1);
    (pi / w[0], res / w[0].abs(), formula)
}
fn main() {
    let mut worst_all = (0.0f64, String::new());
    let mut nviol = 0; let mut nzeros = 0;
    for &e in &[1.0, 2.0, 3.0] { for &cp in &[0.0, 1.0, 2.0, 3.0] { for &d in &[1.0, 2.0, 3.0, 4.0, 6.0] { for &kappa in &[1.0, 2.0, 3.0] {
        let p = P { e, cp, ct: cp + d, kappa };
        let n = 6000; let mut prev = pole_fn(&p, 0.02); let mut zeros = vec![];
        for i in 1..=n { let x = 0.02 + (0.955 - 0.02) * i as f64 / n as f64; let v = pole_fn(&p, x);
            if v * prev < 0.0 { let (mut lo, mut hi) = (x - (0.955 - 0.02) / n as f64, x); let mut flo = prev;
                for _ in 0..80 { let m = 0.5 * (lo + hi); let fm = pole_fn(&p, m); if fm * flo <= 0.0 { hi = m; } else { lo = m; flo = fm; } }
                zeros.push(0.5 * (lo + hi)); }
            prev = v; }
        for (i, &x) in zeros.iter().enumerate() {
            nzeros += 1;
            let (rho, _, _) = consts(&p, x);
            let (a0, a1) = a01(&p, x); let rb = -a1 / a0;
            let e0 = ee(&p, x, 0.0); let e1 = ee(&p, x, 1.0);
            let val = (a0 * e0 + a1 * e1) / (a0.abs() * e0.abs() + a1.abs() * e1.abs());
            let ok = rb >= 0.0 && rb <= rho;
            if !ok { nviol += 1; }
            if i < 2 && kappa == 2.0 && (e, cp, d) == (1.0, 1.0, 1.0) || (i < 2 && kappa == 1.0 && (e, cp, d) == (1.0, 0.0, 1.0)) {
                let (pd, res, f) = direct(&p, x, 260);
                println!("CHECK e={} cp={} ct={} k={} x={:.10} Pi_direct={:.10e} formula={:.10e} resid={:.1e}", e, cp, cp + d, kappa, x, pd, f, res);
            }
            if !ok || i == 0 { println!("e={} cp={} ct={} k={} zero#{} x={:.8} rho={:.5} rhoB={:.5} a0={:.4} relPi={:.3e} crit={}", e, cp, cp + d, kappa, i + 1, x, rho, rb, a0, val, ok); }
            if val.abs() < worst_all.0 || worst_all.1.is_empty() { worst_all = (val.abs(), format!("e={} cp={} ct={} k={} x={}", e, cp, cp + d, kappa, x)); }
        }
    }}}}
    println!("zeros examined {} ; criterion violations {} ; smallest |relPi| {:.3e} at {}", nzeros, nviol, worst_all.0, worst_all.1);
}
