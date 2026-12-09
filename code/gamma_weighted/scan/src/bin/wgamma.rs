// Weighted Gamma model: weights ca (letters a^{+-1}), cn (letter nu). rho = x^cn, t = x^ca, Q = t^2.
// Checks at zeros of the P-symmetric travel determinant: (1) T R = R, (2) gamma proportional to g,
// (3) <g,R> equals the closed form, (4) 0 < rho_B <= 1 and Pi != 0.
fn fser(z: f64, rho: f64, q: f64) -> f64 {
    let mut s = 1.0; let mut term = 1.0; let mut qn = 1.0;
    for n in 1..400 { qn *= q; term *= -(1.0 - rho * rho) * qn * z / ((1.0 - qn) * (1.0 - rho * rho * qn)); s += term;
        if term.abs() < 1e-18 * s.abs().max(1e-300) && n > 5 { break; } }
    s
}
fn big_e(z: f64, rho: f64, q: f64) -> f64 { z.powf(rho.ln() / q.ln()) * fser(z, rho, q) }
fn solve(mut a: Vec<Vec<f64>>, mut b: Vec<f64>) -> Vec<f64> {
    let n = b.len();
    for i in 0..n { let mut piv = i; for r in i + 1..n { if a[r][i].abs() > a[piv][i].abs() { piv = r; } }
        a.swap(i, piv); b.swap(i, piv);
        for r in i + 1..n { let f = a[r][i] / a[i][i]; if f != 0.0 { for c in i..n { a[r][c] -= f * a[i][c]; } b[r] -= f * b[i]; } } }
    let mut xv = vec![0.0; n];
    for i in (0..n).rev() { let mut s = b[i]; for c in i + 1..n { s -= a[i][c] * xv[c]; } xv[i] = s / a[i][i]; }
    xv
}
fn main() {
    for &(ca, cn) in &[(1.0, 1.0), (1.0, 2.0), (2.0, 1.0), (1.0, 3.0), (3.0, 1.0), (2.0, 3.0), (3.0, 2.0), (1.0, 5.0), (5.0, 1.0)] {
        let pole = |x: f64| { let rho = f64::powf(x, cn); let t = f64::powf(x, ca); let q = t * t; big_e(t / q, rho, q) - big_e(t, rho, q) };
        let n = 4000; let lo0 = 0.05; let hi0 = if ca.max(cn) > 2.5 { 0.985 } else { 0.96 };
        let mut prev = pole(lo0); let mut zeros = vec![];
        for i in 1..=n { let x = lo0 + (hi0 - lo0) * i as f64 / n as f64; let v = pole(x);
            if v * prev < 0.0 { let (mut lo, mut hi) = (x - (hi0 - lo0) / n as f64, x); let mut flo = prev;
                for _ in 0..80 { let m = 0.5 * (lo + hi); let fm = pole(m); if fm * flo <= 0.0 { hi = m; } else { lo = m; flo = fm; } }
                zeros.push(0.5 * (lo + hi)); }
            prev = v; }
        println!("ca={} cn={} order nu_E={:.3}: {} zeros in ({},{}) first {:?}", ca, cn, cn / ca, zeros.len(), lo0, hi0, &zeros[..zeros.len().min(3)]);
        for (i, &x) in zeros.iter().enumerate() {
            let rho = x.powf(cn); let t = x.powf(ca); let q = t * t;
            let e = |m: i32| big_e(t.powi(m), rho, q);
            let rho_b = (1.0 - t) / (1.0 + t - 2.0 * rho * t);
            let closed = -(rho * e(1) / ((1.0 - rho * rho) * (1.0 - t))) * ((1.0 - t) * e(2) - (1.0 + t - 2.0 * rho * t) * e(0));
            let rel = ((1.0 - t) * e(2) - (1.0 + t - 2.0 * rho * t) * e(0)) / ((1.0 - t) * e(2).abs() + (1.0 + t - 2.0 * rho * t) * e(0).abs());
            if i < 2 {
                let hh: i32 = 140; let nn = (2 * hh + 1) as usize; let idx = |p: i32| (p + hh) as usize;
                let w = |p: i32| if p >= 1 { e(2 * p - 1) } else { e(2 * (1 - p) - 1) };
                let dt = |p: i32| t.powi((2 * p - 1).abs());
                let db = |p: i32| if p == 0 { q } else { q.powi(p.abs()) };
                let k = |p: i32, p2: i32| rho.powi((p - p2).abs());
                let r: Vec<f64> = (-hh..=hh).map(|p| dt(p) * w(p)).collect();
                let mut res: f64 = 0.0;
                for p in -hh / 2..=hh / 2 { let mut s = 0.0; for p2 in -hh..=hh { s += k(p, p2) * r[idx(p2)]; } res = res.max((s - w(p)).abs()); }
                let mut a = vec![vec![0.0; nn]; nn]; let mut b = vec![0.0; nn];
                for p in -hh..=hh { for p2 in -hh..=hh { a[idx(p)][idx(p2)] = (if p == p2 { 1.0 } else { 0.0 }) - db(p) * k(p, p2); } }
                b[idx(0)] = 1.0 - q;
                let beta = solve(a, b);
                let gam = |p: i32| { let mut s = 0.0; for p2 in -hh..=hh { s += k(p, p2) * beta[idx(p2)]; } s };
                let g = |p: i32| e(2 * p.abs());
                let c0 = gam(0) / g(0); let c3 = gam(3) / g(3); let cm2 = gam(-2) / g(2);
                let mut pg = 0.0; for p in -hh..=hh { pg += g(p) * r[idx(p)]; }
                println!("   zero#{} x={:.10} resid={:.1e} gamma/g at 0,3,-2: {:.8} {:.8} {:.8}  <g,R>={:.10e} closed={:.10e}", i + 1, x, res / w(1).abs(), c0, c3, cm2, pg, closed);
            }
            println!("   zero#{} x={:.8} rho_B={:.5} (need 0<rho_B<=1) rel pairing={:.3e}", i + 1, x, rho_b, rel);
        }
    }
}
