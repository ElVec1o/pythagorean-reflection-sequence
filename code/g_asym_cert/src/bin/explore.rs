// NON-rigorous exploration: zeros of 1-Sigma_1, D_q, D_1 in |q|<0.9 (floating point).
use g_asym_cert::fl::*;

fn zeros(name: &str, f: &dyn Fn(C) -> C) {
    let mut found: Vec<C> = vec![];
    let n = 60;
    for a in 0..n {
        for b in 0..n {
            let z = C::new(-0.92 + 1.84 * (a as f64) / (n as f64), -0.92 + 1.84 * (b as f64) / (n as f64));
            if z.abs() > 0.92 { continue; }
            if let Some(r) = newton(f, z) {
                if r.abs() < 0.9 && !found.iter().any(|w| w.sub(r).abs() < 1e-8) { found.push(r); }
            }
        }
    }
    found.sort_by(|u, v| u.abs().partial_cmp(&v.abs()).unwrap());
    println!("zeros of {name} in |q|<0.9:");
    for r in &found {
        println!("   q = {:+.10} {:+.10}i   |q| = {:.10}   |x| = sqrt|q| = {:.10}", r.re, r.im, r.abs(), r.abs().sqrt());
    }
}

fn main() {
    for rho in [0.45, 0.5, 0.55, 0.6, 0.65, 0.7, 0.75, 0.8, 0.85] {
        println!(
            "rho_q={rho}: wind(1-Sigma1)={:.4} wind(D_q)={:.4} wind(D_1)={:.4} wind(S_e)={:.4}",
            winding(&cosz, rho, 20000), winding(&dq, rho, 20000), winding(&d1, rho, 20000), winding(&se, rho, 20000)
        );
    }
    zeros("1-Sigma_1", &cosz);
    zeros("D_q", &dq);
    zeros("D_1", &d1);
}
