// Grid test of the algebraic junction inequalities for the free family, (rho,t) in (0,1)^2 independent.
// (J1) a0 > 0 ; (J2) -a1 >= 0 ; (J3) -a1 < a0*(rho + (1-rho^2)*kappa*t*(1-t)/rho)
fn a01(rho: f64, t: f64, kappa: f64) -> (f64, f64) {
    let theta = (1.0 - (1.0 - rho * rho) * kappa * t) / rho;
    let a0 = 1.0 + rho + rho * t - rho * theta * (1.0 + t + t * t);
    let pp = (1.0 + rho) - rho * t * t * (1.0 + theta);
    let a1 = -pp * (rho + (1.0 - rho * rho) * t * t / rho)
        + (1.0 - rho * rho) * (1.0 - t * t) * t * t * (1.0 + theta)
        + rho * (1.0 + t) * (1.0 - rho * t);
    (a0, a1)
}
fn main() {
    for &kappa in &[0.25, 0.5, 1.0, 2.0, 3.0, 5.0, 10.0, 100.0] {
        let n = 2000; let (mut v1, mut v2, mut v3, mut v0) = (0u64, 0u64, 0u64, 0u64);
        let mut ex = String::new(); let mut minmargin = f64::INFINITY; let mut mm = (0.0, 0.0);
        for i in 1..n { for j in 1..n {
            let rho = i as f64 / n as f64; let t = j as f64 / n as f64;
            let (a0, a1) = a01(rho, t, kappa);
            if !(a0 > 0.0) { v1 += 1; }
            if !(-a1 >= 0.0) { v2 += 1; if ex.is_empty() { ex = format!("J2 fails rho={} t={} a0={} a1={}", rho, t, a0, a1); } }
            let rhs = a0 * (rho + (1.0 - rho * rho) * kappa * t * (1.0 - t) / rho);
            if !(-a1 < rhs) { v3 += 1; }
            // simple criterion -a1 <= rho*a0
            if !(-a1 <= rho * a0) { v0 += 1; }
            let m = (rhs + a1) / (rhs.abs() + a1.abs()); if a0 > 0.0 && m < minmargin { minmargin = m; mm = (rho, t); }
        }}
        println!("kappa={} J1viol={} J2viol={} J3viol={} simpleviol={} min rel margin J3={:.4e} at {:?} {}", kappa, v1, v2, v3, v0, minmargin, mm, ex);
    }
}
