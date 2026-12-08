// NON-rigorous (f64) values of C_+, C_- and comparison with the exact sphere sizes u_n.
// Residue formula (theorem.tex):  a_{+-} = +- Pi_{+-}^2 / (4 q1 D^2 N mu'),  C_{+-} = a_{+-}/x1,
// Pi_{+-} = reduced junction pairing at x = +-x1 (closed form, Prop. Pitilde), N = sum R_s^2/e_s,
// mu' = d/dq of the travel eigenvalue branch at q1 (Hellmann-Feynman on S = D_e^{1/2} K D_e^{1/2}).
use g_asym_cert::fl::*;
use std::io::BufRead;

fn pitilde_q(x: f64, a: f64, b: f64) -> f64 {
    let q = x * x;
    x * (1.0 + x) / ((1.0 - x) * (1.0 + q)) * ((1.0 - x + 2.0 * x * x - x * x * x) * a - x * (1.0 - x + x * x) * b)
}
fn pitilde_1(x: f64, a: f64, b: f64) -> f64 {
    let q = x * x;
    x * (1.0 + x) / (1.0 - q) * (a - x * b)
}

fn main() {
    // q1 by bisection on 1-Sigma_1
    let f = |q: f64| cosz(C::r(q)).re;
    let (mut lo, mut hi) = (0.44, 0.46);
    for _ in 0..200 {
        let m = 0.5 * (lo + hi);
        if f(lo) * f(m) <= 0.0 { hi = m } else { lo = m }
    }
    let q1 = 0.5 * (lo + hi);
    let x1 = q1.sqrt();
    println!("q1 = {q1:.15}  x1 = {x1:.15}  beta2 = {:.13}", 1.0 / x1);
    let a = se(C::r(q1)).re;
    let b = bb(C::r(q1)).re;
    let p = p12(C::r(q1)).re;
    println!("A=S_e(q1)={a:.15}  B={b:.15}  P12={p:.15}  -(A+B)/2={:.15}", -(a + b) / 2.0);
    let dqv = dq(C::r(q1)).re;
    let d1v = d1(C::r(q1)).re;
    println!("D_q(q1)={dqv:.15}  D_1(q1)={d1v:.15}");
    // power iteration on S at q1
    let n = 120;
    let s = |q: f64, i: usize, j: usize| 2.0 * q.powf(1.0 + (i + j) as f64 / 2.0 + i.max(j) as f64);
    let mut phi = vec![1.0f64; n];
    let mut nu = 0.0;
    for _ in 0..2000 {
        let mut w = vec![0.0; n];
        for i in 0..n { for j in 0..n { w[i] += s(q1, i, j) * phi[j]; } }
        let nrm = w.iter().map(|v| v * v).sum::<f64>().sqrt();
        nu = nrm / phi.iter().map(|v| v * v).sum::<f64>().sqrt();
        phi = w.iter().map(|v| v / nrm).collect();
    }
    println!("top eigenvalue of S(q1) = {nu:.15} (should be 1)");
    // mu' by Hellmann-Feynman: <phi, S' phi>, S'_{ij} = (1+(i+j)/2+max)/q * S_ij
    let mut mup = 0.0;
    for i in 0..n { for j in 0..n {
        let e = 1.0 + (i + j) as f64 / 2.0 + i.max(j) as f64;
        mup += phi[i] * phi[j] * e / q1 * s(q1, i, j);
    } }
    // R = D_e^{1/2} phi, normalised sum q^s R_s = 1
    let e: Vec<f64> = (0..n).map(|k| 2.0 * q1.powi(1 + k as i32)).collect();
    let mut r: Vec<f64> = (0..n).map(|k| e[k].sqrt() * phi[k]).collect();
    let norm: f64 = (0..n).map(|k| q1.powi(k as i32) * r[k]).sum();
    for v in r.iter_mut() { *v /= norm; }
    println!("R_0 = {:.15} (should be 2 q1 = {:.15})", r[0], 2.0 * q1);
    let nn: f64 = (0..n).map(|k| r[k] * r[k] / e[k]).sum();
    println!("N = <L,R> = {nn:.15}   mu'(q1) = {mup:.15}");
    let pp = pitilde_q(x1, a, b);
    let pm = pitilde_q(-x1, a, b);
    println!("Pitilde_q(+x1) = {pp:.15}   Pitilde_q(-x1) = {pm:.15}");
    let k = 1.0 / (4.0 * q1 * dqv * dqv * nn * mup);
    let (ap, am) = (k * pp * pp, -k * pm * pm);
    let (cp, cm) = (ap / x1, am / x1);
    println!("U: a+ = {ap:.12}  a- = {am:.12}  C+ = {cp:.12}  C- = {cm:.12}  C-/C+ = {:.12}", cm / cp);
    // V analogue (y=1)
    let vp = pitilde_1(x1, a, b);
    let vm = pitilde_1(-x1, a, b);
    let kv = 1.0 / (4.0 * q1 * d1v * d1v * nn * mup);
    println!("V: Pitilde_1(+-x1) = {vp:.15}, {vm:.15};  C+ = {:.12}  C- = {:.12}", kv * vp * vp / x1, -kv * vm * vm / x1);

    // compare with b-file
    let path = std::env::args().nth(1).expect("b-file path");
    let fh = std::fs::File::open(path).unwrap();
    println!("\n n        u_n    u_n x1^n   C+ + (-1)^n C-   rel.err    err/(x1/0.73551)^n");
    for line in std::io::BufReader::new(fh).lines() {
        let line = line.unwrap();
        if line.starts_with('#') || line.trim().is_empty() { continue; }
        let mut it = line.split_whitespace();
        let nidx: i32 = it.next().unwrap().parse().unwrap();
        let un: f64 = it.next().unwrap().parse().unwrap();
        let pred = cp + if nidx % 2 == 0 { cm } else { -cm };
        let obs = un * x1.powi(nidx);
        let err = obs / pred - 1.0;
        println!("{nidx:3} {un:12} {obs:12.8} {pred:12.8} {err:+.3e} {:+.4e}", err / (x1 / 0.7355058834f64).powi(nidx));
    }
}
