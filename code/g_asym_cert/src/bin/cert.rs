// Interval (ball-arithmetic) certificates for theorem.tex.
//  (C1) a bracket q_lo < q1 < q_hi: 1-Sigma_1(q_lo) > 0 > 1-Sigma_1(q_hi).
//  (C2) argument principle on |q| = RHO: winding(1-Sigma_1) = 1, winding(D_q) = 0
//       (and, for V, winding(D_1) = 0 on |q| = RHO_V).
//  (C3) on the whole bracket [q_lo,q_hi], x = sqrt(q):
//       D_q > 0, D_1 > 0, Pitilde_q(+x) > 0, Pitilde_q(-x) < 0, Pitilde_1(-x) > 0.
use g_asym_cert::ball::*;
use std::f64::consts::PI;

/// winding number of f along |q| = rho, certified. Returns (winding, arcs used).
fn winding(f: &dyn Fn(Ball) -> Ball, rho: f64, n0: usize) -> (i64, usize) {
    // arcs [t_k, t_{k+1}] of [0, 2pi]; ball centred at the arc midpoint, radius covering the arc
    let mut stack: Vec<(f64, f64)> = (0..n0)
        .rev()
        .map(|k| (2.0 * PI * k as f64 / n0 as f64, if k + 1 == n0 { 2.0 * PI } else { 2.0 * PI * (k + 1) as f64 / n0 as f64 }))
        .collect();
    let mut args: Vec<f64> = vec![];
    let mut used = 0usize;
    while let Some((a, b)) = stack.pop() {
        let m = 0.5 * (a + b);
        // |rho e^{it} - rho e^{im}| <= rho |t - m| <= rho (b-a)/2 ; slack for trig/rounding/2pi
        let rad = rho * (b - a) * 0.5 * (1.0 + 1e-9) + 1e-13;
        let q = Ball::with_rad(rho * m.cos(), rho * m.sin(), rad);
        let v = f(q);
        let ok = v.rad < 0.5 * v.cabs_lo() * (1.0 - 1e-9);
        if !ok {
            assert!(b - a > 1e-9, "subdivision failed near t={a}");
            stack.push((m, b));
            stack.push((a, m));
            continue;
        }
        used += 1;
        args.push(v.im.atan2(v.re));
    }
    // each ball excludes 0 with rad/|centre| < 1/2: consecutive centre arguments differ (as seen
    // from the shared endpoint value) by < 2 asin(1/2) = 60 deg, so the wrapped differences sum
    // exactly to 2 pi * winding.
    let mut tot = 0.0;
    for k in 0..args.len() {
        let d = args[(k + 1) % args.len()] - args[k];
        let w = (d + PI).rem_euclid(2.0 * PI) - PI;
        assert!(w.abs() < PI / 3.0 + 1e-6);
        tot += w;
    }
    let wn = tot / (2.0 * PI);
    let r = wn.round();
    assert!((wn - r).abs() < 1e-6);
    (r as i64, used)
}

fn sqrt_ball(q: Ball) -> Ball {
    // q real, q.re - q.rad > 0
    let lo = (q.re - q.rad) * (1.0 - 4.0 * U);
    assert!(lo > 0.0 && q.im == 0.0);
    let c = q.re.sqrt();
    let r = q.rad / (2.0 * lo.sqrt() * (1.0 - 4.0 * U)) + 4.0 * U * c;
    Ball::with_rad(c, 0.0, r * (1.0 + 1e-12))
}

fn main() {
    let rho: f64 = std::env::args().nth(1).map(|s| s.parse().unwrap()).unwrap_or(0.5405);
    let rho_v: f64 = std::env::args().nth(2).map(|s| s.parse().unwrap()).unwrap_or(0.52);
    // (C1)
    let (qlo, qhi) = (0.449453630558f64, 0.449453630560f64);
    let flo = cosz(Ball::real(qlo));
    let fhi = cosz(Ball::real(qhi));
    println!("(C1) 1-Sigma_1(q_lo={qlo}) in [{:.3e} +- {:.1e}], 1-Sigma_1(q_hi={qhi}) in [{:.3e} +- {:.1e}]", flo.re, flo.rad, fhi.re, fhi.rad);
    assert!(flo.pos() && fhi.negv());
    println!("     PASS: sign change, q1 in ({qlo}, {qhi})");
    // (C2)
    let (w1, n1) = winding(&cosz, rho, 2048);
    let (w2, n2) = winding(&dq, rho, 2048);
    println!("(C2) |q|={rho}: winding(1-Sigma_1) = {w1} ({n1} arcs), winding(D_q) = {w2} ({n2} arcs)");
    assert!(w1 == 1 && w2 == 0);
    let (w3, n3) = winding(&cosz, rho_v, 2048);
    let (w4, n4) = winding(&d1, rho_v, 2048);
    println!("     |q|={rho_v}: winding(1-Sigma_1) = {w3} ({n3} arcs), winding(D_1) = {w4} ({n4} arcs)");
    assert!(w3 == 1 && w4 == 0);
    println!("     PASS");
    // (C3) whole bracket
    let q = Ball::with_rad(0.5 * (qlo + qhi), 0.0, 0.5 * (qhi - qlo) * (1.0 + 1e-9) + 1e-16);
    let x = sqrt_ball(q);
    let a = se(q);
    let b = bb(q);
    let p = p12(q);
    let one = Ball::real(1.0);
    let check = p.add(a.add(b).scale(0.5)); // P12 + (A+B)/2 = 0 (Lemma P12sum), sanity
    println!("(C3) A = {:.15} +- {:.1e};  B = {:.15} +- {:.1e};  P12+(A+B)/2 = {:.1e} +- {:.1e}", a.re, a.rad, b.re, b.rad, check.re, check.rad);
    let dqv = dq(q);
    let d1v = d1(q);
    // Pitilde_q(x) = x(1+x)/((1-x)(1+q)) [ (1-x+2x^2-x^3) A - x(1-x+x^2) B ],  q = x^2
    let pit_q = |x: Ball| {
        let x2 = x.mul(x);
        let x3 = x2.mul(x);
        let pref = x.mul(one.add(x)).div(one.sub(x).mul(one.add(x2)));
        let p1 = one.sub(x).add(x2.scale(2.0)).sub(x3);
        let p2 = x.mul(one.sub(x).add(x2));
        pref.mul(p1.mul(a).sub(p2.mul(b)))
    };
    // Pitilde_1(x) = x(1+x)/(1-q) (A - x B)
    let pit_1 = |x: Ball| {
        let x2 = x.mul(x);
        x.mul(one.add(x)).div(one.sub(x2)).mul(a.sub(x.mul(b)))
    };
    let pp = pit_q(x);
    let pm = pit_q(x.neg());
    let vp = pit_1(x);
    let vm = pit_1(x.neg());
    println!("     D_q(q1) = {:.15} +- {:.1e}", dqv.re, dqv.rad);
    println!("     D_1(q1) = {:.15} +- {:.1e}", d1v.re, d1v.rad);
    println!("     Pitilde_q(+x1) = {:.15} +- {:.1e}", pp.re, pp.rad);
    println!("     Pitilde_q(-x1) = {:.15} +- {:.1e}", pm.re, pm.rad);
    println!("     Pitilde_1(+x1) = {:.15} +- {:.1e}", vp.re, vp.rad);
    println!("     Pitilde_1(-x1) = {:.15} +- {:.1e}", vm.re, vm.rad);
    assert!(dqv.pos() && d1v.pos() && pp.pos() && pm.negv() && vp.pos() && vm.pos());
    assert!(check.mig_lo() <= 0.0); // identity consistent
    println!("     PASS: D_q, D_1 > 0; Pitilde_q(+x1) > 0 > Pitilde_q(-x1); Pitilde_1(+-x1) > 0");
    // (C4) sharpness of the q-radius for the bulk factors: real sign changes just outside
    let s1 = dq(Ball::real(0.5409)); let s2 = dq(Ball::real(0.5411));
    let t1 = d1(Ball::real(0.5204)); let t2 = d1(Ball::real(0.5206));
    println!("(C4) D_q(0.5409) = {:.3e} +- {:.1e}, D_q(0.5411) = {:.3e} +- {:.1e}", s1.re, s1.rad, s2.re, s2.rad);
    println!("     D_1(0.5204) = {:.3e} +- {:.1e}, D_1(0.5206) = {:.3e} +- {:.1e}", t1.re, t1.rad, t2.re, t2.rad);
    assert!(s1.pos() && s2.negv() && t1.pos() && t2.negv());
    println!("     PASS: D_q has a zero in (0.5409,0.5411), D_1 one in (0.5204,0.5206)");
    println!("ALL CERTIFICATES PASS");
}
