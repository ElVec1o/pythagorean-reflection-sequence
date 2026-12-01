//! beta2_gate: non-vanishing certificate for the bulk factor S_e and the gate factor
//! 1 - g_V t_1 (g_V = q/(1-q), t_1 = P_12/S_e) on the real segment 0 <= q <= 9/20,
//! plus a bracket of the least zero q* of the travel denominator 1 - Sigma_1.
//!
//! Arithmetic: exact rationals (num-rational BigRational) throughout the certificate.
//! Every series is truncated after J terms and the tail is bounded explicitly.
//! Interval extension over a box [a,b] (0 <= a <= b <= 1/2) uses monotonicity of
//! each positive factor: q^n, (1-q)^m, prod (1-q^i).  No floating point enters a decision;
//! f64 is used only to print.
//!
//! Formulas (paper2.tex):
//!   1 - Sigma_1 = sum_j (-1)^j q^{j^2} [2(1-q)]^j / (q;q)_{2j}        (proof of thm:blocks, prop:qtrig)
//!   S_e         = sum_j (-1)^j q^{j^2+j} [2(1-q)]^j / (q;q)_{2j}      (eq:blocks)
//!   P_12        = sum_{k>=1} (-1)^{k-1} [2(1-q)]^k q^{k^2+k+1} (1-q^{2k}) / (q;q)_{2k+1}  (eq:p12banked)
//!   t_1 = P_12 / S_e (cor:dict),  s = q/(1-q) * t_1 = g_V t_1.
//!
//! Part A cross-checks these closed forms, as exact integer power series, against the
//! independent definitions (k-recursion eq:krec / eq:Tladder, and the Neumann series of the
//! section identity def:model) -- this is a check of the implementation, not a proof.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};

type Q = BigRational;

fn rq(n: i64, d: i64) -> Q {
    Q::new(BigInt::from(n), BigInt::from(d))
}
fn pw(x: &Q, n: u32) -> Q {
    let mut r = Q::one();
    for _ in 0..n {
        r = &r * x;
    }
    r
}
fn f(x: &Q) -> f64 {
    x.to_f64().unwrap_or(f64::NAN)
}

// ---------------------------------------------------------------- intervals
#[derive(Clone, Debug)]
struct Iv {
    lo: Q,
    hi: Q,
}
impl Iv {
    fn pt(x: Q) -> Iv {
        Iv { lo: x.clone(), hi: x }
    }
    fn add(&self, o: &Iv) -> Iv {
        Iv { lo: &self.lo + &o.lo, hi: &self.hi + &o.hi }
    }
    fn sub(&self, o: &Iv) -> Iv {
        Iv { lo: &self.lo - &o.hi, hi: &self.hi - &o.lo }
    }
    fn mul(&self, o: &Iv) -> Iv {
        let c = [&self.lo * &o.lo, &self.lo * &o.hi, &self.hi * &o.lo, &self.hi * &o.hi];
        let mut lo = c[0].clone();
        let mut hi = c[0].clone();
        for v in &c[1..] {
            if *v < lo {
                lo = v.clone();
            }
            if *v > hi {
                hi = v.clone();
            }
        }
        Iv { lo, hi }
    }
    fn div_pos(&self, o: &Iv) -> Iv {
        assert!(o.lo > Q::zero(), "division by interval not bounded away from 0");
        let inv = Iv { lo: Q::one() / &o.hi, hi: Q::one() / &o.lo };
        self.mul(&inv)
    }
    fn widen(&self, t: &Q) -> Iv {
        Iv { lo: &self.lo - t, hi: &self.hi + t }
    }
    fn scale(&self, c: &Q) -> Iv {
        // c >= 0
        Iv { lo: &self.lo * c, hi: &self.hi * c }
    }
}

/// Enclosure over q in [a,b] of the positive term
///   2^m q^e (1-q)^p / prod_{i in den} (1-q^i)
fn term(a: &Q, b: &Q, m: u32, e: u32, p: u32, den: &[u32]) -> Iv {
    let two_m = pw(&rq(2, 1), m);
    let one = Q::one();
    let mut dlo = one.clone(); // denominator at q=b (smallest)
    let mut dhi = one.clone(); // denominator at q=a (largest)
    for &i in den {
        dlo = &dlo * (&one - pw(b, i));
        dhi = &dhi * (&one - pw(a, i));
    }
    let lo = &two_m * pw(a, e) * pw(&(&one - b), p) / &dhi;
    let hi = &two_m * pw(b, e) * pw(&(&one - a), p) / &dlo;
    Iv { lo, hi }
}

/// lower bound for prod_{i>=2}(1-b^i), valid for 0<=b<=1/2
fn euler_lower(b: &Q) -> Q {
    let one = Q::one();
    let mm = 30u32;
    let mut d = one.clone();
    for i in 2..=mm {
        d = &d * (&one - pw(b, i));
    }
    // prod_{i>mm}(1-b^i) >= 1 - sum_{i>mm} b^i = 1 - b^{mm+1}/(1-b)
    &d * (&one - pw(b, mm + 1) / (&one - b))
}

const J: u32 = 6;

/// tail bound: sum_{j>J} 2^j b^{j^2} / D, all three series' terms are dominated by this
fn tail(b: &Q) -> Q {
    let one = Q::one();
    let d = euler_lower(b);
    let first = pw(&rq(2, 1), J + 1) * pw(b, (J + 1) * (J + 1)) / &d;
    let ratio = rq(2, 1) * pw(b, 2 * J + 3);
    assert!(ratio < one);
    first / (&one - ratio)
}

fn den_range(lo: u32, hi: u32, skip: Option<u32>) -> Vec<u32> {
    (lo..=hi).filter(|i| Some(*i) != skip).collect()
}

/// 1 - Sigma_1 = 1 + sum_{j>=1} (-1)^j 2^j q^{j^2} (1-q)^{j-1} / prod_{i=2}^{2j}(1-q^i)
fn travel(a: &Q, b: &Q) -> Iv {
    let mut s = Iv::pt(Q::one());
    for j in 1..=J {
        let t = term(a, b, j, j * j, j - 1, &den_range(2, 2 * j, None));
        s = if j % 2 == 1 { s.sub(&t) } else { s.add(&t) };
    }
    s.widen(&tail(b))
}
/// S_e = 1 + sum_{j>=1} (-1)^j 2^j q^{j^2+j} (1-q)^{j-1} / prod_{i=2}^{2j}(1-q^i)
fn se(a: &Q, b: &Q) -> Iv {
    let mut s = Iv::pt(Q::one());
    for j in 1..=J {
        let t = term(a, b, j, j * j + j, j - 1, &den_range(2, 2 * j, None));
        s = if j % 2 == 1 { s.sub(&t) } else { s.add(&t) };
    }
    s.widen(&tail(b))
}
/// P_12 = sum_{k>=1} (-1)^{k-1} 2^k q^{k^2+k+1} (1-q)^{k-1} / prod_{i=2..2k+1, i!=2k}(1-q^i)
fn p12(a: &Q, b: &Q) -> Iv {
    let mut s = Iv::pt(Q::zero());
    for k in 1..=J {
        let t = term(a, b, k, k * k + k + 1, k - 1, &den_range(2, 2 * k + 1, Some(2 * k)));
        s = if k % 2 == 1 { s.add(&t) } else { s.sub(&t) };
    }
    s.widen(&tail(b))
}
/// g_V = q/(1-q), increasing
fn gv(a: &Q, b: &Q) -> Iv {
    let one = Q::one();
    Iv { lo: a / (&one - a), hi: b / (&one - b) }
}
/// s = g_V * P_12 / S_e  (requires S_e > 0 on the box)
fn sgate(a: &Q, b: &Q) -> Option<Iv> {
    let e = se(a, b);
    if e.lo <= Q::zero() {
        return None;
    }
    Some(gv(a, b).mul(&p12(a, b)).div_pos(&e))
}

// ---------------------------------------------------------------- bisection certifier
enum St {
    Pass(Q), // margin (lower bound of the quantity that must be > 0)
    Fail,    // quantity certified <= 0 on the whole box
    Unknown,
}

struct Report {
    ok: bool,
    boxes: usize,
    min_margin: Option<Q>,
    fail_box: Option<(Q, Q)>,
}

fn certify<F: Fn(&Q, &Q) -> St>(a: Q, b: Q, maxdepth: u32, pred: F) -> Report {
    let mut stack = vec![(a, b, 0u32)];
    let mut boxes = 0usize;
    let mut minm: Option<Q> = None;
    while let Some((lo, hi, d)) = stack.pop() {
        boxes += 1;
        match pred(&lo, &hi) {
            St::Pass(m) => {
                if minm.as_ref().map_or(true, |x| m < *x) {
                    minm = Some(m);
                }
            }
            St::Fail => {
                return Report { ok: false, boxes, min_margin: minm, fail_box: Some((lo, hi)) };
            }
            St::Unknown => {
                if d >= maxdepth {
                    return Report { ok: false, boxes, min_margin: minm, fail_box: Some((lo, hi)) };
                }
                let mid = (&lo + &hi) / rq(2, 1);
                stack.push((mid.clone(), hi, d + 1));
                stack.push((lo, mid, d + 1));
            }
        }
    }
    Report { ok: true, boxes, min_margin: minm, fail_box: None }
}

fn pos_pred(v: Iv) -> St {
    if v.lo > Q::zero() {
        St::Pass(v.lo)
    } else if v.hi <= Q::zero() {
        St::Fail
    } else {
        St::Unknown
    }
}

fn show(name: &str, r: &Report) {
    match (&r.ok, &r.fail_box) {
        (true, _) => println!(
            "  {:<46} CERTIFIED   boxes={:<7} min lower bound = {:.6e}",
            name,
            r.boxes,
            f(r.min_margin.as_ref().unwrap())
        ),
        (false, Some((a, b))) => println!(
            "  {:<46} NOT CERTIFIED boxes={:<7} stuck/failed on [{:.12}, {:.12}]",
            name,
            r.boxes,
            f(a),
            f(b)
        ),
        _ => unreachable!(),
    }
}

// ---------------------------------------------------------------- Part A: power series (i128)
const N: usize = 36;
type Ps = Vec<i128>;

fn ps0() -> Ps {
    vec![0; N + 1]
}
fn ps1() -> Ps {
    let mut p = ps0();
    p[0] = 1;
    p
}
fn mono(c: i128, e: usize) -> Ps {
    let mut p = ps0();
    if e <= N {
        p[e] = c;
    }
    p
}
fn padd(x: &Ps, y: &Ps) -> Ps {
    x.iter().zip(y).map(|(a, b)| a + b).collect()
}
fn psub(x: &Ps, y: &Ps) -> Ps {
    x.iter().zip(y).map(|(a, b)| a - b).collect()
}
fn pmul(x: &Ps, y: &Ps) -> Ps {
    let mut r = ps0();
    for i in 0..=N {
        if x[i] == 0 {
            continue;
        }
        for j in 0..=N - i {
            r[i + j] += x[i] * y[j];
        }
    }
    r
}
fn pinv(x: &Ps) -> Ps {
    assert!(x[0] == 1 || x[0] == -1);
    let c = x[0];
    let mut r = ps0();
    r[0] = c;
    for n in 1..=N {
        let mut s = 0i128;
        for k in 1..=n {
            s += x[k] * r[n - k];
        }
        r[n] = -s * c;
    }
    r
}
fn pdiv(x: &Ps, y: &Ps) -> Ps {
    pmul(x, &pinv(y))
}
fn ord(x: &Ps) -> usize {
    x.iter().position(|c| *c != 0).unwrap_or(N + 1)
}
/// 1/(1-q^n)
fn geo(n: usize) -> Ps {
    let mut p = ps0();
    let mut e = 0;
    while e <= N {
        p[e] = 1;
        e += n;
    }
    p
}
fn poch(n: usize) -> Ps {
    // (q;q)_n
    let mut r = ps1();
    for i in 1..=n {
        r = pmul(&r, &psub(&ps1(), &mono(1, i)));
    }
    r
}
fn omq() -> Ps {
    psub(&ps1(), &mono(1, 1))
}

fn travel_closed() -> Ps {
    let mut s = ps0();
    let mut j = 0usize;
    while j * j <= N {
        let mut t = mono(if j % 2 == 0 { 1 } else { -1 }, j * j);
        for _ in 0..j {
            t = pmul(&t, &pmul(&mono(2, 0), &omq()));
        }
        t = pdiv(&t, &poch(2 * j));
        s = padd(&s, &t);
        j += 1;
    }
    s
}
fn se_closed() -> Ps {
    let mut s = ps0();
    let mut j = 0usize;
    while j * j + j <= N {
        let mut t = mono(if j % 2 == 0 { 1 } else { -1 }, j * j + j);
        for _ in 0..j {
            t = pmul(&t, &pmul(&mono(2, 0), &omq()));
        }
        t = pdiv(&t, &poch(2 * j));
        s = padd(&s, &t);
        j += 1;
    }
    s
}
fn p12_banked() -> Ps {
    let mut s = ps0();
    let mut k = 1usize;
    while k * k + k + 1 <= N {
        let mut t = mono(if k % 2 == 1 { 1 } else { -1 }, k * k + k + 1);
        for _ in 0..k {
            t = pmul(&t, &pmul(&mono(2, 0), &omq()));
        }
        t = pmul(&t, &psub(&ps1(), &mono(1, 2 * k)));
        t = pdiv(&t, &poch(2 * k + 1));
        s = padd(&s, &t);
        k += 1;
    }
    s
}
/// eq:p12closed: P12 = 2q^3/(1-q^3) * sum_k d_k,
/// d_k = (-2)^k (1-q)^k q^{k^2+3k} / ((q^2;q^2)_k (q^5;q^2)_k)
fn p12_bessel() -> Ps {
    let mut y = ps0();
    let mut k = 0usize;
    while k * k + 3 * k <= N {
        let mut t = mono(if k % 2 == 0 { 1 } else { -1 }, k * k + 3 * k);
        for _ in 0..k {
            t = pmul(&t, &pmul(&mono(2, 0), &omq()));
        }
        for i in 0..k {
            t = pdiv(&t, &psub(&ps1(), &mono(1, 2 + 2 * i)));
            t = pdiv(&t, &psub(&ps1(), &mono(1, 5 + 2 * i)));
        }
        y = padd(&y, &t);
        k += 1;
    }
    pmul(&pmul(&mono(2, 3), &geo(3)), &y)
}

// k-recursion (eq:krec, eq:Tladder)
fn alpha(k: usize) -> Ps {
    pmul(&mono(2, k + 1), &geo(k + 1))
}
fn gamma(k: usize) -> Ps {
    psub(&alpha(k + 1), &alpha(k))
}
fn a_cap(k: usize) -> Ps {
    pmul(&mono(2, 1), &geo(k + 1))
}
fn c_cap(k: usize) -> Ps {
    psub(&pmul(&mono(2, k + 3), &geo(k + 2)), &pmul(&mono(2, k + 2), &geo(k + 1)))
}
fn ladder(k: usize, head: &dyn Fn(usize) -> Ps, step: &dyn Fn(usize) -> Ps) -> Ps {
    let mut s = ps0();
    let mut prod = ps1();
    let mut j = 0usize;
    loop {
        s = padd(&s, &pmul(&head(k + 2 * j), &prod));
        prod = pmul(&prod, &step(k + 2 * j));
        j += 1;
        if ord(&prod) > N {
            break;
        }
    }
    s
}

/// Neumann series of the section identity: Phi_s = e_s (c_s + sum_{s'} q^{max(s,s')} Phi_{s'})
/// s ranges over s0..=N, e_s = 2 q^{theta+s}, c_s = q^{cpow*s}.
fn neumann(s0: usize, theta: usize, cpow: usize) -> Vec<Ps> {
    let idx: Vec<usize> = (s0..=N).collect();
    let src: Vec<Ps> = idx.iter().map(|&s| mono(2, theta + s + cpow * s)).collect();
    let mut phi = src.clone();
    for _ in 0..=N {
        let mut nw = src.clone();
        for (ii, &s) in idx.iter().enumerate() {
            for (jj, &sp) in idx.iter().enumerate() {
                let e = theta + s + s.max(sp);
                if e > N {
                    continue;
                }
                nw[ii] = padd(&nw[ii], &pmul(&mono(2, e), &phi[jj]));
            }
        }
        phi = nw;
    }
    phi
}
fn section(phi: &[Ps], s0: usize, k: usize) -> Ps {
    let mut g = ps0();
    for (ii, p) in phi.iter().enumerate() {
        let s = s0 + ii;
        if k * s <= N {
            g = padd(&g, &pmul(&mono(1, k * s), p));
        }
    }
    g
}

fn check(name: &str, x: &Ps, y: &Ps) -> bool {
    let ok = x == y;
    println!("  {:<58} {}", name, if ok { "EQUAL to q^36" } else { "MISMATCH" });
    if !ok {
        println!("     lhs {:?}\n     rhs {:?}", &x[..12], &y[..12]);
    }
    ok
}

fn part_a() -> bool {
    println!("PART A  implementation cross-checks (exact integer power series, order q^{N})");
    let mut ok = true;
    let tc = travel_closed();
    let sig1 = ladder(1, &a_cap, &c_cap);
    let sig0 = ladder(0, &a_cap, &c_cap);
    ok &= check("1-Sigma_1: closed form vs k-recursion", &tc, &psub(&ps1(), &sig1));
    println!("     Sigma_1 = {:?} (paper: 0,2,0,2,-4,6,-4,...)", &sig1[..8]);
    let sec = se_closed();
    let s1 = ladder(1, &alpha, &gamma);
    let s0 = ladder(0, &alpha, &gamma);
    ok &= check("S_e: closed form vs 1-S_1 (k-recursion)", &sec, &psub(&ps1(), &s1));
    let pb = p12_banked();
    ok &= check("P_12: eq:p12banked vs eq:p12closed (Bessel d_k)", &pb, &p12_bessel());
    let t1_closed = pdiv(&pb, &sec);
    let t1_ladder = pdiv(&ladder(1, &|k| alpha(k + 1), &gamma), &psub(&ps1(), &s1));
    ok &= check("t_1: P_12/S_e vs T_1/(1-S_1) (eq:Tladder)", &t1_closed, &t1_ladder);
    // Neumann series, bulk instance (s0,theta)=(1,0)
    let psi = neumann(1, 0, 1);
    let phi = neumann(1, 0, 0);
    let t1_neu = section(&psi, 1, 1);
    let t0_neu = section(&phi, 1, 1);
    let b0_neu = section(&phi, 1, 0);
    ok &= check("t_1: P_12/S_e vs Neumann sum_s q^s Psi_s (def:model)", &t1_closed, &t1_neu);
    ok &= check("1+t_0 (Neumann) vs 1/S_e", &padd(&ps1(), &t0_neu), &pinv(&sec));
    ok &= check("b_0 (Neumann) vs S_0/(1-S_1)", &b0_neu, &pdiv(&s0, &psub(&ps1(), &s1)));
    println!("     S_0/(1-S_1) = {:?} (paper: 0,2,2,6,2,18,6,42,...)", &b0_neu[..9]);
    // travel instance (s0,theta)=(0,1), c=1
    let phit = neumann(0, 1, 0);
    ok &= check("G^T_0 (Neumann) vs Sigma_0/(1-Sigma_1)", &section(&phit, 0, 0), &pdiv(&sig0, &psub(&ps1(), &sig1)));
    let nonneg = t1_neu.iter().all(|c| *c >= 0);
    println!("     t_1 = {:?} ...", &t1_neu[..14]);
    println!("     t_1 coefficients to q^{N} all >= 0: {} (observation; the proof is structural)", nonneg);
    ok
}

// ---------------------------------------------------------------- main
fn main() {
    let ok_a = part_a();

    println!("\nPART B  point enclosures (exact rational, cross-check against printed values)");
    let q1 = Q::new(BigInt::from(449453630558948i64), BigInt::from(1_000_000_000_000_000i64));
    let e = se(&q1, &q1);
    let p = p12(&q1, &q1);
    let s = sgate(&q1, &q1).unwrap();
    let t = travel(&q1, &q1);
    let tau = -f(&q1).ln();
    println!("  at q = 0.449453630558948 (q* to 15 digits):");
    println!("    S_e        in [{:.12}, {:.12}]", f(&e.lo), f(&e.hi));
    println!("    Sigma_1^bulk = 1-S_e ~ {:.6}   (paper1 prints 0.48044...)", 1.0 - f(&e.lo));
    println!("    S_e/sqrt(tau) ~ {:.4}         (paper2 prints 0.581)", f(&e.lo) / tau.sqrt());
    println!("    P_12       in [{:.12}, {:.12}]", f(&p.lo), f(&p.hi));
    println!("    s=g_V t_1  in [{:.12}, {:.12}]   (paper2 app:gate prints |s|=0.296)", f(&s.lo), f(&s.hi));
    println!("    1-Sigma_1  in [{:.3e}, {:.3e}]   (should straddle ~0)", f(&t.lo), f(&t.hi));
    let half = rq(1, 2);
    let s_half = sgate(&half, &half).unwrap();
    println!("  at q = 1/2: S_e in [{:.6}, {:.6}], s in [{:.6}, {:.6}]", f(&se(&half, &half).lo), f(&se(&half, &half).hi), f(&s_half.lo), f(&s_half.hi));

    println!("\nPART C  certificates on the real segment (bisection, exact rationals, depth <= 60)");
    let zero = Q::zero();
    let qbar = rq(9, 20);
    let r1 = certify(zero.clone(), qbar.clone(), 60, |a, b| pos_pred(se(a, b)));
    show("S_e > 0 on [0, 9/20]", &r1);
    let r2 = certify(zero.clone(), qbar.clone(), 60, |a, b| match sgate(a, b) {
        None => St::Unknown,
        Some(s) => pos_pred(Iv::pt(Q::one()).sub(&s)),
    });
    show("1 - g_V t_1 > 0 on [0, 9/20]", &r2);
    let r2b = certify(zero.clone(), qbar.clone(), 60, |a, b| match sgate(a, b) {
        None => St::Unknown,
        Some(s) => pos_pred(Iv::pt(Q::one()).add(&s)),
    });
    show("1 + g_V t_1 > 0 on [0, 9/20]  (so |s|<1)", &r2b);
    let qlo = rq(44945363, 100000000);
    let qhi = rq(44945364, 100000000);
    let r3 = certify(zero.clone(), qlo.clone(), 60, |a, b| pos_pred(travel(a, b)));
    show("1 - Sigma_1 > 0 on [0, 0.44945363]", &r3);
    let th = travel(&qhi, &qhi);
    let neg_hi = th.hi < zero;
    println!(
        "  {:<46} {}  enclosure [{:.3e}, {:.3e}]",
        "1 - Sigma_1 < 0 at q = 0.44945364",
        if neg_hi { "CERTIFIED  " } else { "NOT CERTIFIED" },
        f(&th.lo),
        f(&th.hi)
    );

    println!("\nPART D  negative controls (must NOT certify)");
    let n1 = certify(zero.clone(), qbar.clone(), 60, |a, b| pos_pred(travel(a, b)));
    show("[control] 1 - Sigma_1 > 0 on [0, 9/20]", &n1);
    let c = rq(7, 2);
    let n2 = certify(zero.clone(), qbar.clone(), 60, |a, b| match sgate(a, b) {
        None => St::Unknown,
        Some(s) => pos_pred(Iv::pt(Q::one()).sub(&s.scale(&c))),
    });
    show("[control] 1 - (7/2) g_V t_1 > 0 on [0, 9/20]", &n2);
    let controls_ok = !n1.ok && !n2.ok;

    let all = ok_a && r1.ok && r2.ok && r2b.ok && r3.ok && neg_hi && controls_ok;
    println!("\nSUMMARY: part A {} | S_e {} | gate {} | |s|<1 {} | 1-Sigma_1 bracket {} | controls rejected {}",
        ok_a, r1.ok, r2.ok, r2b.ok, r3.ok && neg_hi, controls_ok);
    println!("{}", if all { "ALL CHECKS PASS" } else { "SOME CHECK FAILED" });
    if !all {
        std::process::exit(1);
    }
    let _ = Signed::abs(&Q::one());
}
