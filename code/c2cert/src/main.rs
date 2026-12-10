//! c2cert -- independent re-certification of (C2) of paper2a Remark rem:Gasym, using FLINT/Arb
//! (acb complex ball arithmetic, libflint 3.6, called through a minimal FFI; no home-made rounding).
//!
//! What is certified (re-derived from the statement of paper2a thm:Gasym(ii), not from the old
//! certificate's code):
//!   f1(q) = 1 - Sigma_1(q) = sum_{k>=0} (-1)^k 2^k (1-q)^k q^{k^2} / (q;q)_{2k}        (thm:fredholm(v))
//!   Se(q) = sum_{k>=0} (-1)^k 2^k (1-q)^k q^{k^2+k} / (q;q)_{2k}                        (eq:blocks)
//!   P12(q)= sum_{k>=1} (-1)^{k-1} 2^k (1-q)^k q^{k^2+k+1} (1-q^{2k}) / (q;q)_{2k+1}     (lem:P12sum)
//!   Dq(q) = Se(q) - gU(q) P12(q),  gU = q/(1-q^2)                                        (lem:forward(c))
//! On |q| = R the winding number of f1 and of Dq around 0 is computed by the argument
//! principle: the circle is covered by arcs; each arc is enclosed in a complex box, the function
//! is evaluated on the box in ball arithmetic (truncated series + rigorous tail bound added to the
//! radius); if the image box excludes 0, the argument change along the arc equals the principal
//! argument of F(end)/F(start) (a closed convex set missing 0 lies in an open half-plane). The sum
//! of these arguments, divided by 2*pi, must contain a unique integer.
//!
//! Usage: c2cert            (runs the fixed battery below)
use std::ffi::CStr;
use std::os::raw::{c_char, c_int};

#[repr(C)]
pub struct ArbS { _d: [u64; 6] }
#[repr(C)]
pub struct AcbS { _d: [u64; 12] }
#[repr(C)]
pub struct MagS { _d: [u64; 2] }

#[link(name = "flint")]
extern "C" {
    fn arb_init(x: *mut ArbS);
    fn arb_clear(x: *mut ArbS);
    fn arb_set_si(x: *mut ArbS, v: i64);
    fn arb_set(x: *mut ArbS, y: *const ArbS);
    fn arb_add(z: *mut ArbS, x: *const ArbS, y: *const ArbS, prec: i64);
    fn arb_sub(z: *mut ArbS, x: *const ArbS, y: *const ArbS, prec: i64);
    fn arb_mul(z: *mut ArbS, x: *const ArbS, y: *const ArbS, prec: i64);
    fn arb_div(z: *mut ArbS, x: *const ArbS, y: *const ArbS, prec: i64);
    fn arb_pow_ui(z: *mut ArbS, x: *const ArbS, e: u64, prec: i64);
    fn arb_mul_2exp_si(z: *mut ArbS, x: *const ArbS, e: i64);
    fn arb_const_pi(z: *mut ArbS, prec: i64);
    fn arb_sin_cos_pi(s: *mut ArbS, c: *mut ArbS, x: *const ArbS, prec: i64);
    fn arb_get_mag(m: *mut MagS, x: *const ArbS);
    fn arb_is_positive(x: *const ArbS) -> c_int;
    fn arb_is_negative(x: *const ArbS) -> c_int;
    fn arb_get_str(x: *const ArbS, n: i64, flags: u64) -> *mut c_char;
    fn arb_get_unique_fmpz(z: *mut i64, x: *const ArbS) -> c_int;
    fn mag_init(m: *mut MagS);
    fn mag_clear(m: *mut MagS);
    fn acb_init(x: *mut AcbS);
    fn acb_clear(x: *mut AcbS);
    fn acb_set_si(x: *mut AcbS, v: i64);
    fn acb_set_arb_arb(z: *mut AcbS, re: *const ArbS, im: *const ArbS);
    fn acb_add(z: *mut AcbS, x: *const AcbS, y: *const AcbS, prec: i64);
    fn acb_sub(z: *mut AcbS, x: *const AcbS, y: *const AcbS, prec: i64);
    fn acb_mul(z: *mut AcbS, x: *const AcbS, y: *const AcbS, prec: i64);
    fn acb_div(z: *mut AcbS, x: *const AcbS, y: *const AcbS, prec: i64);
    fn acb_pow_ui(z: *mut AcbS, x: *const AcbS, e: u64, prec: i64);
    fn acb_contains_zero(x: *const AcbS) -> c_int;
    fn acb_arg(r: *mut ArbS, z: *const AcbS, prec: i64);
    fn acb_add_error_mag(x: *mut AcbS, m: *const MagS);
    fn acb_get_real(r: *mut ArbS, z: *const AcbS);
    fn acb_get_imag(r: *mut ArbS, z: *const AcbS);
}

const PREC: i64 = 160;
const K: usize = 16; // terms kept; tail bounded rigorously

struct R(Box<ArbS>);
impl R {
    fn new() -> R { let mut b = Box::new(ArbS { _d: [0; 6] }); unsafe { arb_init(&mut *b) }; R(b) }
    fn si(v: i64) -> R { let mut r = R::new(); unsafe { arb_set_si(r.m(), v) }; r }
    fn frac(n: i64, d: i64) -> R { let (a, b) = (R::si(n), R::si(d)); a.div(&b) }
    fn p(&self) -> *const ArbS { &*self.0 }
    fn m(&mut self) -> *mut ArbS { &mut *self.0 }
    fn add(&self, o: &R) -> R { let mut z = R::new(); unsafe { arb_add(z.m(), self.p(), o.p(), PREC) }; z }
    fn sub(&self, o: &R) -> R { let mut z = R::new(); unsafe { arb_sub(z.m(), self.p(), o.p(), PREC) }; z }
    fn mul(&self, o: &R) -> R { let mut z = R::new(); unsafe { arb_mul(z.m(), self.p(), o.p(), PREC) }; z }
    fn div(&self, o: &R) -> R { let mut z = R::new(); unsafe { arb_div(z.m(), self.p(), o.p(), PREC) }; z }
    fn pow(&self, e: u64) -> R { let mut z = R::new(); unsafe { arb_pow_ui(z.m(), self.p(), e, PREC) }; z }
    fn mul2e(&self, e: i64) -> R { let mut z = R::new(); unsafe { arb_mul_2exp_si(z.m(), self.p(), e) }; z }
    fn pos(&self) -> bool { unsafe { arb_is_positive(self.p()) != 0 } }
    fn neg(&self) -> bool { unsafe { arb_is_negative(self.p()) != 0 } }
    fn s(&self, n: i64) -> String { unsafe { CStr::from_ptr(arb_get_str(self.p(), n, 0)).to_string_lossy().into_owned() } }
    fn clone(&self) -> R { let mut z = R::new(); unsafe { arb_set(z.m(), self.p()) }; z }
}
impl Drop for R { fn drop(&mut self) { unsafe { arb_clear(&mut *self.0) } } }

struct C(Box<AcbS>);
impl C {
    fn new() -> C { let mut b = Box::new(AcbS { _d: [0; 12] }); unsafe { acb_init(&mut *b) }; C(b) }
    fn si(v: i64) -> C { let mut c = C::new(); unsafe { acb_set_si(c.m(), v) }; c }
    fn ri(re: &R, im: &R) -> C { let mut c = C::new(); unsafe { acb_set_arb_arb(c.m(), re.p(), im.p()) }; c }
    fn p(&self) -> *const AcbS { &*self.0 }
    fn m(&mut self) -> *mut AcbS { &mut *self.0 }
    fn add(&self, o: &C) -> C { let mut z = C::new(); unsafe { acb_add(z.m(), self.p(), o.p(), PREC) }; z }
    fn sub(&self, o: &C) -> C { let mut z = C::new(); unsafe { acb_sub(z.m(), self.p(), o.p(), PREC) }; z }
    fn mul(&self, o: &C) -> C { let mut z = C::new(); unsafe { acb_mul(z.m(), self.p(), o.p(), PREC) }; z }
    fn div(&self, o: &C) -> C { let mut z = C::new(); unsafe { acb_div(z.m(), self.p(), o.p(), PREC) }; z }
    fn pow(&self, e: u64) -> C { let mut z = C::new(); unsafe { acb_pow_ui(z.m(), self.p(), e, PREC) }; z }
    fn has0(&self) -> bool { unsafe { acb_contains_zero(self.p()) != 0 } }
    fn arg(&self) -> R { let mut r = R::new(); unsafe { acb_arg(r.m(), self.p(), PREC) }; r }
    fn add_err(&mut self, e: &R) { unsafe { let mut m = MagS { _d: [0; 2] }; mag_init(&mut m); arb_get_mag(&mut m, e.p()); acb_add_error_mag(self.m(), &m); mag_clear(&mut m); } }
    fn re(&self) -> R { let mut r = R::new(); unsafe { acb_get_real(r.m(), self.p()) }; r }
    fn im(&self) -> R { let mut r = R::new(); unsafe { acb_get_imag(r.m(), self.p()) }; r }
}
impl Drop for C { fn drop(&mut self) { unsafe { acb_clear(&mut *self.0) } } }

/// Rigorous upper bound (as an Arb ball whose upper endpoint is the bound) for
/// sum_{k>K} T_k(r), T_k(r) = (2(1+r))^k r^{k^2} / prod_{m=1}^{2k} (1 - r^m), given r (ball) with 0<r<1.
/// T_{k+1}/T_k = 2(1+r) r^{2k+1} / ((1-r^{2k+1})(1-r^{2k+2})) is decreasing in k, so for k >= K+1
/// it is at most rho := its value at k = K+1, and the tail is at most T_{K+1}/(1-rho).
fn tail_bound(r: &R) -> R {
    let one = R::si(1);
    let two1r = R::si(2).mul(&one.add(r));
    let k1 = (K + 1) as u64;
    let mut den = R::si(1);
    for m in 1..=(2 * k1) { den = den.mul(&one.sub(&r.pow(m))); }
    let t = two1r.pow(k1).mul(&r.pow(k1 * k1)).div(&den);
    let e = 2 * k1 + 1;
    let rho = two1r.mul(&r.pow(e)).div(&one.sub(&r.pow(e)).mul(&one.sub(&r.pow(e + 1))));
    let omr = one.sub(&rho);
    assert!(omr.pos(), "tail ratio not < 1");
    t.div(&omr)
}

/// (f1, Dq) on an acb ball q whose points satisfy |q| <= rmax (rmax a ball; its upper end is used).
fn eval(q: &C, rmax: &R) -> (C, C) {
    let one = C::si(1);
    let omq = one.sub(q);
    let n = 2 * K + 1;
    let mut poch = vec![C::si(1)];
    for m in 1..=n { let v = poch[m - 1].mul(&one.sub(&q.pow(m as u64))); poch.push(v); }
    let mut f1 = C::si(0);
    let mut se = C::si(0);
    let mut p12 = C::si(0);
    for k in 0..=K {
        let ku = k as u64;
        let base = C::si(2).pow(ku).mul(&omq.pow(ku)); // 2^k (1-q)^k
        let tf = base.mul(&q.pow(ku * ku)).div(&poch[2 * k]);
        let ts = base.mul(&q.pow(ku * ku + ku)).div(&poch[2 * k]);
        if k % 2 == 0 { f1 = f1.add(&tf); se = se.add(&ts); } else { f1 = f1.sub(&tf); se = se.sub(&ts); }
        if k >= 1 {
            let tp = base.mul(&q.pow(ku * ku + ku + 1)).mul(&one.sub(&q.pow(2 * ku))).div(&poch[2 * k + 1]);
            if k % 2 == 1 { p12 = p12.add(&tp); } else { p12 = p12.sub(&tp); }
        }
    }
    // tails: |f1 term_k|, |Se term_k| <= T_k(r);  |P12 term_k| <= T_k(r) * 2/(1-r)
    let tb = tail_bound(rmax);
    let tp = tb.mul(&R::si(2)).div(&R::si(1).sub(rmax));
    f1.add_err(&tb);
    se.add_err(&tb);
    p12.add_err(&tp);
    let g = q.div(&one.sub(&q.mul(q)));
    let dq = se.sub(&g.mul(&p12));
    (f1, dq)
}

/// point R e^{2 pi i phi}, phi = j / 2^d
fn circle_point(rad: &R, j: i64, d: i64) -> C {
    let x = R::si(j).mul2e(1 - d); // 2 phi
    let (mut s, mut c) = (R::new(), R::new());
    unsafe { arb_sin_cos_pi(s.m(), c.m(), x.p(), PREC) };
    C::ri(&rad.mul(&c), &rad.mul(&s))
}

struct Wind { which: usize, rad: R, arcs: usize, maxdepth: i64, argsum: R, last: Option<C>, first: Option<C> }

impl Wind {
    fn f(&self, q: &C, rmax: &R) -> C { let (a, b) = eval(q, rmax); if self.which == 0 { a } else { b } }
    /// arc [j/2^d, (j+1)/2^d]
    fn arc(&mut self, j: i64, d: i64) -> bool {
        if d > 30 { return false; }
        // enclosing box: centre at the midpoint of the arc, half-side e = 4 R 2^{-d} >= R*pi*2^{-d}
        let mut ball = circle_point(&self.rad, 2 * j + 1, d + 1);
        let e = self.rad.mul2e(2 - d);
        ball.add_err(&e);
        // |q| <= R + sqrt2 e + (centre radius) <= R (1 + 8 * 2^{-d}) + 2^{-100}
        let rmax = self.rad.add(&self.rad.mul2e(3 - d)).add(&R::si(1).mul2e(-100));
        let img = self.f(&ball, &rmax);
        if img.has0() {
            return self.arc(2 * j, d + 1) && self.arc(2 * j + 1, d + 1);
        }
        self.arcs += 1;
        if d > self.maxdepth { self.maxdepth = d; }
        let rpt = self.rad.add(&R::si(1).mul2e(-100));
        let end = self.f(&circle_point(&self.rad, j + 1, d), &rpt);
        let start = match self.last.take() { Some(v) => v, None => { let v = self.f(&circle_point(&self.rad, j, d), &rpt); self.first = Some(self.f(&circle_point(&self.rad, j, d), &rpt)); v } };
        let a = end.div(&start).arg();
        self.argsum = self.argsum.add(&a);
        self.last = Some(end);
        true
    }
}

fn winding(which: usize, rn: i64, rd: i64, d0: i64) -> Option<(i64, usize, i64, String)> {
    let mut w = Wind { which, rad: R::frac(rn, rd), arcs: 0, maxdepth: 0, argsum: R::si(0), last: None, first: None };
    for j in 0..(1i64 << d0) { if !w.arc(j, d0) { return None; } }
    let mut pi2 = R::new();
    unsafe { arb_const_pi(pi2.m(), PREC) };
    let pi2 = pi2.mul2e(1);
    let n = w.argsum.div(&pi2);
    let mut z: i64 = 0;
    let ok = unsafe { arb_get_unique_fmpz(&mut z, n.p()) } != 0;
    if !ok { return None; }
    Some((z, w.arcs, w.maxdepth, n.s(12)))
}

fn real_vals(n: i64, d: i64) -> (R, R) {
    let q = C::ri(&R::frac(n, d), &R::si(0));
    let (f1, dq) = eval(&q, &R::frac(n, d).add(&R::si(1).mul2e(-100)));
    // imaginary parts are exactly zero in the series part but carry the tail radius; real part is the value
    let _ = (f1.im(), dq.im());
    (f1.re(), dq.re())
}

fn main() {
    let names = ["1-Sigma_1", "D_q"];
    println!("c2cert: FLINT/Arb acb ball arithmetic, prec {} bits, K = {} kept terms + rigorous tail", PREC, K);
    println!("--- real-axis values (certified balls) ---");
    for &(n, d) in &[(449453630558i64, 1000000000000i64), (449453630560, 1000000000000), (4489, 10000), (45, 100), (5409, 10000), (5411, 10000), (5405, 10000)] {
        let (f1, dq) = real_vals(n, d);
        println!("q = {}/{}:  1-Sigma_1 = {} [{}]   D_q = {} [{}]", n, d, f1.s(15), if f1.pos() {"+"} else if f1.neg() {"-"} else {"?"}, dq.s(15), if dq.pos() {"+"} else if dq.neg() {"-"} else {"?"});
    }
    {
        // D_q at q_1 for comparison with the paper's 0.4134524690
        let (_, dq) = real_vals(449453630558948, 1000000000000000);
        println!("D_q(0.449453630558948) = {}", dq.s(15));
    }
    println!("--- winding numbers on |q| = R (argument principle) ---");
    let radii: [(i64, i64); 7] = [(44, 100), (46, 100), (5, 10), (5405, 10000), (5408, 10000), (5409, 10000), (5415, 10000)];
    for &(rn, rd) in &radii {
        for which in 0..2 {
            match winding(which, rn, rd, 8) {
                Some((z, arcs, md, s)) => println!("R = {}/{}  {:<10} winding = {}   (arg sum / 2pi = {}; {} arcs, max depth {})", rn, rd, names[which], z, s, arcs, md),
                None => println!("R = {}/{}  {:<10} NOT CERTIFIED (zero not excluded at depth 30 or no unique integer)", rn, rd, names[which]),
            }
        }
    }
}
