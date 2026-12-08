// Rigorous complex ball arithmetic in IEEE f64 (round-to-nearest).
// A Ball {re, im, rad} stands for the closed disc |z - (re + i im)| <= rad.
// Every operation returns a ball that contains all results of the exact operation
// applied to points of the input balls. Floating-point rounding of the centre is
// bounded a priori (standard model |fl(a op b) - a op b| <= u|a op b|, u = 2^-53)
// and added to the radius; radii are inflated by a factor (1 + 16u) after every
// operation to absorb rounding in the radius computation itself. The bounds used
// are deliberately generous (factors 2-4 over the textbook constants).

pub const U: f64 = 1.1102230246251565e-16; // 2^-53

#[inline]
fn up(x: f64) -> f64 {
    // a value >= x for nonnegative x computed with a few roundings
    x * (1.0 + 16.0 * U) + f64::MIN_POSITIVE
}

#[derive(Clone, Copy, Debug)]
pub struct Ball {
    pub re: f64,
    pub im: f64,
    pub rad: f64,
}

impl Ball {
    pub fn exact(re: f64, im: f64) -> Ball { Ball { re, im, rad: 0.0 } }
    pub fn real(x: f64) -> Ball { Ball::exact(x, 0.0) }
    pub fn with_rad(re: f64, im: f64, rad: f64) -> Ball { Ball { re, im, rad } }
    /// upper bound for |centre|
    pub fn cabs_up(&self) -> f64 { up(self.re.abs() + self.im.abs()).min(up(self.re.hypot(self.im) * (1.0 + 4.0 * U))) }
    /// upper bound for max |z| over the ball
    pub fn mag_up(&self) -> f64 { up(self.cabs_up() + self.rad) }
    /// lower bound for |centre|
    pub fn cabs_lo(&self) -> f64 { self.re.hypot(self.im) * (1.0 - 8.0 * U) }
    /// lower bound for min |z| over the ball (may be negative => ball may contain 0)
    pub fn mig_lo(&self) -> f64 { (self.cabs_lo() - self.rad) * (1.0 - 8.0 * U) }

    pub fn add(self, o: Ball) -> Ball {
        let re = self.re + o.re;
        let im = self.im + o.im;
        let e = U * (re.abs() + im.abs());
        Ball { re, im, rad: up(up(self.rad + o.rad) + e) }
    }
    pub fn neg(self) -> Ball { Ball { re: -self.re, im: -self.im, rad: self.rad } }
    pub fn sub(self, o: Ball) -> Ball { self.add(o.neg()) }
    pub fn mul(self, o: Ball) -> Ball {
        let (a, b, c, d) = (self.re, self.im, o.re, o.im);
        let re = a * c - b * d;
        let im = a * d + b * c;
        let e = 4.0 * U * (a.abs() * c.abs() + b.abs() * d.abs() + a.abs() * d.abs() + b.abs() * c.abs());
        let ma = self.cabs_up();
        let mb = o.cabs_up();
        let r = up(ma * o.rad) + up(mb * self.rad) + up(self.rad * o.rad);
        Ball { re, im, rad: up(up(r) + up(e)) }
    }
    pub fn scale(self, s: f64) -> Ball { self.mul(Ball::real(s)) }
    pub fn inv(self) -> Ball {
        let lo = self.cabs_lo();
        let mlo = (lo - self.rad) * (1.0 - 8.0 * U);
        assert!(mlo > 0.0, "inverse of a ball containing 0");
        let m2 = self.re * self.re + self.im * self.im;
        let re = self.re / m2;
        let im = -self.im / m2;
        // |1/z - 1/c| <= r / (|c| (|c| - r)); centre rounding <= 8u/|c|
        let r = up(self.rad / (lo * mlo)) + up(8.0 * U / lo);
        Ball { re, im, rad: up(r) }
    }
    pub fn div(self, o: Ball) -> Ball { self.mul(o.inv()) }
    pub fn powi(self, n: u32) -> Ball {
        let mut r = Ball::real(1.0);
        for _ in 0..n { r = r.mul(self); }
        r
    }
    pub fn excludes_zero(&self) -> bool { self.mig_lo() > 0.0 }
    /// true iff the ball lies in Re > 0 (for real-axis balls: certified positive)
    pub fn pos(&self) -> bool { self.re - up(self.rad) > 0.0 }
    pub fn negv(&self) -> bool { self.re + up(self.rad) < 0.0 }
}

/// lower bound for prod_{i>=1} (1 - m^i), 0 <= m < 1
pub fn poch_inf_lo(m: f64) -> f64 {
    assert!(m < 1.0);
    let mut p = 1.0f64;
    let mut mi = 1.0f64;
    let k = 2000;
    for _ in 0..k {
        mi *= m;
        p *= 1.0 - mi * (1.0 + 4.0 * U); // (1 - m^i) computed slightly low
    }
    let tail = mi * m / (1.0 - m) * (1.0 + 1e-10);
    p * (1.0 - tail) * (1.0 - 1e-12)
}

/// generic block on a ball Q:
///   sum_{j>=j0} (-1)^j (2(1-q))^j q^{e(j)} num_j(q) / (q;q)_{d(j)},
/// truncated at J and enclosed with an explicit tail bound.
/// `kind`: 0 => 1-Sigma_1 (e=j^2, d=2j), 1 => S_e (e=j^2+j, d=2j),
///         2 => B (e=j^2-j, d=2j), 3 => P12 ladder (j>=1, sign (-1)^{j-1}, e=j^2+j+1,
///              num = 1-q^{2j}, d=2j+1).
pub fn block(q: Ball, kind: u8) -> Ball {
    let jmax: u32 = 24;
    let one = Ball::real(1.0);
    let two1q = one.sub(q).scale(2.0);
    let mut s = Ball::real(0.0);
    for j in 0..jmax {
        if kind == 3 && j == 0 { continue; }
        let (e, d) = match kind {
            0 => (j * j, 2 * j),
            1 => (j * j + j, 2 * j),
            2 => (j * j - j, 2 * j),
            _ => (j * j + j + 1, 2 * j + 1),
        };
        let mut poch = one;
        for i in 1..=d { poch = poch.mul(one.sub(q.powi(i))); }
        let mut t = two1q.powi(j).mul(q.powi(e)).div(poch);
        if kind == 3 { t = t.mul(one.sub(q.powi(2 * j))); }
        let sign_neg = if kind == 3 { (j - 1) % 2 == 1 } else { j % 2 == 1 };
        if sign_neg { t = t.neg(); }
        s = s.add(t);
    }
    // tail j >= jmax
    let m = q.mag_up();
    assert!(m < 0.9);
    let pm = poch_inf_lo(m);
    let j = jmax as f64;
    let c = 2.0 * (1.0 + m);
    let (e, numb) = match kind {
        0 => (j * j, 1.0),
        1 => (j * j + j, 1.0),
        2 => (j * j - j, 1.0),
        _ => (j * j + j + 1.0, 2.0),
    };
    // first omitted term bound; consecutive ratio <= c m^{2j-1} << 1/2, so tail <= 2 * first
    let ratio = c * m.powf(2.0 * j - 1.0);
    assert!(ratio < 0.5);
    let first = c.powf(j) * m.powf(e) * numb / pm;
    let tail = 2.0 * first * (1.0 + 1e-6) + 1e-300;
    Ball { re: s.re, im: s.im, rad: up(s.rad + tail) }
}

pub fn cosz(q: Ball) -> Ball { block(q, 0) }
pub fn se(q: Ball) -> Ball { block(q, 1) }
pub fn bb(q: Ball) -> Ball { block(q, 2) }
pub fn p12(q: Ball) -> Ball { block(q, 3) }
pub fn g_u(q: Ball) -> Ball { q.div(Ball::real(1.0).sub(q.mul(q))) }
pub fn g_v(q: Ball) -> Ball { q.div(Ball::real(1.0).sub(q)) }
pub fn dq(q: Ball) -> Ball { se(q).sub(g_u(q).mul(p12(q))) }
pub fn d1(q: Ball) -> Ball { se(q).sub(g_v(q).mul(p12(q))) }
