// Floating-point (NON-rigorous) evaluation of the blocks, used for exploration
// and for the decimal values of the constants. The certificates are in ball.rs.
#[derive(Clone, Copy, Debug)]
pub struct C {
    pub re: f64,
    pub im: f64,
}
impl C {
    pub fn new(re: f64, im: f64) -> C { C { re, im } }
    pub fn r(x: f64) -> C { C { re: x, im: 0.0 } }
    pub fn add(self, o: C) -> C { C::new(self.re + o.re, self.im + o.im) }
    pub fn sub(self, o: C) -> C { C::new(self.re - o.re, self.im - o.im) }
    pub fn mul(self, o: C) -> C {
        C::new(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)
    }
    pub fn scale(self, s: f64) -> C { C::new(self.re * s, self.im * s) }
    pub fn inv(self) -> C {
        let d = self.re * self.re + self.im * self.im;
        C::new(self.re / d, -self.im / d)
    }
    pub fn div(self, o: C) -> C { self.mul(o.inv()) }
    pub fn abs(self) -> f64 { self.re.hypot(self.im) }
    pub fn arg(self) -> f64 { self.im.atan2(self.re) }
    pub fn powi(self, n: u32) -> C {
        let mut r = C::r(1.0);
        for _ in 0..n { r = r.mul(self); }
        r
    }
}

/// generic block sum_{j>=j0} sgn(j) (2(1-q))^j q^{e(j)} num(j,q) / (q;q)_{den(j)}
fn block(q: C, jmax: u32, f: &dyn Fn(u32, C) -> Option<(C, u32, u32)>) -> C {
    // f returns (extra numerator factor, exponent of q, index of q-Pochhammer)
    let mut s = C::r(0.0);
    let two1q = C::r(1.0).sub(q).scale(2.0);
    for j in 0..jmax {
        if let Some((num, e, d)) = f(j, q) {
            let mut poch = C::r(1.0);
            for i in 1..=d { poch = poch.mul(C::r(1.0).sub(q.powi(i))); }
            let mut t = two1q.powi(j).mul(q.powi(e)).mul(num).div(poch);
            if j % 2 == 1 { t = t.scale(-1.0); }
            s = s.add(t);
        }
    }
    s
}
/// 1 - Sigma_1 = cos(Z; q^2)
pub fn cosz(q: C) -> C { block(q, 30, &|j, _| Some((C::r(1.0), j * j, 2 * j))) }
/// S_e = cos(z0; q^2) = A
pub fn se(q: C) -> C { block(q, 30, &|j, _| Some((C::r(1.0), j * j + j, 2 * j))) }
/// B = cos(z0/q; q^2)
pub fn bb(q: C) -> C { block(q, 30, &|j, _| Some((C::r(1.0), j * j - j, 2 * j))) }
/// P12 = T1 (ladder form, independent of the A,B identity)
pub fn p12(q: C) -> C {
    // sum_{k>=1} (-1)^{k-1} (2(1-q))^k q^{k^2+k+1}(1-q^{2k})/(q;q)_{2k+1}
    block(q, 30, &|k, q| {
        if k == 0 { None } else { Some((C::r(-1.0).mul(C::r(1.0).sub(q.powi(2 * k))), k * k + k + 1, 2 * k + 1)) }
    })
}
pub fn g_u(q: C) -> C { q.div(C::r(1.0).sub(q.mul(q))) }
pub fn g_v(q: C) -> C { q.div(C::r(1.0).sub(q)) }
pub fn dq(q: C) -> C { se(q).sub(g_u(q).mul(p12(q))) }
pub fn d1(q: C) -> C { se(q).sub(g_v(q).mul(p12(q))) }

pub fn winding(f: &dyn Fn(C) -> C, rho: f64, n: usize) -> f64 {
    let mut tot = 0.0;
    let mut prev = f(C::r(rho));
    for k in 1..=n {
        let t = 2.0 * std::f64::consts::PI * (k as f64) / (n as f64);
        let v = f(C::new(rho * t.cos(), rho * t.sin()));
        tot += v.div(prev).arg();
        prev = v;
    }
    tot / (2.0 * std::f64::consts::PI)
}

pub fn newton(f: &dyn Fn(C) -> C, mut z: C) -> Option<C> {
    for _ in 0..60 {
        let h = 1e-7;
        let fz = f(z);
        let d = f(z.add(C::r(h))).sub(f(z.sub(C::r(h)))).scale(0.5 / h);
        let step = fz.div(d);
        z = z.sub(step);
        if step.abs() < 1e-15 { return Some(z); }
        if z.abs() > 0.97 { return None; }
    }
    if f(z).abs() < 1e-10 { Some(z) } else { None }
}
