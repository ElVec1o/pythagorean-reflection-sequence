// Independent review checks for T2 draft, sections 4-6 (E, Lemma H/T, free pairing, Gamma weighted, item 5).
// f64 only; dense matrices <= 801x801 (~5 MB each). Memory guard: abort if any allocation plan exceeds 600 MB.
use std::collections::HashMap;

const MEM_CAP_BYTES: usize = 600 * 1024 * 1024;

fn guard(bytes: usize, what: &str) {
    if bytes > MEM_CAP_BYTES {
        panic!("memory guard: {} needs {} bytes", what, bytes);
    }
}

// ---------- the function E of section 4 ----------
#[derive(Clone)]
struct EF {
    rho: f64,
    q: f64,
    alpha: f64,
    c: Vec<f64>,
}
impl EF {
    fn new(rho: f64, q: f64) -> EF {
        let alpha = rho.ln() / q.ln();
        let mut c = vec![1.0];
        let mut qn = 1.0;
        for n in 1..400 {
            qn *= q;
            let prev = c[n - 1];
            let v = prev * (-(1.0 - rho * rho)) * qn / ((1.0 - qn) * (1.0 - rho * rho * qn));
            c.push(v);
            if v.abs() < 1e-300 {
                break;
            }
        }
        EF { rho, q, alpha, c }
    }
    fn f(&self, z: f64) -> f64 {
        let mut s = 0.0;
        let mut zp = 1.0;
        for &cn in &self.c {
            s += cn * zp;
            zp *= z;
            if zp.abs() * cn.abs() < 1e-300 && zp > 1.0 {
                break;
            }
        }
        s
    }
    fn e(&self, z: f64) -> f64 {
        z.powf(self.alpha) * self.f(z)
    }
    fn maxterm(&self, z: f64) -> f64 { let mut m: f64 = 0.0; let mut zp = 1.0; for &cn in &self.c { m = m.max((cn*zp).abs()); zp *= z; } m }
    // max |term| / |sum| (cancellation indicator)
    fn cancel(&self, z: f64) -> f64 {
        let mut s = 0.0;
        let mut m: f64 = 0.0;
        let mut zp = 1.0;
        for &cn in &self.c {
            s += cn * zp;
            m = m.max((cn * zp).abs());
            zp *= z;
        }
        m / s.abs().max(1e-300)
    }
}

// ---------- dense linear algebra ----------
fn solve(mut a: Vec<f64>, n: usize, mut b: Vec<f64>) -> Vec<f64> {
    for col in 0..n {
        let mut p = col;
        for r in col + 1..n {
            if a[r * n + col].abs() > a[p * n + col].abs() {
                p = r;
            }
        }
        if p != col {
            for j in 0..n {
                a.swap(col * n + j, p * n + j);
            }
            b.swap(col, p);
        }
        let d = a[col * n + col];
        for r in col + 1..n {
            let f = a[r * n + col] / d;
            if f != 0.0 {
                for j in col..n {
                    a[r * n + j] -= f * a[col * n + j];
                }
                b[r] -= f * b[col];
            }
        }
    }
    let mut x = vec![0.0; n];
    for i in (0..n).rev() {
        let mut s = b[i];
        for j in i + 1..n {
            s -= a[i * n + j] * x[j];
        }
        x[i] = s / a[i * n + i];
    }
    x
}

fn bisect<F: Fn(f64) -> f64>(f: &F, mut a: f64, mut b: f64) -> f64 {
    let mut fa = f(a);
    for _ in 0..200 {
        let m = 0.5 * (a + b);
        let fm = f(m);
        if fm == 0.0 {
            return m;
        }
        if (fm > 0.0) == (fa > 0.0) {
            a = m;
            fa = fm;
        } else {
            b = m;
        }
        if b - a < 1e-15 {
            break;
        }
    }
    0.5 * (a + b)
}

fn zeros_on<F: Fn(f64) -> f64>(f: &F, lo: f64, hi: f64, steps: usize) -> Vec<f64> {
    let mut out = vec![];
    let mut xp = lo;
    let mut fp = f(lo);
    for i in 1..=steps {
        let x = lo + (hi - lo) * i as f64 / steps as f64;
        let fx = f(x);
        if fx.is_finite() && fp.is_finite() && (fx > 0.0) != (fp > 0.0) {
            out.push(bisect(f, xp, x));
        }
        xp = x;
        fp = fx;
    }
    out
}

// ---------- free chain ----------
struct Free {
    ce: i32,
    cp: i32,
    ct: i32,
    kappa: f64,
}
impl Free {
    fn par(&self, x: f64) -> (f64, f64, f64, EF) {
        let n = (self.ce + self.cp) as f64;
        let d = (self.ct - self.cp) as f64;
        let t = x.powf(n);
        let q = t * t;
        let rho = x.powf(d);
        (t, q, rho, EF::new(rho, q))
    }
    fn pole_fn(&self, x: f64) -> f64 {
        let (t, q, rho, ef) = self.par(x);
        let k = self.kappa;
        let e = |eta: f64| ef.e(k * q.powf(eta));
        let _ = t;
        e(-0.5) - rho * e(0.5)
    }
    fn det(&self, x: f64) -> f64 {
        let (t, q, rho, _) = self.par(x);
        let mut s = 0.0;
        let mut term = 1.0; // k=0
        s += term;
        let mut qk = 1.0; // Q^{k}
        for k in 1..400 {
            // term_k = term_{k-1} * (-kappa t (1-rho^2)) * Q^{k-1} / ((1-Q^k)(1-rho^2 Q^{k-1}))
            let qkm1 = qk;
            qk *= q;
            term *= -self.kappa * t * (1.0 - rho * rho) * qkm1 / ((1.0 - qk) * (1.0 - rho * rho * qkm1));
            s += term;
            if term.abs() < 1e-30 {
                break;
            }
        }
        s
    }
    fn delta_b(&self, x: f64) -> f64 {
        let (_, q, rho, ef) = self.par(x);
        let k = self.kappa;
        ef.e(k) - (rho + (1.0 - rho * rho) * q / rho) * ef.e(k * q)
    }
}

fn free_check(fc: &Free, h: usize, xmax: f64) {
    println!(
        "== free chain (cE,cP,cT,kappa)=({},{},{},{})  threshold cT<=cE+2cP: {}",
        fc.ce,
        fc.cp,
        fc.ct,
        fc.kappa,
        fc.ct <= fc.ce + 2 * fc.cp
    );
    let poles = zeros_on(&|x| fc.pole_fn(x), 0.05, xmax, 4000);
    let dets = zeros_on(&|x| fc.det(x), 0.05, xmax, 4000);
    println!("  #poles(Robin)={} #zeros(det)={}", poles.len(), dets.len());
    for (i, &xm) in poles.iter().enumerate() {
        let dz = dets.get(i).map(|d| (d - xm).abs()).unwrap_or(f64::NAN);
        let (t, q, rho, ef) = fc.par(xm);
        let k = fc.kappa;
        let e = |eta: f64| ef.e(k * q.powf(eta));
        let sig = (1.0 - rho * rho) * k * t;
        let a0 = (1.0 + t) * (rho - t) + sig * (1.0 + t + t * t);
        let a1 = -rho * (1.0 + t) * (rho - t) - sig * t * t / rho;
        let comb = a0 * e(0.0) + a1 * e(1.0);
        let db = fc.delta_b(xm);
        let closed = rho.sqrt() * e(0.5) * comb / ((1.0 + rho) * db);
        // dense operators
        let n = h;
        guard(n * n * 8 * 3, "free dense");
        // travel: R from (I-T) y = b
        let mut a = vec![0.0; n * n];
        for i in 0..n {
            for j in 0..n {
                let tij = k * t * q.powi(i as i32) * rho.powi((i as i32 - j as i32).abs());
                a[i * n + j] = if i == j { 1.0 } else { 0.0 } - tij;
            }
        }
        let b: Vec<f64> = (0..n).map(|i| 1.0 / (1.0 + i as f64)).collect();
        let y = solve(a, n, b);
        let kr0: f64 = (0..n).map(|j| rho.powi(j as i32) * y[j]).sum();
        let scale = e(0.5) / kr0;
        let r: Vec<f64> = y.iter().map(|v| v * scale).collect();
        // check R ~ D w
        let mut rel_r: f64 = 0.0;
        for hh in 0..12.min(n) {
            let want = k * t * q.powi(hh as i32) * e(hh as f64 + 0.5);
            rel_r = rel_r.max((r[hh] - want).abs() / want.abs().max(1e-300));
        }
        // bulk
        let mut ab = vec![0.0; n * n];
        for i in 0..n {
            let di = if i == 0 { 0.0 } else { k * q.powi(i as i32) + if i == 1 { q } else { 0.0 } };
            for j in 0..n {
                ab[i * n + j] = if i == j { 1.0 } else { 0.0 } - di * rho.powi((i as i32 - j as i32).abs());
            }
        }
        let mut b0 = vec![0.0; n];
        b0[0] = 1.0;
        b0[1] = -rho * q;
        let beta = solve(ab, n, b0);
        // gamma vs c e(eta)
        let c = (1.0 - rho * rho) * (1.0 - q) / db;
        let mut rel_g: f64 = 0.0;
        for eta in 1..10 {
            let g: f64 = (0..n).map(|j| rho.powi((eta as i32 - j as i32).abs()) * beta[j]).sum();
            let want = c * e(eta as f64);
            rel_g = rel_g.max((g - want).abs() / want.abs().max(1e-300));
        }
        let mut pair = 0.0;
        let mut absum = 0.0;
        for hh in 0..n {
            let l: f64 = (0..n)
                .map(|eta| rho.powf((hh as f64 + 0.5 - eta as f64).abs()) * beta[eta])
                .sum();
            pair += l * r[hh];
            absum += (l * r[hh]).abs();
        }
        let rhob = -a1 / a0;
        let r1 = e(0.0) / e(1.0);
        if i < 6 || i + 2 >= poles.len() {
            println!(
                "  x_m={:.10} |x_det-x_m|={:.1e} relErr(pair)={:.1e} relErr(R)={:.1e} relErr(gamma)={:.1e} pair/sum|.|={:.4} DeltaB={:.3e} rhoB={:.4} rho={:.4} phi(kQ)={:.4} canc={:.1e}",
                xm,
                dz,
                (pair - closed).abs() / closed.abs(),
                rel_r,
                rel_g,
                pair / absum,
                db,
                rhob,
                rho,
                r1,
                ef.cancel(k / t)
            );
        }
    }
    // Delta_B zeros
    let dbz = zeros_on(&|x| fc.delta_b(x), 0.02, xmax, 4000);
    let mut mind = f64::INFINITY;
    for z in &dbz {
        for p in &poles {
            mind = mind.min((z - p).abs());
        }
    }
    println!("  DeltaB zeros in (0.02,{}): {:?}  min dist to a pole: {:.3e}", xmax, dbz.iter().map(|v| format!("{:.6}", v)).collect::<Vec<_>>(), mind);
}

// ---------- weighted Gamma ----------
fn gamma_check(ca: i32, cn: i32, h: usize, xmax: f64) {
    println!("== Gamma weighted (c_a,c_nu)=({},{})", ca, cn);
    let par = |x: f64| {
        let t = x.powi(ca);
        let q = t * t;
        let rho = x.powi(cn);
        (t, q, rho, EF::new(rho, q))
    };
    let pole = |x: f64| {
        let (t, _, _, ef) = par(x);
        ef.e(1.0 / t) - ef.e(t)
    };
    let fplus = |x: f64| {
        let (t, q, rho, _) = par(x);
        // sum_k (-t(1-rho^2))^k Q^{k(k-1)/2} [1/((Q;Q)_k(rho^2;Q)_k) + rho/((Q;Q)_{k-1}(rho^2;Q)_{k+1})]
        let mut s = 0.0;
        let mut qq = vec![1.0f64]; // (Q;Q)_k
        let mut rr = vec![1.0f64]; // (rho^2;Q)_k
        for k in 1..300 {
            qq.push(qq[k - 1] * (1.0 - q.powi(k as i32)));
            rr.push(rr[k - 1] * (1.0 - rho * rho * q.powi(k as i32 - 1)));
        }
        rr.push(rr[299] * (1.0 - rho * rho * q.powi(299)));
        for k in 0..299usize {
            let pre = (-t * (1.0 - rho * rho)).powi(k as i32) * q.powf((k * (k.max(1) - 1)) as f64 / 2.0);
            let mut br = 1.0 / (qq[k] * rr[k]);
            if k >= 1 {
                br += rho / (qq[k - 1] * rr[k + 1]);
            }
            let term = pre * br;
            s += term;
            if term.abs() < 1e-30 && k > 5 {
                break;
            }
        }
        s
    };
    let poles = zeros_on(&pole, 0.05, xmax, 4000);
    let dets = zeros_on(&fplus, 0.05, xmax, 4000);
    println!("  #poles={} #zeros(F+)={} first={:?}", poles.len(), dets.len(), poles.first());
    let dbf = |x: f64| {
        let (t, q, rho, ef) = par(x);
        let e0 = ef.e(1.0);
        let e2 = ef.e(q);
        let _ = t;
        (1.0 + rho * rho - (1.0 - rho * rho) * q) * e0 - 2.0 * rho * e2
    };
    let mut minratio = f64::INFINITY;
    let mut maxerr: f64 = 0.0;
    let mut maxerr_pi: f64 = 0.0;
    for (i, &xm) in poles.iter().enumerate() {
        let (t, q, rho, ef) = par(xm);
        let em = |m: i32| ef.e(t.powi(m));
        let e0 = em(0);
        let e1 = em(1);
        let e2 = em(2);
        let pi_closed = -rho * e1 / ((1.0 - rho * rho) * (1.0 - t)) * ((1.0 - t) * e2 - (1.0 + t - 2.0 * rho * t) * e0);
        let mut pi_sum = 0.0;
        for nn in 1..2000 {
            let v = t.powi(2 * nn - 1) * em(2 * nn - 1) * (em(2 * nn) + em(2 * nn - 2));
            pi_sum += v;
            if v.abs() < 1e-30 * pi_sum.abs() {
                break;
            }
        }
        let db = dbf(xm);
        let c = (1.0 - rho * rho) * (1.0 - q) / db;
        // dense: T_+ on h in [0,n)
        let n = h;
        let mut a = vec![0.0; n * n];
        for ii in 0..n {
            for jj in 0..n {
                let kp = rho.powi((ii as i32 - jj as i32).abs()) + rho.powi((ii + jj + 1) as i32);
                a[ii * n + jj] = if ii == jj { 1.0 } else { 0.0 } - t * q.powi(ii as i32) * kp;
            }
        }
        let b: Vec<f64> = (0..n).map(|i| 1.0 / (1.0 + i as f64)).collect();
        let y = solve(a, n, b);
        let w0: f64 = (0..n).map(|jj| (rho.powi(jj as i32) + rho.powi((jj + 1) as i32)) * y[jj]).sum();
        let scale = e1 / w0;
        let r: Vec<f64> = y.iter().map(|v| v * scale).collect();
        // gamma on Z, phi in [-M,M]
        let m = n as i32 - 1;
        let nz = (2 * m + 1) as usize;
        guard(nz * nz * 8, "gamma bulk");
        let mut ab = vec![0.0; nz * nz];
        for ii in 0..nz {
            let phi = ii as i32 - m;
            let d = if phi == 0 { q } else { q.powi(2 * phi.abs() / 2 * 1) .powf(1.0) };
            let d = if phi == 0 { q } else { q.powi(phi.abs()) };
            let _ = d;
            let dd = if phi == 0 { q } else { q.powi(phi.abs()) };
            for jj in 0..nz {
                let psi = jj as i32 - m;
                ab[ii * nz + jj] = if ii == jj { 1.0 } else { 0.0 } - dd * rho.powi((phi - psi).abs());
            }
        }
        let mut b0 = vec![0.0; nz];
        b0[m as usize] = 1.0 - q;
        let beta = solve(ab, nz, b0);
        let gam = |phi: i32| -> f64 { (0..nz).map(|jj| rho.powi((phi - (jj as i32 - m)).abs()) * beta[jj]).sum() };
        let mut pair = 0.0;
        let mut absum = 0.0;
        for hh in 0..(n - 1) {
            let v = r[hh] * (gam(hh as i32 + 1) + gam(-(hh as i32)));
            pair += v;
            absum += r[hh].abs() * (gam(hh as i32 + 1).abs() + gam(-(hh as i32)).abs());
        }
        let err = (pair - c * pi_closed).abs() / (c * pi_closed).abs();
        maxerr = maxerr.max(err);
        maxerr_pi = maxerr_pi.max((pi_sum - pi_closed).abs() / pi_closed.abs());
        minratio = minratio.min((pair / absum).abs());
        let rhob = (1.0 - t) / (1.0 + t - 2.0 * rho * t);
        if i < 3 || i + 1 == poles.len() {
            println!(
                "  x_m={:.10} |x_F+ - x_m|={:.1e} relErr(<gamma,R> vs c*Pi)={:.1e} relErr(Pi sum vs closed)={:.1e} e0/e2={:.4} rhoB={:.4} DeltaB={:.3e} same-sign ratio={:.4}",
                xm,
                dets.get(i).map(|d| (d - xm).abs()).unwrap_or(f64::NAN),
                err,
                (pi_sum - pi_closed).abs() / pi_closed.abs(),
                e0 / e2,
                rhob,
                db,
                pair / absum
            );
        }
    }
    println!("  over all {} poles: max relErr pairing {:.1e}, max relErr Pi {:.1e}, min |pair|/sum|terms| {:.4}", poles.len(), maxerr, maxerr_pi, minratio);
    let dbz = zeros_on(&dbf, 0.02, xmax, 4000);
    let mut mind = f64::INFINITY;
    for z in &dbz {
        for p in &poles {
            mind = mind.min((z - p).abs());
        }
    }
    let dmin = (1..400).map(|i| dbf(0.0025 * i as f64)).fold(f64::INFINITY, f64::min);
    println!("  DeltaB zeros in (0.02,{}): {:?} min dist to pole {:.2e}; min DeltaB on (0,1): {:.4}", xmax, dbz.iter().map(|v| format!("{:.6}", v)).collect::<Vec<_>>(), mind, dmin);
}

// ---------- Lemma H / zeros / Lemma T random tests ----------
fn lemma_tests() {
    println!("== Lemma H / Lemma zeros(c) / Lemma T random tests");
    let mut seed: u64 = 12345;
    let mut rnd = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        (seed >> 11) as f64 / (1u64 << 53) as f64
    };
    let mut worst_h: f64 = 0.0;
    let mut viol_t = 0;
    let mut tests_t = 0;
    let mut viol_c = 0;
    let mut nz = 0;
    for _ in 0..300 {
        let q = 0.2 + 0.6 * rnd();
        let a = 0.1 + 3.0 * rnd(); // rho^2 = Q^a
        let rho = q.powf(a / 2.0);
        let ef = EF::new(rho, q);
        let phi = |z: f64| ef.e(z / q) / ef.e(z);
        // Lemma H formula at random z
        for _ in 0..5 {
            let z = 0.05 + 20.0 * rnd();
            if ef.cancel(z / q) > 1e4 {
                continue;
            }
            let ez = ef.e(z);
            if ez.abs() < 1e-2 {
                continue;
            }
            let hstep = 1e-5 * z;
            let num = (phi(z + hstep) - phi(z - hstep)) / (2.0 * hstep);
            let mut s = 0.0;
            for nn in 0..200 {
                s += q.powi(nn) * (ef.e(z * q.powi(nn)) / ez).powi(2);
            }
            let form = -(1.0 - rho * rho) / rho * s;
            worst_h = worst_h.max((num - form).abs() / form.abs());
            if num > -(1.0 - rho * rho) / rho * 0.999999 {
                println!("  LemmaH bound violated? q={} rho={} z={} num={}", q, rho, z, num);
            }
        }
        // zeros of E on (0, 30)
        let zs = zeros_on(&|z| ef.e(z), 1e-3, 30.0, 6000);
        for w in zs.windows(2) {
            if ef.maxterm(w[1]) > 1e6 { continue; }
            nz += 1;
            if w[1] <= w[0] / q {
                viol_c += 1;
                println!("  zeros(c) violated q={} rho={} {} {}", q, rho, w[0], w[1]);
            }
        }
        // Lemma T
        for _ in 0..20 {
            let z1 = 0.05 + 15.0 * rnd();
            let z2 = z1 + (z1 / q - z1) * rnd();
            if ef.cancel(z1 / q) > 1e6 {
                continue;
            }
            let (e1, e2) = (ef.e(z1), ef.e(z2));
            if e1.abs() < 1e-9 || e2.abs() < 1e-9 {
                continue;
            }
            tests_t += 1;
            let (r1, r2) = (phi(z1), phi(z2));
            if r1 >= 0.0 && r1 <= r2 {
                viol_t += 1;
                println!("  LemmaT violated q={} rho={} z1={} z2={} r1={} r2={}", q, rho, z1, z2, r1, r2);
            }
        }
    }
    println!("  LemmaH formula worst rel err (num. derivative) {:.1e}; zeros(c): {} consecutive pairs, {} violations; LemmaT: {} tests, {} violations", worst_h, nz, viol_c, tests_t, viol_t);
}

// ---------- item 5: weighted growth of Gamma with S_b = {a^±, b^±, nu} ----------
type Key = (i8, i32, Vec<i32>); // s, k, coefficients of P (offset OFF)
const OFF: i32 = 20;
const LEN: usize = 41;

fn add_mono(p: &mut Vec<i32>, e: i32, c: i32) {
    let idx = (e + OFF) as usize;
    assert!(idx < LEN, "Laurent range");
    p[idx] += c;
}

fn mult(g: &Key, gen: u8) -> Key {
    let (s, k, ref p) = *g;
    let mut p2 = p.clone();
    let si = s as i32;
    match gen {
        0 => {
            // a: s t^{k+1} z + s t^k (1-t) + P
            add_mono(&mut p2, k, si);
            add_mono(&mut p2, k + 1, -si);
            (s, k + 1, p2)
        }
        1 => {
            // a^{-1}: s t^{k-1} z + s(t^k - t^{k-1}) + P
            add_mono(&mut p2, k, si);
            add_mono(&mut p2, k - 1, -si);
            (s, k - 1, p2)
        }
        2 => {
            // b: s t^{k+1} z + s t^k (t-1) + P
            add_mono(&mut p2, k + 1, si);
            add_mono(&mut p2, k, -si);
            (s, k + 1, p2)
        }
        3 => {
            // b^{-1}: s t^{k-1} z + s(t^{k-1}-t^k) + P
            add_mono(&mut p2, k - 1, si);
            add_mono(&mut p2, k, -si);
            (s, k - 1, p2)
        }
        _ => (-s, k, p2), // nu
    }
}

fn dijkstra(gens: &[(u8, i32)], rmax: i32, budget: usize) -> (Vec<u64>, HashMap<Key, i32>) {
    let mut dist: HashMap<Key, i32> = HashMap::new();
    let id: Key = (1, 0, vec![0; LEN]);
    let mut buckets: Vec<Vec<Key>> = vec![vec![]; (rmax + 1) as usize];
    dist.insert(id.clone(), 0);
    buckets[0].push(id);
    let mut counts = vec![0u64; (rmax + 1) as usize];
    for r in 0..=rmax {
        let b = std::mem::take(&mut buckets[r as usize]);
        for g in b {
            if dist[&g] != r {
                continue;
            }
            counts[r as usize] += 1;
            for &(gen, w) in gens {
                let h = mult(&g, gen);
                let nd = r + w;
                if nd > rmax {
                    continue;
                }
                let better = match dist.get(&h) {
                    Some(&d) => nd < d,
                    None => true,
                };
                if better {
                    dist.insert(h.clone(), nd);
                    buckets[nd as usize].push(h);
                    if dist.len() > budget {
                        panic!("element budget exceeded");
                    }
                }
            }
        }
    }
    (counts, dist)
}

fn series_div(num: &[i128], den: &[i128], n: usize) -> Vec<i128> {
    let mut out = vec![0i128; n];
    for i in 0..n {
        let mut s = if i < num.len() { num[i] } else { 0 };
        for j in 1..=i.min(den.len() - 1) {
            s -= den[j] * out[i - j];
        }
        assert!(den[0] == 1);
        out[i] = s;
    }
    out
}
fn polymul(a: &[i128], b: &[i128]) -> Vec<i128> {
    let mut o = vec![0; a.len() + b.len() - 1];
    for i in 0..a.len() {
        for j in 0..b.len() {
            o[i + j] += a[i] * b[j];
        }
    }
    o
}

fn sigma_h(n: usize) -> Vec<i128> {
    let a = vec![1i128, 0, -1];
    let mut num = vec![1i128];
    for _ in 0..4 {
        num = polymul(&num, &a);
    }
    num = polymul(&num, &[1, 2, -1]);
    let d1 = vec![1i128, 0, -4, 0, 1];
    let den = polymul(&polymul(&d1, &d1), &[1, -2, -1]);
    series_div(&num, &den, n)
}

// E and V of the draft/gamma for (s,k,P)
fn ev(g: &Key) -> (i64, i64) {
    let (s, k, ref p) = *g;
    // x_j = sum_{i<=j} p_i  (P = sum x_j (t^j - t^{j+1}) => coeff of t^j = x_j - x_{j-1})
    let mut x = vec![0i64; LEN];
    let mut acc = 0i64;
    for j in 0..LEN {
        acc += p[j] as i64;
        x[j] = acc;
    }
    assert!(acc == 0);
    let jj = |j: i32| (j + OFF) as usize;
    let tau = |j: i32| -> i64 {
        if 0 <= j && j < k {
            1
        } else if k <= j && j < 0 {
            -1
        } else {
            0
        }
    };
    // hull: vertices min..max containing 0, k, j and j+1 for x_j != 0
    let mut lo = 0.min(k);
    let mut hi = 0.max(k);
    for j in -OFF..OFF {
        if x[jj(j)] != 0 {
            lo = lo.min(j);
            hi = hi.max(j + 1);
        }
    }
    let mut e = 0i64;
    for j in lo..hi {
        let v = x[jj(j)];
        e += if v == 0 { 2 } else { v.abs() };
    }
    let phi = |j: i32| -> i64 {
        let v = x[jj(j)] + tau(j);
        assert!(v % 2 == 0);
        v / 2
    };
    let mut vv = 0i64;
    for v in (-OFF + 1)..OFF {
        let c = phi(v) - phi(v - 1) - if v == 0 { 1 } else { 0 };
        let m = if v == k && s == 1 { 1 } else { 0 };
        vv += (c + m).abs();
    }
    (e, vv)
}

fn item5(ca: i32, cn: i32, rmax: i32) {
    let gens = [(0u8, ca), (1, ca), (2, ca), (3, ca), (4, cn)];
    let (counts, _) = dijkstra(&gens, rmax, 1_500_000);
    let n = (rmax + 1) as usize;
    let sh = sigma_h(n);
    let mut pred = vec![0i128; n];
    for i in 0..n {
        let ii = i * ca as usize;
        if ii < n {
            pred[ii] += sh[i];
            if ii + cn as usize <= n - 1 {
                pred[ii + cn as usize] += sh[i];
            }
        }
    }
    let mism: Vec<usize> = (0..n).filter(|&i| pred[i] != counts[i] as i128).collect();
    println!(
        "== item 5 (c_a,c_nu)=({},{}) radius {}: BFS total {} ; mismatches vs (1+x^cnu)sigma_H(x^ca): {:?}; last coeffs bfs {:?} pred {:?}",
        ca,
        cn,
        rmax,
        counts.iter().sum::<u64>(),
        mism,
        &counts[n.saturating_sub(3)..],
        &pred[n.saturating_sub(3)..]
    );
}

fn wmetric(ca: i32, cn: i32, rmax: i32) {
    let gens = [(0u8, ca), (1, ca), (4, cn)];
    let (counts, dist) = dijkstra(&gens, rmax, 1_500_000);
    let mut bad = 0;
    for (g, &d) in &dist {
        let (e, v) = ev(g);
        if (ca as i64) * e + (cn as i64) * v != d as i64 {
            bad += 1;
        }
    }
    println!("== weighted metric (c_a,c_nu)=({},{}) radius {}: {} elements, {} mismatches with c_a E + c_nu V", ca, cn, rmax, counts.iter().sum::<u64>(), bad);
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let part = args.get(1).map(|s| s.as_str()).unwrap_or("all");
    if part == "lem" || part == "all" {
        lemma_tests();
    }
    if part == "free" || part == "all" {
        let cases = [
            (1, 0, 1, 1.0),
            (1, 0, 1, 2.0),
            (1, 1, 2, 2.0),
            (1, 1, 3, 1.0),
            (1, 1, 3, 2.0),
            (2, 0, 2, 1.0),
            (2, 1, 3, 3.0),
            (1, 2, 3, 1.0),
            (1, 2, 5, 2.0),
            (1, 0, 2, 2.0),
            (2, 0, 3, 2.0),
        ];
        for &(ce, cp, ct, k) in &cases {
            free_check(&Free { ce, cp, ct, kappa: k }, 400, 0.93);
        }
    }
    if part == "gamma" || part == "all" {
        for &(ca, cn) in &[(1, 1), (1, 2), (2, 1), (1, 3), (3, 1), (2, 3), (3, 2), (2, 5)] {
            gamma_check(ca, cn, 300, 0.92);
        }
    }
    if part == "signs" { term_signs(1,2,0.9140440649); term_signs(1,3,0.9092048962); term_signs(1,1,0.5646804174); }
    if part == "item5" || part == "all" {
        let sh = sigma_h(12);
        println!("sigma_H coeffs: {:?}", sh);
        item5(1, 1, 13);
        item5(1, 2, 13);
        item5(2, 1, 22);
        item5(2, 3, 22);
        item5(3, 2, 30);
        wmetric(2, 5, 30);
        wmetric(1, 1, 16);
        wmetric(3, 1, 30);
    }
}

#[allow(dead_code)]
pub fn term_signs(ca: i32, cn: i32, xm: f64) {
    let t = xm.powi(ca);
    let q = t * t;
    let rho = xm.powi(cn);
    let ef = EF::new(rho, q);
    let em = |m: i32| ef.e(t.powi(m));
    let mut pos = 0.0;
    let mut neg = 0.0;
    let mut s = String::new();
    for n in 1..40 {
        for &m in &[2 * n, 2 * n - 2] {
            let v = t.powi(2 * n - 1) * em(2 * n - 1) * em(m);
            if v > 0.0 { pos += v } else { neg += v }
            if n <= 4 { s += &format!("{:+.3e} ", v); }
        }
    }
    println!("  closed-form terms ({},{}) x={:.10}: first {} | sum+={:.4e} sum-={:.4e}; e_m signs m=-2..6: {:?}", ca, cn, xm, s, pos, neg,
        (-2..7).map(|m| em(m).signum() as i32).collect::<Vec<_>>());
}
