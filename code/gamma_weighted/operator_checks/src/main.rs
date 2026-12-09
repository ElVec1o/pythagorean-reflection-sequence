// Step 4 independent check of T2 SCOUT (Theorem W, free-family sign condition).
// Fresh code. Dense checks build the operators from the definitions in gamma.tex / SCOUT 1.2;
// the 100-pole check uses the tridiagonal inverse L = K^{-1} (itself verified against dense K).
use std::env;

// ---------- dense linear algebra ----------
fn det(mut a: Vec<f64>, n: usize) -> f64 {
    let mut d = 1.0;
    for c in 0..n {
        let mut p = c; let mut m = a[c*n+c].abs();
        for r in c+1..n { let v = a[r*n+c].abs(); if v > m { m = v; p = r; } }
        if m == 0.0 { return 0.0; }
        if p != c { for k in 0..n { a.swap(c*n+k, p*n+k); } d = -d; }
        let piv = a[c*n+c]; d *= piv;
        for r in c+1..n {
            let f = a[r*n+c]/piv;
            if f != 0.0 { for k in c..n { a[r*n+k] -= f*a[c*n+k]; } }
        }
    }
    d
}
fn solve(mut a: Vec<f64>, mut b: Vec<f64>, n: usize) -> Vec<f64> {
    for c in 0..n {
        let mut p = c; let mut m = a[c*n+c].abs();
        for r in c+1..n { let v = a[r*n+c].abs(); if v > m { m = v; p = r; } }
        if p != c { for k in 0..n { a.swap(c*n+k, p*n+k); } b.swap(c, p); }
        let piv = a[c*n+c];
        for r in c+1..n {
            let f = a[r*n+c]/piv;
            if f != 0.0 { for k in c..n { a[r*n+k] -= f*a[c*n+k]; } b[r] -= f*b[c]; }
        }
    }
    for c in (0..n).rev() {
        let mut s = b[c];
        for k in c+1..n { s -= a[c*n+k]*b[k]; }
        b[c] = s/a[c*n+c];
    }
    b
}
fn matvec(a: &[f64], x: &[f64], n: usize) -> Vec<f64> {
    (0..n).map(|i| (0..n).map(|j| a[i*n+j]*x[j]).sum()).collect()
}
// null vector of I - T by shifted inverse iteration
fn null_vec(t: &[f64], n: usize) -> Vec<f64> {
    let mut a = vec![0.0; n*n];
    for i in 0..n { for j in 0..n { a[i*n+j] = -t[i*n+j]; } a[i*n+i] += 1.0 + 1e-9; }
    let mut y: Vec<f64> = (0..n).map(|i| 1.0 + 0.37*((i as f64)*1.3).sin()).collect();
    for _ in 0..4 {
        y = solve(a.clone(), y, n);
        let nm = y.iter().fold(0.0f64, |m, v| m.max(v.abs()));
        for v in y.iter_mut() { *v /= nm; }
    }
    y
}
fn bisect<F: Fn(f64) -> f64>(f: &F, mut lo: f64, mut hi: f64) -> f64 {
    let flo = f(lo).signum();
    for _ in 0..60 { let m = 0.5*(lo+hi); if f(m).signum() == flo { lo = m } else { hi = m } }
    0.5*(lo+hi)
}

// ---------- Hahn-Exton-type E series: E(z)= z^alpha sum a_n z^n, Q^alpha = rho ----------
fn e_series(z: f64, rho: f64, q: f64) -> f64 {
    let alpha = rho.ln()/q.ln();
    let r2 = rho*rho;
    let mut a = 1.0f64; let mut s = 1.0f64; let mut zn = 1.0f64; let mut qn = 1.0f64;
    for n in 1..200000 {
        qn *= q; zn *= z;
        a *= -(1.0-r2)*qn/((1.0-qn)*(1.0-r2*qn));
        let term = a*zn; s += term;
        if n > 10 && term.abs() < 1e-19 { break; }
    }
    z.powf(alpha)*s
}

// ---------- Part A: weighted Gamma, dense, full line [1-M, M] ----------
struct W { rho: f64, t: f64, q: f64, mu: f64 } // mu=1-rho^2
fn wparams(x: f64, ca: f64, cn: f64) -> W { let rho = x.powf(cn); let t = x.powf(ca); W { rho, t, q: t*t, mu: 1.0-rho*rho } }
fn msize(x: f64, ca: f64) -> usize { (13.8/(ca*(-x.ln()))).ceil() as usize + 4 }
fn build_t(x: f64, ca: f64, cn: f64) -> (Vec<f64>, usize, usize) {
    let w = wparams(x, ca, cn); let m = msize(x, ca); let n = 2*m;
    let mut t = vec![0.0; n*n];
    for i in 0..n {
        let phi = 1 - m as i64 + i as i64;
        let d = w.t.powi((2*phi-1).abs() as i32);
        for j in 0..n { t[i*n+j] = d * w.rho.powi((i as i64 - j as i64).abs() as i32); }
    }
    (t, n, m)
}
fn fdet(x: f64, ca: f64, cn: f64) -> f64 {
    let (t, n, _) = build_t(x, ca, cn);
    let mut a = vec![0.0; n*n];
    for i in 0..n { for j in 0..n { a[i*n+j] = -t[i*n+j]; } a[i*n+i] += 1.0; }
    det(a, n)
}
fn part_a(ca: f64, cn: f64, xmax: f64) {
    println!("== Part A dense weighted Gamma (c_a,c_nu)=({},{}) ==", ca, cn);
    let mut roots = vec![];
    let f = |x: f64| fdet(x, ca, cn);
    let mut x = 0.05; let mut fx = f(x);
    while x < xmax {
        let x2 = x + 0.004; let f2 = f(x2);
        if fx.signum() != f2.signum() { roots.push(bisect(&f, x, x2)); }
        x = x2; fx = f2;
    }
    for &xr in roots.iter() {
        let (t, n, m) = build_t(xr, ca, cn);
        let w = wparams(xr, ca, cn);
        let r = null_vec(&t, n);
        let tr = matvec(&t, &r, n);
        let res: f64 = r.iter().zip(&tr).map(|(a,b)| (a-b).abs()).fold(0.0, f64::max);
        let asym: f64 = (0..n).map(|i| (r[i]-r[n-1-i]).abs()).fold(0.0, f64::max);
        let asym_anti: f64 = (0..n).map(|i| (r[i]+r[n-1-i]).abs()).fold(0.0, f64::max);
        let parity = if asym < 1e-5 { "EVEN" } else if asym_anti < 1e-5 { "ODD" } else { "?" };
        // bulk: beta=(1-Q)(I-D_B K)^{-1} delta_0 on same range; phi=0 is index m-1
        let mut a = vec![0.0; n*n];
        for i in 0..n {
            let phi = 1 - m as i64 + i as i64;
            let db = if phi == 0 { w.q } else { w.q.powi(phi.abs() as i32) };
            for j in 0..n { a[i*n+j] = -db * w.rho.powi((i as i64 - j as i64).abs() as i32); }
            a[i*n+i] += 1.0;
        }
        let mut b = vec![0.0; n]; b[m-1] = 1.0;
        let beta: Vec<f64> = solve(a, b, n).iter().map(|v| v*(1.0-w.q)).collect();
        let gamma: Vec<f64> = (0..n).map(|i| (0..n).map(|j| w.rho.powi((i as i64-j as i64).abs() as i32)*beta[j]).sum()).collect();
        let wv: Vec<f64> = (0..n).map(|i| (0..n).map(|j| w.rho.powi((i as i64-j as i64).abs() as i32)*r[j]).sum()).collect();
        let gr: f64 = (0..n).map(|i| gamma[i]*r[i]).sum();
        let sgr: f64 = (1..n).map(|i| gamma[i-1]*r[i]).sum();
        let br = gr + sgr;
        let absum: f64 = (0..n).map(|i| (gamma[i]*r[i]).abs()).sum();
        let g0 = gamma[m-1]; let g1 = gamma[m];
        let w1 = wv[m]; // phi=1
        let c0 = w.mu*(1.0-w.t);
        let form = -(w.rho*w1/c0)*((1.0-w.t)*g1 - (1.0+w.t-2.0*w.rho*w.t)*g0);
        let rb = (1.0-w.t)/(1.0+w.t-2.0*w.rho*w.t);
        let rr = g0/g1;
        let rdr: f64 = (0..n).map(|i| { let phi = 1 - m as i64 + i as i64; r[i]*r[i]/w.t.powi((2*phi-1).abs() as i32) }).sum();
        println!("x={:.12} {} res={:.1e} <b,R>={:.3e} <g,R>={:.6e} formula={:.6e} reldiff={:.1e} |<g,R>|/sum|gR|={:.4} r=g0/g1={:.6} rho_B={:.6} lead={:.4e}",
            xr, parity, res, br, gr, form, ((gr-form)/gr).abs(), gr.abs()/absum, rr, rb, br*br/rdr);
    }
}

// ---------- Part B: tridiagonal, P-invariant half line, up to NP poles ----------
fn count(e: f64, ca: f64, cn: f64) -> usize {
    let rho = (-cn*e).exp(); let t = (-ca*e).exp(); let q = t*t; let mu = -(-2.0*cn*e).exp_m1();
    let n = ((23.0/(ca*e)).ceil() as usize).min(4_000_000);
    let r2 = rho*rho; let mut dh = t; let mut cnt = 0usize;
    let mut piv = 1.0 + r2 - rho - mu*dh; if piv < 0.0 { cnt += 1; }
    for _ in 1..=n {
        dh *= q;
        let m = 1.0 + r2 - mu*dh;
        piv = m - r2/piv; if piv == 0.0 { piv = 1e-300; }
        if piv < 0.0 { cnt += 1; }
    }
    cnt
}
struct Pole { eps: f64, rr: f64, rb: f64, rel: f64, form_rel: f64, lead: f64, resid: f64, r_in_01: bool }
fn pole_data(e: f64, ca: f64, cn: f64) -> Pole {
    let rho = (-cn*e).exp(); let t = (-ca*e).exp(); let q = t*t; let mu = -(-2.0*cn*e).exp_m1();
    let one_t = -(-ca*e).exp_m1(); let one_rho = -(-cn*e).exp_m1();
    let n = ((23.0/(ca*e)).ceil() as usize).min(4_000_000);
    let r2 = rho*rho;
    // D_h = t^{2h+1}
    let mut dg = vec![0.0; n+2]; dg[0] = t; for h in 1..n+2 { dg[h] = dg[h-1]*q; }
    let mut w = vec![0.0; n+2]; w[n] = 1.0;
    for h in (1..=n).rev() { w[h-1] = ((1.0+r2-mu*dg[h])*w[h] - rho*w[h+1])/rho; }
    let resid = ((1.0+r2-rho-mu*dg[0])*w[0] - rho*w[1]).abs()/ (w[0].abs()+w[1].abs());
    // gamma: minimal solution of rows h>=1 with D_B(h)=Q^h
    let mut m = vec![0.0; n+2]; m[n] = 1.0; let mut qh = vec![0.0; n+2]; qh[0] = 1.0; for h in 1..n+2 { qh[h] = qh[h-1]*q; }
    for h in (1..=n).rev() { m[h-1] = ((1.0+r2-mu*qh[h])*m[h] - rho*m[h+1])/rho; }
    let row0 = (1.0+r2-mu*q)*m[0] - 2.0*rho*m[1];
    let c = mu*(1.0-q)/row0;
    let gam: Vec<f64> = m.iter().map(|v| v*c).collect();
    // pairing
    let mut gr = 0.0; let mut ab = 0.0; let mut rdr = 0.0;
    for h in 0..=n {
        let rtv = dg[h]*w[h];
        let tm = (gam[h+1]+gam[h])*rtv; gr += tm; ab += tm.abs(); rdr += dg[h]*w[h]*w[h];
    }
    rdr *= 2.0;
    let c0 = mu*one_t;
    let form = -(rho*w[0]/c0)*(one_t*gam[1] - (one_t + 2.0*t*one_rho)*gam[0]);
    let rb = one_t/(one_t + 2.0*t*one_rho);
    let rr = gam[0]/gam[1];
    Pole { eps: e, rr, rb, rel: gr.abs()/ab, form_rel: ((gr-form)/gr).abs(), lead: 4.0*gr*gr/rdr, resid, r_in_01: rr >= 0.0 && rr <= 1.0 }
}
fn part_b(ca: f64, cn: f64, np: usize) {
    println!("== Part B tridiagonal, (c_a,c_nu)=({},{}), {} poles ==", ca, cn, np);
    let mut prev = 2.0f64; let mut min_rel = f64::MAX; let mut max_form = 0.0f64; let mut nin = 0; let mut max_resid = 0.0f64;
    let mut min_gap = f64::MAX; let mut rmin = f64::MAX; let mut rmax = f64::MIN;
    for k in 1..=np {
        let mut hi = prev; while count(hi, ca, cn) >= k { hi *= 1.5; }
        let mut lo = hi/1.5; while count(lo, ca, cn) < k { lo /= 1.5; }
        // count(lo)>=k, count(hi)<k ; pole between
        for _ in 0..80 { let mid = (lo*hi).sqrt(); if count(mid, ca, cn) >= k { lo = mid } else { hi = mid } if hi/lo - 1.0 < 1e-14 { break; } }
        let e = (lo*hi).sqrt(); prev = e;
        let p = pole_data(e, ca, cn);
        let x = (-e).exp();
        min_rel = min_rel.min(p.rel); max_form = max_form.max(p.form_rel); max_resid = max_resid.max(p.resid);
        if p.r_in_01 { nin += 1; }
        // distance of r from [0,1]
        let gap = if p.rr > 1.0 { p.rr - 1.0 } else if p.rr < 0.0 { -p.rr } else { 0.0 };
        min_gap = min_gap.min(gap/(1.0+p.rr.abs())); rmin = rmin.min(p.rr); rmax = rmax.max(p.rr);
        if k <= 4 || k % 20 == 0 || k == np {
            println!("n={:3} x={:.12} 1-x={:.3e} r={:.6} rho_B={:.6} |<g,R>|/sum|gR|={:.4e} formula_reldiff={:.1e} lead={:.4e} bdryresid={:.1e}",
                k, x, 1.0-x, p.rr, p.rb, p.rel, p.form_rel, p.lead, p.resid);
        }
    }
    println!("SUMMARY poles={} min|<g,R>|/sum|gR|={:.4e} max formula reldiff={:.1e} #r in [0,1]={} min dist(r,[0,1])/(1+|r|)={:.3e} r range [{:.4},{:.4}] max bdry resid={:.1e}",
        np, min_rel, max_form, nin, min_gap, rmin, rmax, max_resid);
}

// ---------- Part D: operator vs closed forms: cone determinant and the order ----------
fn cone_check(ca: f64, cn: f64, x: f64) {
    let w = wparams(x, ca, cn);
    let n = ((13.8/(ca*(-x.ln()))).ceil() as usize + 4).min(400);
    let mut worst = 0.0f64; let mut worst_wrong = f64::MAX;
    for &lam in &[0.5f64, 1.0, 2.0] {
        let mut a = vec![0.0; n*n];
        for i in 0..n { let d = w.t * w.q.powi(i as i32);
            for j in 0..n { a[i*n+j] = -lam*d*w.rho.powi((i as i64-j as i64).abs() as i32); } a[i*n+i] += 1.0; }
        let dd = det(a, n);
        let ser = |r2: f64| { // sum (-lam mu t)^k Q^{k(k-1)/2}/((Q;Q)_k (r2;Q)_k)
            let mut s = 1.0; let mut term = 1.0; let mut qk = 1.0;
            for k in 1..2000 { let qkm = qk; qk *= w.q; // Q^k
                term *= -lam*w.mu*w.t*qkm/((1.0-qk)*(1.0-r2*qkm)); s += term; if term.abs() < 1e-20 { break; } }
            s };
        let s_ok = ser(w.rho*w.rho);
        worst = worst.max((dd-s_ok).abs()/dd.abs().max(1e-30));
        // wrong orders: replace rho^2 in (rho^2;Q)_k by Q^{nu'} for nu' = ca/cn, nu+1
        let nu = cn/ca; let alt = [w.q.powf(ca/cn), w.q.powf(nu+1.0), w.q.powf(nu-1.0)];
        for a2 in alt { if (a2 - w.rho*w.rho).abs() > 1e-12 { worst_wrong = worst_wrong.min((dd-ser(a2)).abs()/dd.abs().max(1e-30)); } }
    }
    println!("cone det (c_a,c_nu)=({},{}) x={}: max rel err vs (rho^2;Q)_k series = {:.1e} ; best wrong-order err = {:.1e} (order nu-1 = {})", ca, cn, x, worst, worst_wrong, cn/ca-1.0);
}
fn order_check(ca: f64, cn: f64, xmax: f64) {
    let f = |x: f64| fdet(x, ca, cn);
    let mut roots = vec![]; let mut x = 0.05; let mut fx = f(x);
    while x < xmax { let x2 = x+0.004; let f2 = f(x2); if fx.signum() != f2.signum() { roots.push(bisect(&f, x, x2)); } x = x2; fx = f2; }
    for &xr in &roots {
        let w = wparams(xr, ca, cn);
        let nu = cn/ca;
        // pole condition with claimed order: E(1/t) = E(t) (even roots); odd roots: E(1/t) = -E(t)
        let g = |rho: f64| { let a = e_series(1.0/w.t, rho, w.q); let b = e_series(w.t, rho, w.q); ((a-b).abs()/(a.abs()+b.abs()), (a+b).abs()/(a.abs()+b.abs())) };
        let (ge, go) = g(w.rho);
        let wr = [ ("nu'=ca/cn", w.q.powf(0.5*ca/cn)), ("nu+1", w.q.powf(0.5*(nu+1.0))), ("nu-1(only if>0)", w.q.powf(0.5*(nu-1.0).abs().max(1e-9))) ];
        let mut s = String::new();
        for (nm, rh) in wr { let (e2, o2) = g(rh); s += &format!(" [{} even {:.1e} odd {:.1e}]", nm, e2, o2); }
        println!("order check (c_a,c_nu)=({},{}) dense root x={:.10}: claimed nu={} : |E(1/t)-E(t)|rel={:.1e} |E(1/t)+E(t)|rel={:.1e};{}", ca, cn, xr, nu, ge, go, s);
    }
}
fn lk_check() {
    let rho = 0.6f64; let n = 30usize;
    let mut worst = 0.0f64;
    for i in 0..n-1 { for j in 0..n-1 {
        let mut s = 0.0;
        for k in 0..n { let li = if k == i { 1.0 + rho*rho - if i == 0 { rho*rho } else { 0.0 } } else if (k as i64 - i as i64).abs() == 1 { -rho } else { 0.0 };
            s += li/(1.0-rho*rho) * rho.powi((k as i64 - j as i64).abs() as i32); }
        worst = worst.max((s - if i == j {1.0} else {0.0}).abs());
    } }
    println!("L*K = I check (half line, rho=0.6, n=30, excluding last row/col): max err {:.1e}", worst);
}

// ---------- Part F: free family (SCOUT 1.2 Green chain, section 3.3) ----------
fn free_check(ce: f64, cp: f64, ct: f64, kappa: f64, xmax: f64) {
    let thr = ct <= ce + 2.0*cp;
    let nc = ce + cp;
    let build = |x: f64| -> (Vec<f64>, usize, f64, f64, f64) {
        let rho = x.powf(ct-cp); let t = x.powf(nc); let q = t*t;
        let n = (13.8/(nc*(-x.ln()))).ceil() as usize + 4;
        let mut tm = vec![0.0; n*n];
        for h in 0..n { let d = kappa*t*q.powi(h as i32); for j in 0..n { tm[h*n+j] = d*rho.powi((h as i64-j as i64).abs() as i32); } }
        (tm, n, rho, t, q)
    };
    let f = |x: f64| { let (tm, n, _, _, _) = build(x); let mut a = vec![0.0; n*n]; for i in 0..n { for j in 0..n { a[i*n+j] = -tm[i*n+j]; } a[i*n+i] += 1.0; } det(a, n) };
    let mut roots = vec![]; let mut x = 0.03; let mut fx = f(x);
    while x < xmax { let x2 = x+0.004; let f2 = f(x2); if fx.signum() != f2.signum() { roots.push(bisect(&f, x, x2)); } x = x2; fx = f2; }
    let mut nsimple = 0; let mut minrel = f64::MAX; let mut maxform = 0.0f64; let mut maxcr = 0.0f64; let mut a0neg = 0; let mut a1pos = 0;
    let mut idbad = 0.0f64;
    for &xr in &roots {
        let (tm, n, rho, t, q) = build(xr);
        let r0 = null_vec(&tm, n);
        // bulk
        let nb = n;
        let mut a = vec![0.0; nb*nb]; let mut rhs = vec![0.0; nb];
        for i in 0..nb { let eta = (i+1) as f64; let db = kappa*q.powf(eta) + if i == 0 { q } else { 0.0 };
            for j in 0..nb { a[i*nb+j] = -db*rho.powi((i as i64-j as i64).abs() as i32); } a[i*nb+i] += 1.0;
            rhs[i] = kappa*q.powf(eta)*rho.powf(eta); }
        let v = solve(a, rhs, nb);
        let mut l = vec![0.0; n];
        for h in 0..n { let mut s = rho.powf(h as f64 + 0.5); // eta=0 virtual end, beta_0=1
            for i in 0..nb { s += v[i]*rho.powf(((i+1) as f64 - h as f64 - 0.5).abs()); } l[h] = s; }
        // R = D w, w = K R0 ; rescale so w_0 = E(kappa t)
        let wv: Vec<f64> = (0..n).map(|i| (0..n).map(|j| rho.powi((i as i64-j as i64).abs() as i32)*r0[j]).sum()).collect();
        let ehalf = e_series(kappa*t, rho, q);
        let sc = ehalf/wv[0];
        let r: Vec<f64> = r0.iter().map(|v| v*sc).collect();
        let pd: f64 = (0..n).map(|h| l[h]*r[h]).sum();
        let ab: f64 = (0..n).map(|h| (l[h]*r[h]).abs()).sum();
        let e0 = e_series(kappa, rho, q); let e1 = e_series(kappa*q, rho, q);
        let sig = (1.0-rho*rho)*kappa*t;
        let a0 = (1.0+t)*(rho-t) + sig*(1.0+t+t*t);
        let a1 = -rho*(1.0+t)*(rho-t) - sig*t*t/rho;
        let dbv = e0 - (rho + (1.0-rho*rho)*q/rho)*e1;
        let formula = rho.sqrt()*ehalf*(a0*e0+a1*e1)/((1.0+rho)*dbv);
        let rb = -a1/a0; let phi_zb = e0/e1;
        let simple = rb >= 0.0 && rb <= rho;
        if simple { nsimple += 1; }
        if a0 <= 0.0 { a0neg += 1; } if -a1 <= 0.0 { a1pos += 1; }
        idbad = idbad.max(((-a1 - rho*a0) - (sig/rho)*(t*t - rho*rho*(1.0+t+t*t))).abs());
        minrel = minrel.min(pd.abs()/ab); maxform = maxform.max(((pd-formula)/pd).abs());
        maxcr = maxcr.max((phi_zb - rb).abs().min(1e9)*0.0);
        println!("   x={:.8} rho={:.5} t={:.5} <l,R>={:.5e} formula={:.5e} reldiff={:.1e} |<l,R>|/sum|lR|={:.4} rho_B={:.5} phi(z_B)=e0/e1={:.5} simple(0<=rho_B<=rho)={}", xr, rho, t, pd, formula, ((pd-formula)/pd).abs(), pd.abs()/ab, rb, phi_zb, simple);
    }
    println!("FREE (ce,cp,ct)=({},{},{}) kappa={} threshold c_t<=c_e+2c_p: {} | poles={} simple-criterion holds at {} | min|<l,R>|/sum|lR|={:.3e} | max formula reldiff={:.1e} | a0<=0 at {} | -a1<=0 at {} | identity -a1-rho a0 max err {:.1e}",
        ce, cp, ct, kappa, thr, roots.len(), nsimple, minrel, maxform, a0neg, a1pos, idbad);
    let _ = maxcr;
}

fn main() {
    let a: Vec<String> = env::args().collect();
    let p = |i: usize| a[i].parse::<f64>().unwrap();
    match a[1].as_str() {
        "A" => part_a(p(2), p(3), p(4)),
        "B" => part_b(p(2), p(3), p(4) as usize),
        "C" => { lk_check(); cone_check(p(2), p(3), p(4)); }
        "D" => order_check(p(2), p(3), p(4)),
        "F" => free_check(p(2), p(3), p(4), p(5), p(6)),
        _ => {}
    }
}
