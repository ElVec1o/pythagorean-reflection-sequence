// STEP 2: brute-force enumeration of free-chain configurations (SCOUT def 1.2),
// written from the definition, vs two transfer-matrix (DP) series:
//  (D) direct-cost DP: same local costs as the brute force, but summed by DP
//  (F) factored DP: weights d_T, d_B, G=rho^|eta-eta'| of def 1.2 (needs c_t>=c_p)
use std::time::Instant;

#[derive(Clone, Copy)]
struct P { ce: i64, cp: i64, ct: i64, kap: u128 }

// site cost, equal parity m,m' (m or m' may be 0 = outer end): min over pass count p
fn site(p: &P, m: i64, mm: i64) -> i64 {
    assert!((m - mm) % 2 == 0);
    let mut best = i64::MAX;
    let top = m.min(mm);
    let mut q = m % 2; // p = m (mod 2)
    while q <= top {
        let c = p.cp * q + p.ct * ((m + mm - 2 * q) / 2);
        if c < best { best = c; }
        q += 2;
    }
    best
}
// marker site: one unpaired crossing; exactly one of m,mm odd. min over removing one crossing.
fn marker(p: &P, m: i64, mm: i64) -> i64 {
    assert!((m - mm).rem_euclid(2) == 1);
    let mut best = i64::MAX;
    if mm >= 1 { best = best.min(site(p, m, mm - 1)); }
    if m >= 1 { best = best.min(site(p, m - 1, mm)); }
    best
}
fn lab(p: &P, m: i64, outermost: bool) -> u128 { p.kap + if m == 2 && !outermost { 1 } else { 0 } }

// ---------------- brute force ----------------
struct Br { p: P, n: i64, out: Vec<u128> }
impl Br {
    fn rec(&mut self, e: i64, mult: u128) { if e <= self.n { self.out[e as usize] += mult; } }
    fn left(&mut self, prev: i64, e: i64, mult: u128, sector: u8) {
        // stop
        if sector == 1 {
            let mut a = 1;
            loop {
                let e2 = e + marker(&self.p, prev, a) + self.p.ce * a;
                if e2 > self.n && a > 2 * self.n { break; }
                if self.p.ce * a > self.n { break; }
                if e2 <= self.n { let k = self.p.kap; self.travel(a, e2, mult * k); }
                a += 2;
            }
        } else { self.right0(prev, e, mult); }
        let mut m = 2;
        while self.p.ce * m <= self.n {
            let s = if prev == 0 { site(&self.p, 0, m) } else { site(&self.p, prev, m) };
            let e2 = e + self.p.ce * m + s;
            if e2 <= self.n { let l = lab(&self.p, m, prev == 0); self.left(m, e2, mult * l, sector); }
            m += 2;
        }
    }
    fn travel(&mut self, prev: i64, e: i64, mult: u128) {
        // finish: right extension
        // empty
        self.rec(e + marker(&self.p, prev, 0), mult);
        let mut m = 2;
        while self.p.ce * m <= self.n {
            let e1 = e + marker(&self.p, prev, m) + self.p.ce * m;
            if e1 <= self.n {
                let k = self.p.kap;
                self.rec(e1 + site(&self.p, m, 0), mult * k);
                let l = lab(&self.p, m, false);
                self.right_more(m, e1, mult * l);
            }
            m += 2;
        }
        // extend travel
        let mut a = 1;
        while self.p.ce * a <= self.n {
            let e2 = e + site(&self.p, prev, a) + self.p.ce * a;
            if e2 <= self.n { let k = self.p.kap; self.travel(a, e2, mult * k); }
            a += 2;
        }
    }
    fn right_more(&mut self, prev: i64, e: i64, mult: u128) {
        let mut m = 2;
        while self.p.ce * m <= self.n {
            let e1 = e + site(&self.p, prev, m) + self.p.ce * m;
            if e1 <= self.n {
                let k = self.p.kap;
                self.rec(e1 + site(&self.p, m, 0), mult * k);
                let l = lab(&self.p, m, false);
                self.right_more(m, e1, mult * l);
            }
            m += 2;
        }
    }
    fn right0(&mut self, prev: i64, e: i64, mult: u128) {
        self.rec(e + site(&self.p, prev, 0), mult);
        let mut m = 2;
        while self.p.ce * m <= self.n {
            let e1 = e + site(&self.p, prev, m) + self.p.ce * m;
            if e1 <= self.n {
                let k = self.p.kap;
                self.rec(e1 + site(&self.p, m, 0), mult * k);
                let l = lab(&self.p, m, false);
                self.right_more(m, e1, mult * l);
            }
            m += 2;
        }
    }
}
fn brute(p: &P, n: i64) -> (Vec<u128>, Vec<u128>) {
    let mut b0 = Br { p: *p, n, out: vec![0; n as usize + 1] };
    b0.left(0, 0, 1, 0);
    let mut b1 = Br { p: *p, n, out: vec![0; n as usize + 1] };
    b1.left(0, 0, 1, 1);
    (b0.out, b1.out)
}

// ---------------- DP over series in y = x^(1/2), degree D ----------------
type S = Vec<i128>;
struct Mdl { edge: Box<dyn Fn(i64) -> i64>, site: Box<dyn Fn(i64, i64) -> i64>, mark: Box<dyn Fn(i64, i64) -> i64> }
fn sh(a: &S, k: i64, c: i128, d: usize) -> S { // c * y^k * a, truncated
    let mut r = vec![0i128; d + 1];
    if k < 0 { panic!("neg shift"); }
    for i in 0..=d { let j = i as i64 + k; if j as usize <= d && a[i] != 0 { r[j as usize] += c * a[i]; } }
    r
}
fn add(a: &mut S, b: &S) { for i in 0..a.len() { a[i] += b[i]; } }
fn dp(p: &P, m: &Mdl, d: usize) -> (S, S) {
    let maxm = (d as i64) / 2 + 2; // generous
    let ev: Vec<i64> = (2..=maxm).filter(|x| x % 2 == 0).collect();
    let od: Vec<i64> = (1..=maxm).filter(|x| x % 2 == 1).collect();
    let k = p.kap as i128;
    let one = { let mut v = vec![0i128; d + 1]; v[0] = 1; v };
    let zero = vec![0i128; d + 1];
    let lb = |mm: i64| -> i128 { k + if mm == 2 { 1 } else { 0 } };
    let sc = |x: i64| -> i64 { x };
    let _ = sc;
    let inb = |x: i64| -> bool { x >= 0 && (x as usize) <= d };
    // left: L[m] for even m>=2
    let mut lstart: Vec<S> = vec![];
    for &mm in &ev { let e = (m.edge)(mm) + (m.site)(0, mm); lstart.push(if inb(e) { sh(&one, e, k, d) } else { zero.clone() }); }
    let mut l = lstart.clone();
    for _ in 0..=d {
        let mut nl = lstart.clone();
        for (j, &m2) in ev.iter().enumerate() {
            for (i, &m1) in ev.iter().enumerate() {
                let e = (m.edge)(m2) + (m.site)(m1, m2);
                if !inb(e) { continue; }
                let t = sh(&l[i], e, lb(m2), d);
                add(&mut nl[j], &t);
            }
        }
        l = nl;
    }
    // Lall: index 0 -> empty, then ev
    let mut lall: Vec<(i64, S)> = vec![(0, one.clone())];
    for (i, &mm) in ev.iter().enumerate() { lall.push((mm, l[i].clone())); }
    // right: R[m] = series of right ext whose innermost edge is m (including all edge weights and end)
    let mut rlast: Vec<S> = vec![];
    for &mm in &ev { let e = (m.edge)(mm) + (m.site)(mm, 0); rlast.push(if inb(e) { sh(&one, e, k, d) } else { zero.clone() }); }
    let mut r = rlast.clone();
    for _ in 0..=d {
        let mut nr = rlast.clone();
        for (i, &m1) in ev.iter().enumerate() {
            for (j, &m2) in ev.iter().enumerate() {
                let e = (m.edge)(m1) + (m.site)(m1, m2);
                if !inb(e) { continue; }
                let t = sh(&r[j], e, lb(m1), d);
                add(&mut nr[i], &t);
            }
        }
        r = nr;
    }
    let mut rall: Vec<(i64, S)> = vec![(0, one.clone())];
    for (i, &mm) in ev.iter().enumerate() { rall.push((mm, r[i].clone())); }
    // S0
    let mut s0 = zero.clone();
    for (ml, ls) in &lall { for (mr, rs) in &rall {
        let e = (m.site)(*ml, *mr); if !inb(e) { continue; }
        let t = conv(ls, rs, d); add(&mut s0, &sh(&t, e, 1, d));
    }}
    // travel
    let mut s: Vec<S> = vec![];
    for &a in &od {
        let mut acc = zero.clone();
        for (ml, ls) in &lall {
            let e = (m.mark)(*ml, a) + (m.edge)(a); if !inb(e) { continue; }
            add(&mut acc, &sh(ls, e, k, d));
        }
        s.push(acc);
    }
    let sst = s.clone();
    let mut tot = sst.clone();
    for _ in 0..=d {
        let mut nt = sst.clone();
        for (j, &a2) in od.iter().enumerate() { for (i, &a1) in od.iter().enumerate() {
            let e = (m.site)(a1, a2) + (m.edge)(a2); if !inb(e) { continue; }
            add(&mut nt[j], &sh(&tot[i], e, k, d));
        }}
        tot = nt;
    }
    let mut s1 = zero.clone();
    for (i, &b) in od.iter().enumerate() { for (mr, rs) in &rall {
        let e = (m.mark)(b, *mr); if !inb(e) { continue; }
        let t = conv(&tot[i], rs, d); add(&mut s1, &sh(&t, e, 1, d));
    }}
    (s0, s1)
}
fn conv(a: &S, b: &S, d: usize) -> S {
    let mut r = vec![0i128; d + 1];
    for i in 0..=d { if a[i] == 0 { continue; } for j in 0..=(d - i) { r[i + j] += a[i] * b[j]; } }
    r
}

fn main() {
    let n: i64 = 40;
    // (ce, cp, ct, kappa)
    let sets: Vec<(i64, i64, i64, u128, &str)> = vec![
        (1, 0, 1, 2, "Gamma-like, ct>cp, ct<=ce+2cp"),
        (1, 1, 2, 2, "G-like, ct>cp, ct<=ce+2cp"),
        (1, 1, 1, 2, "ct=cp"),
        (1, 2, 1, 2, "ct<cp"),
        (1, 0, 3, 2, "ct>ce+2cp"),
        (2, 1, 6, 1, "ct>ce+2cp, ce=2, kappa=1"),
        (1, 0, 1, 1, "kappa=1 control"),
    ];
    let mut allpass = true;
    for (ce, cp, ct, kap, desc) in sets {
        let p = P { ce, cp, ct, kap };
        let t0 = Instant::now();
        let (b0, b1) = brute(&p, n);
        let tb = t0.elapsed().as_secs_f64();
        let btot: Vec<u128> = (0..=n as usize).map(|i| b0[i] + 2 * b1[i]).collect();
        // (D) direct DP, y-units (all exponents doubled)
        let d = (2 * n) as usize;
        let pc = p;
        let md = Mdl {
            edge: Box::new(move |m| 2 * pc.ce * m),
            site: Box::new(move |a, b| 2 * site(&pc, a, b)),
            mark: Box::new(move |a, b| 2 * marker(&pc, a, b)),
        };
        let (d0, d1) = dp(&p, &md, d);
        let mut dtot = vec![0i128; d + 1];
        for i in 0..=d { dtot[i] = d0[i] + 2 * d1[i]; }
        let mut okd = true;
        for i in 0..=n as usize {
            if dtot[2 * i] != btot[i] as i128 { okd = false; }
            if i < n as usize && dtot[2 * i + 1] != 0 { okd = false; }
        }
        // sectors separately
        let mut okd_sec = true;
        for i in 0..=n as usize { if d0[2*i] != b0[i] as i128 || d1[2*i] != b1[i] as i128 { okd_sec = false; } }
        // (F) factored
        let mut fres = String::from("N/A (rho>1, factorisation not defined for ct<cp)");
        let mut okf: Option<bool> = None;
        if ct >= cp {
            let delta = ct - cp; let nn = ce + cp;
            let mf = Mdl {
                edge: Box::new(move |m| 2 * nn * m),
                site: Box::new(move |a, b| delta * (a - b).abs()),
                mark: Box::new(move |a, b| delta * (a - b).abs()),
            };
            let (f0, f1) = dp(&p, &mf, d + 2 * ct as usize);
            // sector 0 as is; sector>=1 shifted down by x^{-ct}: y^{-2ct}
            let mut ok0 = true; let mut ok1 = true; let mut okt = true;
            let sh1 = 2 * ct as usize;
            for i in 0..=n as usize {
                if f0[2 * i] != b0[i] as i128 { ok0 = false; }
                if f1[2 * i + sh1] != b1[i] as i128 { ok1 = false; }
                let t = f0[2 * i] + 2 * f1[2 * i + sh1];
                if t != btot[i] as i128 { okt = false; }
            }
            // does f1 have terms below y^{2ct}? (would make shift impossible)
            let low: i128 = f1[..sh1].iter().map(|x| x.abs()).sum();
            okf = Some(okt);
            fres = format!("sector0 match={} sector>=1 (shift x^-ct) match={} total match={} lowtermsbelowshift={}", ok0, ok1, okt, low);
            // diagnose: unshifted comparison
            let mut ok1u = true; for i in 0..=n as usize { if f1[2*i] != b1[i] as i128 { ok1u = false; } }
            fres += &format!(" | unshifted sector>=1 match={}", ok1u);
        }
        let status = if okd && okf.unwrap_or(true) { "PASS" } else { "FAIL" };
        if status == "FAIL" { allpass = false; }
        println!("=== (ce,cp,ct,kappa)=({},{},{},{}) [{}] brute {:.1}s", ce, cp, ct, kap, desc, tb);
        println!("  brute total x^0..x^12: {:?}", &btot[..13]);
        println!("  brute total x^40 = {}", btot[40]);
        println!("  DP-direct vs brute: total match={} sectors match={}", okd, okd_sec);
        println!("  DP-factored: {}", fres);
        println!("  => {}", status);
        if !okd { for i in 0..=n as usize { if dtot[2*i] != btot[i] as i128 { println!("   first mismatch at x^{}: brute {} dp {}", i, btot[i], dtot[2*i]); break; } } }
    }
    println!("ALL {}", if allpass { "PASS" } else { "NOT ALL PASS" });
}
