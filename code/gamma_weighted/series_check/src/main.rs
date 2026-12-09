// draftcheck: (A) weighted assembly formula for Gamma vs Dijkstra sphere counts of STEP1 out.txt;
//             (B) closed form of the rational branch (ct<=cp) vs STEP2 brute-force coefficients.
// Truncated integer power series; memory a few MB.
use std::fs;
type P = Vec<i128>;
const N: usize = 20;
fn zero(n: usize) -> P { vec![0; n + 1] }
fn mono(e: usize, c: i128, n: usize) -> P { let mut p = zero(n); if e <= n { p[e] = c; } p }
fn add(a: &P, b: &P) -> P { a.iter().zip(b).map(|(x, y)| x + y).collect() }
fn sub(a: &P, b: &P) -> P { a.iter().zip(b).map(|(x, y)| x - y).collect() }
fn mul(a: &P, b: &P) -> P {
    let n = a.len() - 1; let mut r = zero(n);
    for i in 0..=n { if a[i] == 0 { continue; } for j in 0..=(n - i) { r[i + j] += a[i] * b[j]; } }
    r
}
fn shift(a: &P, e: usize) -> P { let n = a.len() - 1; let mut r = zero(n); for i in 0..=n { if i + e <= n { r[i + e] = a[i]; } } r }
fn inv(a: &P) -> P { // a[0] = 1
    let n = a.len() - 1; assert!(a[0] == 1); let mut r = zero(n); r[0] = 1;
    for k in 1..=n { let mut s = 0; for j in 1..=k { s += a[j] * r[k - j]; } r[k] = -s; }
    r
}
fn is_zero(a: &P) -> bool { a.iter().all(|&x| x == 0) }

// ---------- (A) ----------
fn apply_k(f: &Vec<P>, m: i64, cn: usize, n: usize) -> Vec<P> {
    let sz = (2 * m + 1) as usize; let mut out = vec![zero(n); sz];
    for i in 0..sz { for j in 0..sz {
        let d = (i as i64 - j as i64).unsigned_abs() as usize * cn;
        if d <= n { let t = shift(&f[j], d); out[i] = add(&out[i], &t); }
    } }
    out
}
fn apply_d(f: &Vec<P>, d: &Vec<usize>, n: usize) -> Vec<P> {
    f.iter().enumerate().map(|(i, p)| shift(p, d[i])).collect::<Vec<_>>().into_iter().map(|p| { let _ = n; p }).collect()
}
fn pairing(a: &Vec<P>, b: &Vec<P>) -> P { let n = a[0].len() - 1; let mut r = zero(n); for i in 0..a.len() { r = add(&r, &mul(&a[i], &b[i])); } r }
fn weighted_series(ca: usize, cn: usize, n: usize) -> P {
    let m: i64 = 14; let sz = (2 * m + 1) as usize;
    let phi = |i: usize| i as i64 - m;
    let dt: Vec<usize> = (0..sz).map(|i| ca * (2 * phi(i) - 1).unsigned_abs() as usize).collect();
    let db: Vec<usize> = (0..sz).map(|i| if phi(i) == 0 { 2 * ca } else { 2 * ca * phi(i).unsigned_abs() as usize }).collect();
    let q = mono(2 * ca, 1, n);
    // beta = (1-Q) sum (D_B K)^n delta_0
    let mut v: Vec<P> = vec![zero(n); sz]; v[m as usize][0] = 1;
    let mut s = v.clone();
    for _ in 0..(n + 2) { let kv = apply_k(&v, m, cn, n); v = apply_d(&kv, &db, n); if v.iter().all(is_zero) { break; } for i in 0..sz { s[i] = add(&s[i], &v[i]); } }
    let one = mono(0, 1, n); let omq = sub(&one, &q);
    let beta: Vec<P> = s.iter().map(|p| mul(p, &omq)).collect();
    let gamma = apply_k(&beta, m, cn, n);
    // first term: sum beta(phi)(gamma(phi)+gamma(phi+1))
    let mut t1 = zero(n);
    for i in 0..sz { let g1 = if i + 1 < sz { gamma[i + 1].clone() } else { zero(n) }; t1 = add(&t1, &mul(&beta[i], &add(&gamma[i], &g1))); }
    // b = gamma + S gamma, (S f)(phi) = f(phi-1)
    let b: Vec<P> = (0..sz).map(|i| { let g0 = if i >= 1 { gamma[i - 1].clone() } else { zero(n) }; add(&gamma[i], &g0) }).collect();
    let mut u = apply_d(&b, &dt, n); let mut t2 = zero(n);
    for _ in 0..(n + 2) { t2 = add(&t2, &pairing(&b, &u)); let ku = apply_k(&u, m, cn, n); u = apply_d(&ku, &dt, n); if u.iter().all(is_zero) { break; } }
    add(&t1, &t2)
}

// ---------- (B) ----------
fn rational_series(ce: usize, cp: usize, ct: usize, kappa: i128, n: usize) -> P {
    assert!(ct <= cp);
    let y = ce + ct; let one = mono(0, 1, n);
    let y2 = mono(2 * y, 1, n); let inv1my2 = inv(&sub(&one, &y2));
    let wt = mul(&mono(y, kappa, n), &inv1my2);                         // kappa y/(1-y^2)
    let wout = mul(&mono(2 * y, kappa, n), &inv1my2);                   // kappa y^2/(1-y^2)
    let wb = add(&wout, &mono(2 * y, 1, n));
    let lam = add(&one, &mul(&wout, &inv(&sub(&one, &wb))));
    let z = mono(cp - ct, 1, n);
    let core = mul(&wt, &inv(&sub(&one, &mul(&z, &wt))));
    // x^{-ct} * core: lowest degree of core must be >= ct
    for i in 0..ct { assert!(core[i] == 0); }
    let mut sh = zero(n); for i in ct..=n { sh[i - ct] = core[i]; }
    let two = sh.iter().map(|c| 2 * c).collect::<P>();
    // tail of 'sh' beyond n-ct is not reliable: compute with larger n at call site
    mul(&mul(&lam, &lam), &add(&one, &two))
}

fn main() {
    let txt = fs::read_to_string("../weighted_dijkstra/out.txt").expect("step1 out.txt");
    let lines: Vec<&str> = txt.lines().collect();
    let pairs = [(1usize, 1usize), (1, 2), (2, 1), (1, 3), (3, 2), (2, 3), (3, 1)];
    let mut all = true;
    for &(ca, cn) in pairs.iter() {
        let tag = format!("({},{}) R=", ca, cn);
        let idx = lines.iter().position(|l| l.starts_with(&tag)).unwrap();
        let sp = lines[idx..].iter().find(|l| l.trim_start().starts_with("spheres:")).unwrap();
        let body = sp.split('[').nth(1).unwrap().split(']').next().unwrap();
        let ref_s: Vec<i128> = body.split(',').map(|s| s.trim().parse().unwrap()).collect();
        let ser = weighted_series(ca, cn, N);
        let ok = (0..=N).all(|i| ser[i] == ref_s[i]);
        println!("A weights (c_a,c_nu)=({},{}): assembly series == Dijkstra spheres for n=0..{}: {}", ca, cn, N, ok);
        if !ok { println!("  series {:?}\n  ref    {:?}", ser, &ref_s[..=N]); }
        all &= ok;
    }
    // B
    let big = 60;
    let cases = [((1usize, 1usize, 1usize, 2i128), vec![1i128, 4, 0, 8, 4, 36, 0, 80, 20, 276, 0, 632, 92], 2150756i128),
                 ((1, 2, 1, 2), vec![1, 4, 0, 0, 12, 20, 0, 16, 68, 100, 32, 112, 340], 15654740)];
    for ((ce, cp, ct, k), low, x40) in cases.iter() {
        let s = rational_series(*ce, *cp, *ct, *k, big);
        let ok = low.iter().enumerate().all(|(i, &v)| s[i] == v) && s[40] == *x40;
        println!("B (c_e,c_p,c_t,kappa)=({},{},{},{}): closed form == STEP2 brute (x^0..x^12 and x^40): {}", ce, cp, ct, k, ok);
        if !ok { println!("  {:?}", &s[..=14]); }
        all &= ok;
    }
    println!("{}", if all { "ALL PASS" } else { "FAIL" });
}
