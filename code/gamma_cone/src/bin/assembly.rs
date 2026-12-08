// Coefficient check of the operator (resolvent) form of the growth series against the direct
// enumeration of the metric formula (bin/count.rs).  Arithmetic mod p in Z[x]/(x^{N+1}).
// Index set: phi in [-M, M].  K f(phi) = sum_psi x^{|phi-psi|} f(psi).
//   D_B(phi) = x^{2|phi|} (phi != 0), x^2 (phi = 0);  D_T(phi) = x^{|2 phi - 1|}.
//   beta  = (1-x^2) (I - D_B K)^{-1} e_0,  gamma = K beta,
//   W_0   = <beta, gamma + S^{-1} gamma>,   (S^{-1} gamma)(phi) = gamma(phi+1)
//   W_+   = <S gamma, (I - D_T K)^{-1} D_T (gamma + S gamma)>,   (S gamma)(phi) = gamma(phi-1)
//   W_+'  = (1/2) <b, (I - D_T K)^{-1} D_T b>,  b = gamma + S gamma  (symmetric-sector form)
//   U     = W_0 + 2 W_+
//   cone  = (1+x) <v, (I - D K)^{-1} D v> on s >= 0, D = x^{2s+1}, v = x^s.
// Usage: assembly <N> <p> <dir with count outputs mod p or exact>
const P: u64 = 2305843009213693951;
type Poly = Vec<u64>;
fn addm(a: u64, b: u64) -> u64 { let s = a + b; if s >= P { s - P } else { s } }
fn subm(a: u64, b: u64) -> u64 { if a >= b { a - b } else { a + P - b } }
fn mulm(a: u64, b: u64) -> u64 { ((a as u128 * b as u128) % P as u128) as u64 }
fn pmul(a: &Poly, b: &Poly, n: usize) -> Poly { let mut r = vec![0u64; n + 1]; for i in 0..=n { if a[i] == 0 { continue; } for j in 0..=n - i { if b[j] != 0 { r[i + j] = addm(r[i + j], mulm(a[i], b[j])); } } } r }
fn shift(a: &Poly, k: usize, n: usize) -> Poly { let mut r = vec![0u64; n + 1]; if k > n { return r; } for i in 0..=n - k { r[i + k] = a[i]; } r }
fn padd(a: &Poly, b: &Poly) -> Poly { a.iter().zip(b).map(|(x, y)| addm(*x, *y)).collect() }
fn apply_k(f: &Vec<Poly>, n: usize) -> Vec<Poly> {
    let len = f.len(); let mut a = f.clone(); let mut b = f.clone();
    for i in 1..len { let s = shift(&a[i - 1], 1, n); a[i] = padd(&f[i], &s); }
    for i in (0..len - 1).rev() { let s = shift(&b[i + 1], 1, n); b[i] = padd(&f[i], &s); }
    (0..len).map(|i| { let t = padd(&a[i], &b[i]); t.iter().zip(&f[i]).map(|(x, y)| subm(*x, *y)).collect() }).collect()
}
fn read_mod(path: &str) -> Vec<u64> { std::fs::read_to_string(path).unwrap().lines().filter(|l| !l.trim().is_empty()).map(|l| { let v: u128 = l.split_whitespace().nth(1).unwrap().parse().unwrap(); (v % P as u128) as u64 }).collect() }
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let n: usize = a[1].parse().unwrap(); let dir = &a[2];
    let m = (n / 2 + 3) as i64; let len = (2 * m + 1) as usize; let idx = |p: i64| (p + m) as usize;
    let z = || vec![0u64; n + 1];
    let mono = |k: usize| { let mut r = vec![0u64; n + 1]; if k <= n { r[k] = 1; } r };
    let db = |p: i64| -> usize { if p == 0 { 2 } else { 2 * p.unsigned_abs() as usize } };
    let dt = |p: i64| -> usize { (2 * p - 1).unsigned_abs() as usize };
    // beta
    let mut src: Vec<Poly> = vec![z(); len]; src[idx(0)] = { let mut r = z(); r[0] = 1; if n >= 2 { r[2] = P - 1; } r };
    let mut beta = src.clone();
    for _ in 0..(n / 2 + 2) { let kb = apply_k(&beta, n); beta = (0..len).map(|i| padd(&src[i], &shift(&kb[i], db(i as i64 - m), n))).collect(); }
    let gamma = apply_k(&beta, n);
    let gat = |p: i64| -> Poly { if p < -m || p > m { vec![0u64; n + 1] } else { gamma[idx(p)].clone() } };
    // W_0
    let mut w0 = z();
    for p in -m..=m { let t = padd(&gat(p), &gat(p + 1)); w0 = padd(&w0, &pmul(&beta[idx(p)], &t, n)); }
    // b, y = (I - D_T K)^{-1} D_T b
    let b: Vec<Poly> = (-m..=m).map(|p| padd(&gat(p), &gat(p - 1))).collect();
    let dtb: Vec<Poly> = (0..len).map(|i| shift(&b[i], dt(i as i64 - m), n)).collect();
    let mut y = dtb.clone();
    for _ in 0..(n + 2) { let ky = apply_k(&y, n); y = (0..len).map(|i| padd(&dtb[i], &shift(&ky[i], dt(i as i64 - m), n))).collect(); }
    let mut wp_unsym = z(); let mut wp2 = z();
    for p in -m..=m { wp_unsym = padd(&wp_unsym, &pmul(&gat(p - 1), &y[idx(p)], n)); wp2 = padd(&wp2, &pmul(&b[idx(p)], &y[idx(p)], n)); }
    let inv2 = (P + 1) / 2;
    let wp_sym: Poly = wp2.iter().map(|c| mulm(*c, inv2)).collect();
    let u: Poly = (0..=n).map(|i| addm(w0[i], addm(wp_unsym[i], wp_unsym[i]))).collect();
    // cone
    let ms = (n + 2) as usize; let mut v: Vec<Poly> = (0..ms).map(|s| mono(s)).collect();
    let dv: Vec<Poly> = (0..ms).map(|s| shift(&v[s], 2 * s + 1, n)).collect();
    let apply_k_half = |f: &Vec<Poly>| -> Vec<Poly> { // K on s >= 0
        let l = f.len(); let mut a = f.clone(); let mut b = f.clone();
        for i in 1..l { let s = shift(&a[i - 1], 1, n); a[i] = padd(&f[i], &s); }
        for i in (0..l - 1).rev() { let s = shift(&b[i + 1], 1, n); b[i] = padd(&f[i], &s); }
        (0..l).map(|i| { let t = padd(&a[i], &b[i]); t.iter().zip(&f[i]).map(|(x, y)| subm(*x, *y)).collect() }).collect() };
    let mut yc = dv.clone();
    for _ in 0..(n + 2) { let ky = apply_k_half(&yc); yc = (0..ms).map(|s| padd(&dv[s], &shift(&ky[s], 2 * s + 1, n))).collect(); }
    let mut c0 = z(); for s in 0..ms { c0 = padd(&c0, &pmul(&v[s], &yc[s], n)); }
    let cone = padd(&c0, &shift(&c0, 1, n)); v.clear();
    // compare
    let load = |name: &str| read_mod(&format!("{}/{}", dir, name));
    let checks: Vec<(&str, &Poly, Vec<u64>)> = vec![("U = W0 + 2 W+", &u, load("u150_exact.txt")), ("W0 (k=0)", &w0, load("kzero150_exact.txt")),
        ("W+ (k>0), unsymmetrised", &wp_unsym, load("kpos150_exact.txt")), ("W+ (k>0), symmetric-sector form", &wp_sym, load("kpos150_exact.txt")), ("cone", &cone, load("cone150_exact.txt"))];
    for (name, ser, refv) in checks { let k = refv.len().min(n + 1); let bad = (0..k).filter(|&i| ser[i] != refv[i]).count();
        println!("{:36} coefficients compared 0..{}: mismatches {}", name, k - 1, bad); }
}
