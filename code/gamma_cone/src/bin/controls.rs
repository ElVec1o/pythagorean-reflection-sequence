// Positive controls for guess.rs: writes "n a_n mod p" files for
//   rational: the genset-S series of G (1+3z)(1-z^2)^4(1+2z-z^2)/((1-4z^2+z^4)^2(1-2z-z^2))
//   algebraic: Catalan numbers;  D-finite transcendental: binom(2n,n)^2.
const P: u64 = 2305843009213693951;
fn mulm(a: u64, b: u64) -> u64 { ((a as u128 * b as u128) % P as u128) as u64 }
fn powm(mut a: u64, mut e: u64) -> u64 { let mut r = 1; while e > 0 { if e & 1 == 1 { r = mulm(r, a); } a = mulm(a, a); e >>= 1; } r }
fn inv(a: u64) -> u64 { powm(a, P - 2) }
fn pm(a: &Vec<i64>, b: &Vec<i64>) -> Vec<i64> { let mut r = vec![0i64; a.len() + b.len() - 1]; for i in 0..a.len() { for j in 0..b.len() { r[i + j] += a[i] * b[j]; } } r }
fn md(v: i64) -> u64 { (v.rem_euclid(P as i64)) as u64 }
fn main() {
    let n = 400usize;
    let dir = std::env::args().nth(1).unwrap();
    // rational
    let mut num = vec![1i64, 3]; let f = vec![1i64, 0, -1]; for _ in 0..4 { num = pm(&num, &f); } num = pm(&num, &vec![1, 2, -1]);
    let mut den = pm(&vec![1i64, 0, -4, 0, 1], &vec![1i64, 0, -4, 0, 1]); den = pm(&den, &vec![1, -2, -1]);
    let mut a = vec![0u64; n + 1];
    for i in 0..=n { let mut v = if i < num.len() { md(num[i]) } else { 0 }; for j in 1..den.len().min(i + 1) { v = (v + P - mulm(md(den[j]), a[i - j])) % P; } a[i] = v; }
    std::fs::write(format!("{}/ctl_rational.txt", dir), (0..=n).map(|i| format!("{} {}\n", i, a[i])).collect::<String>()).unwrap();
    // Catalan
    let mut c = vec![1u64; n + 1]; for i in 1..=n { c[i] = mulm(mulm(c[i - 1], (2 * (2 * i as u64 - 1)) % P), inv(i as u64 + 1)); }
    std::fs::write(format!("{}/ctl_catalan.txt", dir), (0..=n).map(|i| format!("{} {}\n", i, c[i])).collect::<String>()).unwrap();
    // binom(2n,n)^2
    let mut b = vec![1u64; n + 1]; for i in 1..=n { b[i] = mulm(mulm(b[i - 1], (2 * (2 * i as u64 - 1)) % P), inv(i as u64)); }
    std::fs::write(format!("{}/ctl_binom2.txt", dir), (0..=n).map(|i| format!("{} {}\n", i, mulm(b[i], b[i]))).collect::<String>()).unwrap();
    println!("controls written; rational check a_0..a_8 = {:?}", &a[..9]);
}
