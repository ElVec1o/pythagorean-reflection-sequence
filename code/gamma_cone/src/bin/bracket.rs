// Exact-arithmetic sign of F_+ at rational points x = a/b (gamma.tex, Remark `growthnum`).
//
//   F_+(x) = sum_{k>=0} (-(1-q))^k x^{k^2} [ 1/(q;q)_k^2 + x/((q;q)_{k-1}(q;q)_{k+1}) ],  q = x^2,
//
// with 1/(q;q)_{-1} := 0.  Put P_k = prod_{i=1}^k (b^{2i} - a^{2i}), so (q;q)_k = P_k / b^{k(k+1)}.  Then the k-th
// term is exactly
//
//   (-1)^k (b^2-a^2)^k [ a^{k^2} b^{k^2} / P_k^2 + a^{k^2+1} b^{k^2+1} / (P_{k-1} P_{k+1}) ],
//
// and multiplying the partial sum over k <= KT by the positive integer P_KT * P_{KT+1} gives an integer S
// (computed exactly, no division).  Tail bound for k > KT, assuming q <= 1/3 (checked):
// (q;q)_n >= 1 - q/(1-q) >= 1/2, so the bracket is <= 4 + 4x <= 8; consecutive tail terms have ratio
// <= (1-q) x^{2k+1} <= 1/2, so  |tail| <= 16 (1-q)^{KT+1} x^{(KT+1)^2}.  The program checks, in integers,
// |S| / (P_KT P_{KT+1}) > 16 (1-q)^{KT+1} x^{(KT+1)^2}, so that sign F_+(a/b) = sign S.
//
// Usage:  bracket A1 A2 B [KT]     (A1, A2, B: u64; default KT = 14). Prints BRACKET if F_+(A1/B) > 0 > F_+(A2/B).
// Paper run:  bracket 564680417441 564680417442 1000000000000
use std::cmp::Ordering;
use std::env;

#[derive(Clone, Debug)]
struct Big(Vec<u32>); // little-endian base 2^32, no leading zero limbs

impl Big {
    fn from_u64(v: u64) -> Big { let mut b = Big(vec![v as u32, (v >> 32) as u32]); b.trim(); b }
    fn trim(&mut self) { while let Some(&0) = self.0.last() { self.0.pop(); } }
    fn is_zero(&self) -> bool { self.0.is_empty() }
    fn add(&self, o: &Big) -> Big {
        let n = self.0.len().max(o.0.len());
        let mut r = Vec::with_capacity(n + 1); let mut c = 0u64;
        for i in 0..n {
            let s = *self.0.get(i).unwrap_or(&0) as u64 + *o.0.get(i).unwrap_or(&0) as u64 + c;
            r.push(s as u32); c = s >> 32;
        }
        if c > 0 { r.push(c as u32); }
        let mut b = Big(r); b.trim(); b
    }
    fn sub(&self, o: &Big) -> Big { // requires self >= o
        assert!(self.cmp(o) != Ordering::Less);
        let mut r = Vec::with_capacity(self.0.len()); let mut br = 0i64;
        for i in 0..self.0.len() {
            let mut d = self.0[i] as i64 - *o.0.get(i).unwrap_or(&0) as i64 - br;
            if d < 0 { d += 1i64 << 32; br = 1; } else { br = 0; }
            r.push(d as u32);
        }
        assert!(br == 0);
        let mut b = Big(r); b.trim(); b
    }
    fn mul(&self, o: &Big) -> Big {
        if self.is_zero() || o.is_zero() { return Big(vec![]); }
        let mut r = vec![0u64; self.0.len() + o.0.len() + 1];
        for (i, &x) in self.0.iter().enumerate() {
            let mut c = 0u64;
            for (j, &y) in o.0.iter().enumerate() {
                let t = r[i + j] + (x as u64) * (y as u64) + c;
                r[i + j] = t & 0xffff_ffff; c = t >> 32;
            }
            let mut k = i + o.0.len();
            while c > 0 { let t = r[k] + c; r[k] = t & 0xffff_ffff; c = t >> 32; k += 1; }
        }
        let mut b = Big(r.into_iter().map(|v| v as u32).collect()); b.trim(); b
    }
    fn pow(&self, e: u64) -> Big { let mut r = Big::from_u64(1); for _ in 0..e { r = r.mul(self); } r }
    fn cmp(&self, o: &Big) -> Ordering {
        if self.0.len() != o.0.len() { return self.0.len().cmp(&o.0.len()); }
        for i in (0..self.0.len()).rev() { if self.0[i] != o.0[i] { return self.0[i].cmp(&o.0[i]); } }
        Ordering::Equal
    }
    fn log10(&self) -> f64 { // approximate, for display only
        if self.is_zero() { return f64::NEG_INFINITY; }
        let n = self.0.len(); let mut top = 0f64;
        for i in (n.saturating_sub(3)..n).rev() { top = top * 4294967296.0 + self.0[i] as f64; }
        top.log10() + 32.0 * (n.saturating_sub(3)) as f64 * 2f64.log10()
    }
}

// signed number as (sign, magnitude)
fn sadd(acc: (bool, Big), neg: bool, m: Big) -> (bool, Big) {
    let (an, am) = acc;
    if an == neg { return (an, am.add(&m)); }
    match am.cmp(&m) { Ordering::Less => (neg, m.sub(&am)), _ => (an, am.sub(&m)) }
}

fn check(a: u64, b: u64, kt: u64) -> i32 {
    let (ab, bb) = (Big::from_u64(a), Big::from_u64(b));
    // q <= 1/3  <=>  3 a^2 <= b^2
    assert!(Big::from_u64(3).mul(&ab).mul(&ab).cmp(&bb.mul(&bb)) != Ordering::Greater, "need q <= 1/3");
    let d = bb.mul(&bb).sub(&ab.mul(&ab)); // b^2 - a^2
    // fac[i] = b^{2i} - a^{2i}, i = 1..=kt+1
    let mut fac = vec![Big(vec![])];
    for i in 1..=kt + 1 { fac.push(bb.pow(2 * i).sub(&ab.pow(2 * i))); }
    let prod = |lo: u64, hi: u64| -> Big { let mut r = Big::from_u64(1); for i in lo..=hi { r = r.mul(&fac[i as usize]); } r };
    // S = sum_k (-1)^k d^k [ a^{k^2} b^{k^2} * P_kt P_{kt+1} / P_k^2 + a^{k^2+1} b^{k^2+1} * P_kt P_{kt+1} / (P_{k-1} P_{k+1}) ]
    let mut acc = (false, Big(vec![]));
    for k in 0..=kt {
        let dk = d.pow(k);
        let t1 = dk.mul(&ab.pow(k * k)).mul(&bb.pow(k * k)).mul(&prod(k + 1, kt)).mul(&prod(k + 1, kt + 1));
        acc = sadd(acc, k % 2 == 1, t1);
        if k >= 1 {
            let t2 = dk.mul(&ab.pow(k * k + 1)).mul(&bb.pow(k * k + 1)).mul(&prod(k, kt)).mul(&prod(k + 2, kt + 1));
            acc = sadd(acc, k % 2 == 1, t2);
        }
    }
    let den = prod(1, kt).mul(&prod(1, kt + 1)); // P_kt P_{kt+1} > 0
    // tail check: |S| * b^{2(kt+1) + (kt+1)^2} > 16 d^{kt+1} a^{(kt+1)^2} * den
    let k1 = kt + 1;
    let lhs = acc.1.mul(&bb.pow(2 * k1 + k1 * k1));
    let rhs = Big::from_u64(16).mul(&d.pow(k1)).mul(&ab.pow(k1 * k1)).mul(&den);
    let ok = lhs.cmp(&rhs) == Ordering::Greater;
    let val = acc.1.log10() - den.log10();
    let tail = rhs.log10() - bb.pow(2 * k1 + k1 * k1).log10() - den.log10();
    let sign = if acc.1.is_zero() { 0 } else if acc.0 { -1 } else { 1 };
    println!("x = {}/{}: truncated F_+ (k <= {}) has sign {:+}, |value| ~ 10^{:.2}; tail bound ~ 10^{:.2}; tail check {}",
             a, b, kt, sign, val, tail, if ok { "PASS" } else { "FAIL" });
    if ok { sign } else { 0 }
}

fn main() {
    let v: Vec<String> = env::args().collect();
    if v.len() < 4 { eprintln!("usage: bracket A1 A2 B [KT]"); std::process::exit(2); }
    let a1: u64 = v[1].parse().unwrap(); let a2: u64 = v[2].parse().unwrap(); let b: u64 = v[3].parse().unwrap();
    let kt: u64 = if v.len() > 4 { v[4].parse().unwrap() } else { 14 };
    let s1 = check(a1, b, kt); let s2 = check(a2, b, kt);
    if s1 == 1 && s2 == -1 { println!("BRACKET: F_+({}/{}) > 0 > F_+({}/{})", a1, b, a2, b); }
    else { println!("NO BRACKET"); std::process::exit(1); }
}
