// Finds a point-group collision for the orthoscheme with the given legs:
// two different elements of W_n (path-complement right-angled group) with the same linear part.
use std::collections::{HashMap, HashSet};
type M = Vec<i128>;
fn mul(a: &M, b: &M, d: usize) -> M {
    let mut c = vec![0i128; d * d];
    for i in 0..d { for k in 0..d { if a[i*d+k] != 0 { for j in 0..d { c[i*d+j] += a[i*d+k] * b[k*d+j]; } } } }
    c
}
fn gcd(a: i128, b: i128) -> i128 { if b == 0 { a.abs() } else { gcd(b, a % b) } }
fn norm(mut m: M, mut s: i128) -> (M, i128) {
    let g = m.iter().fold(s, |g, &x| gcd(g, x));
    for x in m.iter_mut() { *x /= g; }
    s /= g; (m, s)
}
fn main() {
    let a: Vec<i128> = std::env::args().skip(1).map(|x| x.parse().unwrap()).collect();
    let n = a.len();
    // facet normals
    let mut gens: Vec<(M, i128)> = vec![];
    for i in 0..=n {
        let mut v = vec![0i128; n];
        if i == 0 { v[0] = 1 } else if i == n { v[n-1] = 1 } else { v[i-1] = a[i]; v[i] = -a[i-1]; }
        let q: i128 = v.iter().map(|x| x*x).sum();
        let mut m = vec![0i128; n*n];
        for r in 0..n { for c in 0..n { m[r*n+c] = (if r == c { q } else { 0 }) - 2*v[r]*v[c]; } }
        gens.push((m, q));
    }
    let t = n + 1;
    let tits: Vec<M> = (0..t).map(|i| {
        let mut m = vec![0i128; t*t];
        for r in 0..t { m[r*t+r] = 1; }
        for j in 0..t { if j == i { m[i*t+j] = -1 } else if (i as i64 - j as i64).abs() == 1 { m[i*t+j] = 2 } }
        m
    }).collect();
    let id = |d: usize| { let mut m = vec![0i128; d*d]; for r in 0..d { m[r*d+r] = 1 } m };
    let mut seen_w: HashSet<M> = HashSet::new();
    let mut seen_l: HashMap<(M, i128), Vec<usize>> = HashMap::new();
    seen_w.insert(id(t)); seen_l.insert((id(n), 1), vec![]);
    let mut front = vec![(id(t), id(n), 1i128, Vec::<usize>::new())];
    for depth in 1..=16 {
        let mut next = vec![];
        for (w, l, s, word) in &front {
            for i in 0..t {
                let w2 = mul(w, &tits[i], t);
                if !seen_w.insert(w2.clone()) { continue; }
                let (l2, s2) = norm(mul(l, &gens[i].0, n), s * gens[i].1);
                let mut word2 = word.clone(); word2.push(i);
                if let Some(other) = seen_l.get(&(l2.clone(), s2)) {
                    println!("depth {depth}\nw1 = {:?}\nw2 = {:?}", word2, other);
                    return;
                }
                seen_l.insert((l2.clone(), s2), word2.clone());
                next.push((w2, l2, s2, word2));
            }
        }
        eprintln!("depth {depth}: {}", next.len());
        front = next;
        if front.len() > 600_000 { break; }
    }
    println!("none found");
}
