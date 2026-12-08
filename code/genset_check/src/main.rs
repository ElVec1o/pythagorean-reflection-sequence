// Exact BFS in the generic right-triangle reflection group G <= Isom(R^2),
// element z -> s * t^k * conj^c(z) + P(t), P in Z[t,t^-1], t a formal transcendental unit
// (conj acts on Z[t^{+-1}] by t -> t^-1). Faithful for transcendental t.
// Sphere-only BFS (keep 3 spheres); memory guarded inside: abort if element budget exceeded.
use std::collections::HashSet;

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
struct E { s: i8, c: u8, k: i32, lo: i32, p: Vec<i32> } // P = sum p[i] t^(lo+i), normalized

fn norm(lo: i32, mut p: Vec<i32>) -> (i32, Vec<i32>) {
    while p.last() == Some(&0) { p.pop(); }
    let mut st = 0; while st < p.len() && p[st] == 0 { st += 1; }
    if st == p.len() { return (0, vec![]); }
    (lo + st as i32, p[st..].to_vec())
}
// g o h
fn mul(g: &E, h: &E) -> E {
    let s = g.s * h.s; let c = g.c ^ h.c;
    let k = g.k + if g.c == 1 { -h.k } else { h.k };
    // Q = conj^{c_g}(P_h), then times s_g t^{k_g}
    let (qlo, q): (i32, Vec<i32>) = if g.c == 1 && !h.p.is_empty() {
        let hi = h.lo + h.p.len() as i32 - 1;
        (-hi, h.p.iter().rev().cloned().collect())
    } else { (h.lo, h.p.clone()) };
    let qlo = qlo + g.k;
    if q.is_empty() { return E { s, c, k, lo: g.lo, p: g.p.clone() }; }
    if g.p.is_empty() { let (lo,p)=norm(qlo, q.iter().map(|x| x*g.s as i32).collect()); return E{s,c,k,lo,p}; }
    let lo = qlo.min(g.lo);
    let hi = (qlo + q.len() as i32).max(g.lo + g.p.len() as i32);
    let mut v = vec![0i32; (hi - lo) as usize];
    for (i, x) in g.p.iter().enumerate() { v[(g.lo - lo) as usize + i] += x; }
    for (i, x) in q.iter().enumerate() { v[(qlo - lo) as usize + i] += x * g.s as i32; }
    let (lo, p) = norm(lo, v); E { s, c, k, lo, p }
}
fn poly(lo: i32, p: &[i32]) -> (i32, Vec<i32>) { norm(lo, p.to_vec()) }
fn el(s: i8, c: u8, k: i32, lo: i32, p: &[i32]) -> E { let (lo, p) = poly(lo, p); E { s, c, k, lo, p } }

fn bfs(gens: &[E], depth: usize, budget: usize) -> Vec<u64> {
    let id = el(1, 0, 0, 0, &[]);
    let mut prev: HashSet<E> = HashSet::new();
    let mut cur: HashSet<E> = HashSet::new(); cur.insert(id);
    let mut out = vec![1u64];
    for _d in 1..=depth {
        let mut next: HashSet<E> = HashSet::new();
        for g in cur.iter() { for s in gens { let h = mul(g, s);
            if !cur.contains(&h) && !prev.contains(&h) { next.insert(h); } } }
        if prev.len() + cur.len() + next.len() > budget { eprintln!("budget hit at depth {}", _d); break; }
        out.push(next.len() as u64);
        prev = cur; cur = next;
    }
    out
}
fn series(num: &[i64], den: &[i64], n: usize) -> Vec<i64> {
    let mut a = vec![0i64; n + 1];
    for i in 0..=n { let mut v = if i < num.len() { num[i] } else { 0 };
        for j in 1..den.len().min(i + 1) { v -= den[j] * a[i - j]; } a[i] = v; }
    a
}
fn pmul(a: &[i64], b: &[i64]) -> Vec<i64> { let mut r = vec![0; a.len()+b.len()-1];
    for (i,x) in a.iter().enumerate() { for (j,y) in b.iter().enumerate() { r[i+j]+=x*y; } } r }
fn inv(g: &E, gens_all: &[E]) -> E { // brute: find inverse via formula g^{-1}
    // solve: use g o g o ... not needed; compute directly
    let _ = gens_all;
    // g(z)= s t^k conj^c z + P ; inverse: z -> conj^c( s^{-1} t^{-k} (z - P) )
    let a = el(1,0,-g.k,0,&[]); let a = E{ s: g.s, ..a };
    let tr = E{ s:1,c:0,k:0, lo:g.lo, p: g.p.iter().map(|x| -x).collect() };
    let cj = el(1,g.c,0,0,&[]);
    mul(&cj, &mul(&a, &tr))
}
fn main() {
    let args: Vec<String> = std::env::args().collect();
    let depth: usize = args.get(1).map(|x| x.parse().unwrap()).unwrap_or(14);
    let budget: usize = args.get(2).map(|x| x.parse().unwrap()).unwrap_or(8_000_000);
    let r0 = el(1, 1, 0, 0, &[]);           // conj
    let r1 = el(-1, 1, 0, 0, &[]);          // -conj
    let r2 = el(1, 1, 1, 0, &[1, -1]);      // t conj z + 1 - t
    let id = el(1,0,0,0,&[]);
    for g in [&r0,&r1,&r2] { assert_eq!(mul(g,g), id); }
    assert_eq!(mul(&mul(&r0,&r1),&mul(&r0,&r1)), id);
    let refl = vec![r0.clone(), r1.clone(), r2.clone()];
    let u = bfs(&refl, 12.min(depth), budget);
    println!("reflections u_d = {:?}", u);
    let a = mul(&r2, &r0);                  // rho_1: z -> t z + 1 - t
    assert_eq!(a, el(1,0,1,0,&[1,-1]));
    let nu = mul(&r0, &r1);                 // -1
    let b = mul(&nu, &mul(&a, &nu));        // rho_{-1}
    assert_eq!(b, el(1,0,1,0,&[-1,1]));
    let ai = inv(&a,&[]); let bi = inv(&b,&[]);
    assert_eq!(mul(&a,&ai), id); assert_eq!(mul(&b,&bi), id);
    let s0 = vec![a.clone(), ai.clone(), b.clone(), bi.clone()];
    // F-invariance check
    for f in [&r0, &r1, &nu] { for x in &s0 { let y = mul(f, &mul(x, f)); assert!(s0.contains(&y), "not invariant"); } }
    println!("S0 is F-invariant; R0R1R2R1 = b? {}", mul(&mul(&r0,&r1),&mul(&r2,&r1)) == b);
    // closed form sigma_H = (1-z^2)^4 (1+2z-z^2) / ((1-4z^2+z^4)^2 (1-2z-z^2))
    let one_m = vec![1,0,-1i64];
    let mut num = vec![1i64]; for _ in 0..4 { num = pmul(&num,&one_m); }
    num = pmul(&num, &[1,2,-1]);
    let q = vec![1,0,-4,0,1i64]; let den = pmul(&pmul(&q,&q), &[1,-2,-1]);
    let sh = series(&num, &den, depth);
    let hb = bfs(&s0, depth, budget);
    println!("H,S0  BFS    = {:?}", hb);
    println!("H,S0  closed = {:?}", &sh[..hb.len()]);
    let s7: Vec<E> = s0.iter().cloned().chain([r0.clone(), r1.clone(), nu.clone()]).collect();
    let g7 = bfs(&s7, depth, budget);
    let c7 = series(&pmul(&num,&[1,3]), &den, depth);
    println!("G,S7  BFS    = {:?}", g7);
    println!("G,S7  closed = {:?}", &c7[..g7.len()]);
    let s6: Vec<E> = s0.iter().cloned().chain([r0.clone(), r1.clone()]).collect();
    let g6 = bfs(&s6, depth, budget);
    let c6 = series(&pmul(&num,&[1,2,1]), &den, depth);
    println!("G,S6  BFS    = {:?}", g6);
    println!("G,S6  closed = {:?}", &c6[..g6.len()]);
    let ok = |x:&Vec<u64>, y:&Vec<i64>| x.iter().zip(y).all(|(p,q)| *p as i64 == *q);
    println!("MATCH H:{} S7:{} S6:{}", ok(&hb,&sh), ok(&g7,&c7), ok(&g6,&c6));
}
