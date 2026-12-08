// Symbolic check of the definitions against the exact affine representation.
// Maps z -> s t^k conj^d(z) + P(t), P in Z[t,1/t], conj(t) = 1/t (t a formal unit).
// Checks: R_i^2 = 1, (R0R1)^2 = 1, a = R2 R0 is z -> t z + 1 - t, nu = R0 R1 is z -> -z,
// R_i R_j in <a, nu> (explicit words), and that the lamp-state update rules used by bfs.rs
// agree with symbolic composition on the whole ball of radius R of Gamma.
use gamma_cone::*;
use std::collections::{BTreeMap, HashMap, HashSet};

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
struct Aff { s: i8, k: i32, d: u8, p: BTreeMap<i32, i64> }
fn clean(p: &mut BTreeMap<i32, i64>) { p.retain(|_, v| *v != 0); }
fn conj(p: &BTreeMap<i32, i64>) -> BTreeMap<i32, i64> { p.iter().map(|(e, c)| (-e, *c)).collect() }
// f o g
fn comp(f: &Aff, g: &Aff) -> Aff {
    let kg = if f.d == 1 { -g.k } else { g.k };
    let pg = if f.d == 1 { conj(&g.p) } else { g.p.clone() };
    let mut p = f.p.clone();
    for (e, c) in pg { *p.entry(e + f.k).or_insert(0) += (f.s as i64) * c; }
    clean(&mut p);
    Aff { s: f.s * g.s, k: f.k + kg, d: (f.d + g.d) % 2, p }
}
fn aff(s: i8, k: i32, d: u8, p: &[(i32, i64)]) -> Aff { let mut m: BTreeMap<i32, i64> = p.iter().cloned().collect(); clean(&mut m); Aff { s, k, d, p: m } }
fn from_state(g: &St) -> Aff {
    let mut p = BTreeMap::new();
    for j in -OFF..(W as i32 - OFF) { let x = g.x[(j + OFF) as usize] as i64; if x != 0 { *p.entry(j).or_insert(0) += x; *p.entry(j + 1).or_insert(0) -= x; } }
    clean(&mut p); Aff { s: g.s, k: g.k, d: 0, p }
}
fn main() {
    let r: usize = std::env::args().nth(1).map(|x| x.parse().unwrap()).unwrap_or(12);
    let id = aff(1, 0, 0, &[]);
    let r0 = aff(1, 0, 1, &[]); let r1 = aff(-1, 0, 1, &[]); let r2 = aff(1, 1, 1, &[(0, 1), (1, -1)]);
    for x in [&r0, &r1, &r2] { assert_eq!(comp(x, x), id); }
    let r01 = comp(&r0, &r1); assert_eq!(comp(&r01, &r01), id);
    let a = comp(&r2, &r0); assert_eq!(a, aff(1, 1, 0, &[(0, 1), (1, -1)]));
    let nu = r01.clone(); assert_eq!(nu, aff(-1, 0, 0, &[]));
    let ainv = aff(1, -1, 0, &[(0, 1), (-1, -1)]); assert_eq!(comp(&a, &ainv), id); assert_eq!(comp(&ainv, &a), id);
    // R_i R_j as words in a, nu:  R0R1 = nu, R1R0 = nu, R2R0 = a, R0R2 = a^-1, R1R2 = nu a^-1, R2R1 = a nu
    assert_eq!(comp(&r1, &r0), nu); assert_eq!(comp(&r0, &r2), ainv);
    assert_eq!(comp(&r1, &r2), comp(&nu, &ainv)); assert_eq!(comp(&r2, &r1), comp(&a, &nu));
    // b = nu a nu is rotation by t about -1
    let b = comp(&comp(&nu, &a), &nu); assert_eq!(b, aff(1, 1, 0, &[(0, -1), (1, 1)]));
    println!("generator identities OK (a = R2R0 rotation about 1, nu = R0R1 = -z, all R_iR_j in <a,nu>)");
    // ball of radius r: symbolic BFS vs lamp-state BFS
    let gens = [a.clone(), ainv.clone(), nu.clone()];
    let mut seen: HashMap<Aff, usize> = HashMap::new(); seen.insert(id.clone(), 0);
    let mut front = vec![(id.clone(), St::id())]; let mut sizes = vec![1usize];
    let mut states: HashSet<u128> = HashSet::new(); states.insert(encode(&St::id()));
    for d in 1..=r {
        let mut nf = vec![];
        for (g, st) in front.iter() { for (i, h) in gens.iter().enumerate() {
            let gh = comp(g, h); let sh = st.apply(i as u8);
            assert_eq!(from_state(&sh), gh, "lamp update disagrees with affine composition");
            if !seen.contains_key(&gh) { seen.insert(gh.clone(), d); assert!(states.insert(encode(&sh))); nf.push((gh, sh)); }
        } }
        sizes.push(nf.len()); front = nf;
    }
    println!("symbolic spheres to radius {}: {:?}", r, sizes);
    // orientation-preserving elements of G's ball of radius 2r: all have the Gamma form (P(1)=0)
    let mut gseen: HashSet<Aff> = HashSet::new(); gseen.insert(id.clone()); let mut gf = vec![id.clone()];
    let mut cnt = 0usize;
    for _ in 1..=(2 * r).min(16) { let mut nf = vec![]; for g in gf.iter() { for h in [&r0, &r1, &r2] { let gh = comp(g, h); if gseen.insert(gh.clone()) { nf.push(gh); } } } gf = nf; }
    for g in gseen.iter() { if g.d == 0 { cnt += 1; let p1: i64 = g.p.values().sum(); assert_eq!(p1, 0); } }
    println!("G ball radius {}: {} elements, {} orientation-preserving, all with P(1)=0", (2 * r).min(16), gseen.len(), cnt);
}
