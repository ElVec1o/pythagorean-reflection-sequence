// Exact sphere sizes of Gamma from the metric formula
//   |g| = sum_{hull edges} w(2 phi_j - tau_j) + sum_v | phi_v - phi_{v-1} - [v=0] + [v=k][s=+] |
// by a left-to-right transfer over the hull (state: phase, previous phi), u128 with overflow checks.
// Usage: count <N> [sector]   sector: all | kpos | kzero | kneg | cone
// Output: coefficients u_0..u_N, one per line "n u_n", to stdout.
const PH0: usize = 0; // no marker placed yet
const PHZ: usize = 1; // vertex 0 placed, k not yet (k > 0 ; travel tau = +1)
const PHK: usize = 2; // vertex k placed, 0 not yet (k < 0 ; travel tau = -1)
const PH2: usize = 3; // both placed

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let n: usize = args.get(1).map(|x| x.parse().unwrap()).unwrap_or(40);
    let sector = args.get(2).cloned().unwrap_or("all".into());
    let m = (n / 2 + 2) as i64; // |phi| <= m suffices: edge weight >= |2phi - tau| >= 2|phi| - 1
    let nv = (2 * m + 1) as usize;
    let idx = |p: i64| (p + m) as usize;
    type Poly = Vec<u128>;
    let zero = || vec![0u128; n + 1];
    // st[phase][phi_prev] = poly
    let mut total: Poly = zero();
    // optional third argument: a prime p; then all arithmetic is mod p
    let pmod: u128 = args.get(3).map(|x| x.parse().unwrap()).unwrap_or(0);
    let add_shift = |dst: &mut Poly, src: &Poly, sh: i64| {
        if sh < 0 { panic!(); } let sh = sh as usize; if sh > n { return; }
        for d in 0..=n - sh { if src[d] != 0 { let v = dst[d + sh].checked_add(src[d]).expect("u128 overflow"); dst[d + sh] = if pmod > 0 { v % pmod } else { v }; } }
    };
    let ew = |f: i64, tau: i64| -> i64 { let x = 2 * f - tau; if x == 0 { 2 } else { x.abs() } };
    let cone = sector == "cone";
    // initial: at hull-left vertex L, phi_{L-1} = 0, flag "start" (L must be a marker or phi_L != 0)
    let mut st: Vec<Vec<Poly>> = vec![vec![zero(); nv]; 4];
    let mut first = true;
    let mut init: Poly = zero(); init[0] = 1;
    for _step in 0..=n + 1 {
        let mut nst: Vec<Vec<Poly>> = vec![vec![zero(); nv]; 4];
        let mut any = false;
        // enumerate source states (phase, p) and their polys; at the first step only (PH0, 0) with init
        let sources: Vec<(usize, i64)> = if first { vec![(PH0, 0)] } else {
            let mut v = vec![]; for ph in 0..4 { for p in -m..=m { if st[ph][idx(p)].iter().any(|&c| c != 0) { v.push((ph, p)); } } } v };
        for (ph, p) in sources {
            let src: Poly = if first { init.clone() } else { st[ph][idx(p)].clone() };
            any = true;
            // marker choices at this vertex: (z placed here, k placed here, s=+ ?)
            let mut opts: Vec<(bool, bool, bool)> = vec![(false, false, false)];
            match ph { PH0 => { opts.push((true, false, false)); opts.push((false, true, true)); opts.push((false, true, false)); opts.push((true, true, true)); opts.push((true, true, false)); }
                       PHZ => { opts.push((false, true, true)); opts.push((false, true, false)); }
                       PHK => { opts.push((true, false, false)); }
                       _ => {} }
            for (zh, kh, splus) in opts {
                let nph = match (ph, zh, kh) { (PH0, false, false) => PH0, (PH0, true, false) => PHZ, (PH0, false, true) => PHK, (PH0, true, true) => PH2,
                    (PHZ, false, true) => PH2, (PHZ, false, false) => PHZ, (PHK, true, false) => PH2, (PHK, false, false) => PHK, (PH2, false, false) => PH2, _ => unreachable!() };
                // sector filters
                let ok = match sector.as_str() { "kpos" | "cone" => !(nph == PHK) && !(ph == PH0 && zh && kh), "kneg" => nph != PHZ && !(ph == PH0 && zh && kh),
                    "kzero" => nph != PHZ && nph != PHK, _ => true };
                if !ok { continue; }
                let b: i64 = -(zh as i64) + (kh && splus) as i64;
                let marker_here = zh || kh;
                if first && !marker_here && cone { continue; }
                // end here?
                if nph == PH2 && (p != 0 || marker_here) && !(first && !marker_here) {
                    if !(cone && !kh) { // cone: the hull must end at k
                        let mut tmp = zero(); add_shift(&mut tmp, &src, (0 - p + b).abs()); for d in 0..=n { let v = total[d].checked_add(tmp[d]).unwrap(); total[d] = if pmod > 0 { v % pmod } else { v }; } }
                }
                // or continue with next edge phi_v = f
                let tau: i64 = match nph { PHZ => 1, PHK => -1, _ => 0 };
                if cone && nph != PHZ { continue; } // cone: only travel edges
                for f in -m..=m {
                    if first && !marker_here && f == 0 { continue; } // hull must start at a marker or a support edge
                    if cone && f < 1 { continue; }
                    let sh = ew(f, tau) + (f - p + b).abs();
                    if sh as usize > n { continue; }
                    add_shift(&mut nst[nph][idx(f)], &src, sh);
                }
            }
        }
        first = false;
        st = nst;
        if !any { break; }
    }
    for d in 0..=n { println!("{} {}", d, total[d]); }
}
