// Guessing tests mod a prime p for a series u_0..u_N read from a file ("n u_n" per line).
// (1) Berlekamp-Massey linear complexity (rational test).
// (2) Algebraic: P(x,F) = sum_{i<=e, j<=d} c_ij x^j F^i = 0 mod x^{N+1}.
// (3) D-finite: sum_{i<=r, j<=d} c_ij x^j F^{(i)} = 0 mod x^{N+1-r}.
// (4) P-recursive: sum_{i<=r, j<=d} c_ij n^j u_{n+i} = 0 for 0 <= n <= N-r.
// For each test we only report the maximal (order, degree) pairs whose linear system has at least
// `margin` more equations than unknowns; full column rank excludes every smaller pair.
// Usage: guess <file> <p> [margin] [maxN]
fn mulm(a: u64, b: u64, p: u64) -> u64 { ((a as u128 * b as u128) % p as u128) as u64 }
fn powm(mut a: u64, mut e: u64, p: u64) -> u64 { let mut r = 1u64; a %= p; while e > 0 { if e & 1 == 1 { r = mulm(r, a, p); } a = mulm(a, a, p); e >>= 1; } r }
fn rank(mut m: Vec<Vec<u64>>, p: u64) -> usize {
    let rows = m.len(); if rows == 0 { return 0; } let cols = m[0].len(); let mut r = 0;
    for c in 0..cols { if r == rows { break; }
        let mut piv = None; for i in r..rows { if m[i][c] != 0 { piv = Some(i); break; } }
        if let Some(i) = piv { m.swap(r, i); let iv = powm(m[r][c], p - 2, p);
            for j in c..cols { m[r][j] = mulm(m[r][j], iv, p); }
            let pr = m[r].clone();
            for i in 0..rows { if i != r && m[i][c] != 0 { let f = m[i][c]; for j in c..cols { if pr[j] != 0 { m[i][j] = (m[i][j] + p - mulm(f, pr[j], p)) % p; } } } }
            r += 1; } }
    r
}
fn bm(s: &[u64], p: u64) -> usize {
    let n = s.len(); let mut c = vec![0u64; n + 1]; let mut b = vec![0u64; n + 1]; c[0] = 1; b[0] = 1;
    let (mut l, mut m, mut bb) = (0usize, 1usize, 1u64);
    for i in 0..n { let mut d = s[i]; for j in 1..=l { d = (d + mulm(c[j], s[i - j], p)) % p; }
        if d == 0 { m += 1; } else if 2 * l <= i { let t = c.clone(); let coef = mulm(d, powm(bb, p - 2, p), p);
            for j in m..=n { c[j] = (c[j] + p - mulm(coef, b[j - m], p)) % p; } l = i + 1 - l; b = t; bb = d; m = 1; }
        else { let coef = mulm(d, powm(bb, p - 2, p), p); for j in m..=n { c[j] = (c[j] + p - mulm(coef, b[j - m], p)) % p; } m += 1; } }
    l
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let p: u64 = a[2].parse().unwrap();
    let margin: usize = a.get(3).map(|x| x.parse().unwrap()).unwrap_or(10);
    let txt = std::fs::read_to_string(&a[1]).unwrap();
    let mut u: Vec<u64> = txt.lines().filter(|l| !l.trim().is_empty()).map(|l| { let v: u128 = l.split_whitespace().nth(1).unwrap().parse().unwrap(); (v % p as u128) as u64 }).collect();
    if let Some(mx) = a.get(4) { let mx: usize = mx.parse().unwrap(); u.truncate(mx + 1); }
    let nn = u.len() - 1; // u_0..u_N
    println!("file {} p {} terms 0..{} margin {}", a[1], p, nn, margin);
    let l = bm(&u, p);
    println!("[rational] Berlekamp-Massey linear complexity L = {} from {} terms (a rational series of linear complexity <= {} would have been found)", l, nn + 1, (nn + 1) / 2);
    // algebraic
    let mut pw: Vec<Vec<u64>> = vec![{ let mut o = vec![0u64; nn + 1]; o[0] = 1; o }];
    let maxe = 12;
    for _ in 1..=maxe { let prev = pw.last().unwrap(); let mut r = vec![0u64; nn + 1];
        for i in 0..=nn { if prev[i] == 0 { continue; } for j in 0..=nn - i { r[i + j] = (r[i + j] + mulm(prev[i], u[j], p)) % p; } } pw.push(r); }
    let eqs = nn + 1;
    for e in 1..=maxe { let dmax = (eqs - margin) / (e + 1); if dmax < 1 { break; } let d = dmax - 1;
        let unk = (e + 1) * (d + 1);
        let m: Vec<Vec<u64>> = (0..eqs).map(|n| { let mut row = vec![]; for i in 0..=e { for j in 0..=d { row.push(if n >= j { pw[i][n - j] } else { 0 }); } } row }).collect();
        let rk = rank(m, p);
        println!("[algebraic] deg_F <= {:2}, deg_x <= {:3}: unknowns {:4}, equations {:4}, rank {:4} -> {}", e, d, unk, eqs, rk, if rk == unk { "EXCLUDED" } else { "KERNEL FOUND (check held-out terms)" });
    }
    // D-finite ODE form: coefficient of x^n in x^j F^{(i)} is (n-j+1)...(n-j+i) u_{n-j+i}
    for r in 0..=10usize { let eqs = nn + 1 - r; if eqs <= margin { break; } let dmax = (eqs - margin) / (r + 1); if dmax < 1 { break; } let d = dmax - 1;
        let unk = (r + 1) * (d + 1);
        let m: Vec<Vec<u64>> = (0..eqs).map(|n| { let mut row = vec![]; for i in 0..=r { for j in 0..=d {
            if n < j { row.push(0); continue; } let base = n - j; let mut f = 1u64; for t in 1..=i { f = mulm(f, (base + t) as u64 % p, p); }
            row.push(mulm(f, u[base + i], p)); } } row }).collect();
        let rk = rank(m, p);
        println!("[D-finite ODE] order <= {:2}, poly degree <= {:3}: unknowns {:4}, equations {:4}, rank {:4} -> {}", r, d, unk, eqs, rk, if rk == unk { "EXCLUDED" } else { "KERNEL FOUND (check held-out terms)" });
    }
    for r in 1..=40usize { let eqs = nn + 1 - r; if eqs <= margin { break; } let dmax = (eqs - margin) / (r + 1); if dmax < 1 { break; } let d = dmax - 1;
        let unk = (r + 1) * (d + 1);
        let m: Vec<Vec<u64>> = (0..eqs).map(|n| { let mut row = vec![]; for i in 0..=r { let mut nj = 1u64; for _j in 0..=d { row.push(mulm(nj, u[n + i], p)); nj = mulm(nj, n as u64 % p, p); } } row }).collect();
        let rk = rank(m, p);
        if r <= 12 || r % 4 == 0 { println!("[P-recursive] order <= {:2}, degree <= {:3}: unknowns {:4}, equations {:4}, rank {:4} -> {}", r, d, unk, eqs, rk, if rk == unk { "EXCLUDED" } else { "KERNEL FOUND (check held-out terms)" }); }
    }
}
