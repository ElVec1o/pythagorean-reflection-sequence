// q35 -- exact checks for Bodart, arXiv:2507.13203, Question 3.5.
//
// G_I = < a, t, z | a^2 = z^2 = [a,z] = [t,z] = 1, [a, t^h a t^-h] = z^{[h in I]} >,
// S' = {a, t, t^-1, z}.  Element = (A, p, eps): A finite set of lit lamps,
// p in Z the lamplighter position, eps the central bit, written as
//   (prod_{i in A, increasing} a_i) z^eps t^p,   a_i = t^i a t^-i.
//
// Subcommands
//   bfs <Ispec> <n>      exact BFS of the Cayley graph to radius n; compares every
//                        element with the closed word-length formula (Theorem A).
//   series <Ispec> <N>   r(n) = #rigid (A,p) of lamplighter length n, n <= N, via the
//                        decomposition R = 2x T^2/(1-x-x^2) + Q; Berlekamp-Massey.
//   flip <Ispec> <N> <d> r_I(n) - r_{I xor {d}}(n), n <= N.
//   closed _ <N>         the two closed forms of the note (I empty, I = Z minus 0)
//                        against the decomposition, to degree N.
//
// Ispec: parts joined by '+', XORed together.  Parts:
//   empty | all | mod:P:r1,r2,.. | set:d1,d2,.. | pow2 | sq | tm | fact | rand:seed
//
// Memory guard is inside the program (MAX_ENTRIES).

use std::collections::HashMap;
use std::env;
use std::process::exit;

const DMAX: usize = 140;
const OFF: i32 = 32;
const MAX_ENTRIES: usize = 12_000_000; // hard guard: abort above this many stored states

fn parse_i(spec: &str) -> Vec<bool> {
    let mut v = vec![false; DMAX + 1];
    for part in spec.split('+') {
        let f: Vec<&str> = part.split(':').collect();
        let mut w = vec![false; DMAX + 1];
        match f[0] {
            "empty" => {}
            "all" => {
                for d in 1..=DMAX {
                    w[d] = true
                }
            }
            "mod" => {
                let p: usize = f[1].parse().unwrap();
                let rs: Vec<usize> = f[2].split(',').map(|s| s.parse().unwrap()).collect();
                for d in 1..=DMAX {
                    if rs.contains(&(d % p)) {
                        w[d] = true
                    }
                }
            }
            "set" => {
                for s in f[1].split(',') {
                    let d: usize = s.parse().unwrap();
                    if d >= 1 && d <= DMAX {
                        w[d] = true
                    }
                }
            }
            "pow2" => {
                let mut d = 1;
                while d <= DMAX {
                    w[d] = true;
                    d *= 2
                }
            }
            "sq" => {
                let mut k = 1;
                while k * k <= DMAX {
                    w[k * k] = true;
                    k += 1
                }
            }
            "fact" => {
                let mut k = 1;
                let mut d = 1;
                while d <= DMAX {
                    w[d] = true;
                    k += 1;
                    d *= k
                }
            }
            "tm" => {
                for d in 1..=DMAX {
                    w[d] = (d.count_ones() & 1) == 1
                }
            }
            "rand" => {
                let mut s: u64 = f[1].parse().unwrap();
                for d in 1..=DMAX {
                    s ^= s << 13;
                    s ^= s >> 7;
                    s ^= s << 17;
                    w[d] = (s >> 20) & 1 == 1
                }
            }
            _ => {
                eprintln!("bad Ispec part {}", part);
                exit(2)
            }
        }
        for d in 1..=DMAX {
            v[d] ^= w[d]
        }
    }
    v
}

// ---------- closed formula (Theorem A) ----------

fn positions(a: u64) -> Vec<i32> {
    let mut v = Vec::new();
    let mut m = a;
    while m != 0 {
        let b = m.trailing_zeros() as i32;
        v.push(b - OFF);
        m &= m - 1;
    }
    v
}

fn lamp_len(a: u64, p: i32) -> i32 {
    let pos = positions(a);
    let mut lo = 0.min(p);
    let mut hi = 0.max(p);
    if let Some(&x) = pos.first() {
        lo = lo.min(x)
    }
    if let Some(&x) = pos.last() {
        hi = hi.max(x)
    }
    pos.len() as i32 + 2 * (hi - lo) - p.abs()
}

fn rigid(ini: &[bool], a: u64, p: i32) -> bool {
    let pos = positions(a);
    let cl = |i: i32| -> bool {
        pos.iter().filter(|&&j| j < i && ini[(i - j) as usize]).count() & 1 == 1
    };
    let cr = |i: i32| -> bool {
        pos.iter().filter(|&&j| j > i && ini[(j - i) as usize]).count() & 1 == 1
    };
    let (lcut, rcut) = if p >= 0 { (0, p) } else { (p, 0) };
    // lamps <= lcut must have cl = 0 ; lamps >= rcut must have cr = 0
    for &i in &pos {
        if i <= lcut && cl(i) {
            return false;
        }
        if i >= rcut && cr(i) {
            return false;
        }
    }
    if p == 0 {
        let mut e = 0;
        for (x, &i) in pos.iter().enumerate() {
            for &j in &pos[x + 1..] {
                if ini[(j - i) as usize] {
                    e ^= 1
                }
            }
        }
        if e == 1 {
            return false;
        }
    }
    true
}

// ---------- BFS ----------

fn bfs(ini: &[bool], n: usize) {
    // imask[d] bit: used to compute parity #{ j in A, j > p, j - p in I }
    let mut map: HashMap<(u64, i8), [u8; 2]> = HashMap::new();
    let mut frontier: Vec<(u64, i8, u8)> = vec![(0, 0, 0)];
    map.insert((0, 0), [0, 255]);
    let mut sphere = vec![0u64; n + 1];
    sphere[0] = 1;
    let above = |a: u64, p: i32| -> u8 {
        let mut c = 0u8;
        let mut m = a;
        while m != 0 {
            let j = m.trailing_zeros() as i32 - OFF;
            if j > p && ini[(j - p) as usize] {
                c ^= 1
            }
            m &= m - 1;
        }
        c
    };
    for r in 1..=n {
        let mut next: Vec<(u64, i8, u8)> = Vec::new();
        for &(a, p, e) in &frontier {
            let pi = p as i32;
            let nb = [
                (a ^ (1u64 << (pi + OFF)), p, e ^ above(a, pi)),
                (a, p + 1, e),
                (a, p - 1, e),
                (a, p, e ^ 1),
            ];
            for &(a2, p2, e2) in &nb {
                let ent = map.entry((a2, p2)).or_insert([255, 255]);
                if ent[e2 as usize] == 255 {
                    ent[e2 as usize] = r as u8;
                    next.push((a2, p2, e2));
                }
            }
            if map.len() > MAX_ENTRIES {
                eprintln!("MEMORY GUARD: {} states at radius {}, abort", map.len(), r);
                exit(3);
            }
        }
        sphere[r] = next.len() as u64;
        frontier = next;
    }
    // compare with the formula on every (A,p) with lamp_len <= n-1
    let mut checked = 0u64;
    let mut bad = 0u64;
    let mut rig = vec![0u64; n + 1];
    let mut sig = vec![0u64; n + 1];
    for (&(a, p), d) in &map {
        let l = lamp_len(a, p as i32);
        let mn = d[0].min(d[1]) as i32;
        let mx = d[0].max(d[1]) as i32;
        if mn != l {
            bad += 1;
            if bad < 10 {
                println!("BAD min: A={:?} p={} d={:?} l={}", positions(a), p, d, l);
            }
            continue;
        }
        if (l as usize) <= n {
            sig[l as usize] += 1;
        }
        if (l as usize) < n {
            let rg = rigid(ini, a, p as i32);
            let want = if rg { l + 1 } else { l };
            checked += 1;
            if mx != want {
                bad += 1;
                if bad < 10 {
                    println!("BAD max: A={:?} p={} d={:?} l={} rigid={}", positions(a), p, d, l, rg);
                }
            }
            if rg {
                rig[l as usize] += 1
            }
        }
    }
    println!("sphere {:?}", sphere);
    println!("lamplighter-sphere {:?}", sig);
    println!("rigid(n<{}) {:?}", n, &rig[..n]);
    // identity s(n) = 2 sigma(n) - r(n) + r(n-1) for n < n
    let mut idok = true;
    for k in 1..n {
        let lhs = sphere[k] as i64;
        let rhs = 2 * sig[k] as i64 - rig[k] as i64 + rig[k - 1] as i64;
        if lhs != rhs {
            idok = false
        }
    }
    println!(
        "states={} checked={} mismatches={} identity_ok={}",
        map.len(),
        checked,
        bad,
        idok
    );
    if bad != 0 || !idok {
        exit(1)
    }
}

// ---------- series via decomposition ----------

struct RSets {
    // by weight: (B mask (bit i = position i), cross mask)
    by_w: Vec<Vec<(u64, u64)>>,
}

fn enum_rigid(ini: &[bool], nmax: usize) -> RSets {
    let mut by_w: Vec<Vec<(u64, u64)>> = vec![Vec::new(); nmax + 1];
    by_w[0].push((0, 0));
    // down[j] = mask of positions i < j with j - i in I
    // cross[i] = mask of positions j >= 1 with i + j in I  (i >= 1)
    let mmax = nmax / 2 + 1;
    assert!(mmax < 63);
    let mut down = vec![0u64; mmax + 1];
    let mut cross = vec![0u64; mmax + 1];
    for j in 0..=mmax {
        for i in 0..j {
            if ini[j - i] {
                down[j] |= 1 << i
            }
        }
        if j >= 1 {
            for k in 1..=mmax {
                if ini[j + k] {
                    cross[j] |= 1 << k
                }
            }
        }
    }
    let mut total = 0usize;
    for m in 0..=mmax {
        if 1 + 2 * m > nmax {
            break;
        }
        // iterative DFS: (next position to decide (i+1), B, S (parity mask), X (cross mask), size)
        let mut stack: Vec<(usize, u64, u64, u64, usize)> = vec![(m, 1u64 << m, down[m], cross[m], 1)];
        while let Some((i, b, s, x, k)) = stack.pop() {
            let w = k + 2 * m;
            if i == 0 {
                by_w[w].push((b, x));
                total += 1;
                if total > MAX_ENTRIES {
                    eprintln!("MEMORY GUARD in enum_rigid");
                    exit(3);
                }
                continue;
            }
            let pos = i - 1;
            stack.push((pos, b, s, x, k));
            if (s >> pos) & 1 == 0 && w + 1 <= nmax {
                stack.push((pos, b | (1 << pos), s ^ down[pos], x ^ cross[pos], k + 1));
            }
        }
    }
    RSets { by_w }
}

fn series(ini: &[bool], nmax: usize) -> Vec<i128> {
    let rs = enum_rigid(ini, nmax + 1);
    let tau: Vec<i128> = (0..=nmax).map(|w| rs.by_w[w].len() as i128).collect();
    // T^2
    let mut t2 = vec![0i128; nmax + 1];
    for i in 0..=nmax {
        for j in 0..=nmax - i {
            t2[i + j] += tau[i] * tau[j]
        }
    }
    // x/(1-x-x^2)
    let mut fib = vec![0i128; nmax + 2];
    fib[1] = 1;
    for i in 2..=nmax {
        fib[i] = fib[i - 1] + fib[i - 2]
    }
    let mut r = vec![0i128; nmax + 1];
    for n in 0..=nmax {
        for k in 0..=n {
            r[n] += 2 * t2[k] * fib[n - k]
        }
    }
    // Q: pairs agreeing on 0, cross parity even; weight w1 + w2 - [0 in B]
    for w1 in 0..=nmax + 1 {
        for w2 in 0..=nmax + 1 {
            if w1 + w2 > nmax + 1 {
                break;
            }
            let mut c0 = 0i128;
            let mut c1 = 0i128;
            for &(b1, x1) in &rs.by_w[w1] {
                let z1 = b1 & 1;
                for &(b2, _) in &rs.by_w[w2] {
                    if (b2 & 1) != z1 {
                        continue;
                    }
                    if ((x1 & b2 & !1u64).count_ones() & 1) == 0 {
                        if z1 == 1 {
                            c1 += 1
                        } else {
                            c0 += 1
                        }
                    }
                }
            }
            if w1 + w2 <= nmax {
                r[w1 + w2] += c0
            }
            if w1 + w2 >= 1 && w1 + w2 - 1 <= nmax {
                r[w1 + w2 - 1] += c1
            }
        }
    }
    r
}


// ---------- closed forms (truncated integer power series) ----------
fn pmul(a: &[i128], b: &[i128], n: usize) -> Vec<i128> {
    let mut c = vec![0i128; n + 1];
    for i in 0..a.len().min(n + 1) {
        for j in 0..b.len() {
            if i + j > n {
                break;
            }
            c[i + j] += a[i] * b[j]
        }
    }
    c
}
fn pdiv(a: &[i128], q: &[i128], n: usize) -> Vec<i128> {
    assert!(q[0] == 1);
    let mut c = vec![0i128; n + 1];
    for i in 0..=n {
        let mut v = if i < a.len() { a[i] } else { 0 };
        for j in 1..q.len().min(i + 1) {
            v -= q[j] * c[i - j]
        }
        c[i] = v
    }
    c
}
fn closed(n: usize) {
    let fibd = [1i128, -1, -1];
    // I = empty: (1-x^2)^2 (1+x)(1+x+x^2) / ((1-x^2-x^3)^2 (1-x-x^2))
    let num = pmul(&pmul(&[1, 0, -2, 0, 1], &[1, 1], 20), &[1, 1, 1], 20);
    let d1 = [1i128, 0, -1, -1];
    let e = pdiv(&pdiv(&pdiv(&num, &d1, n), &d1, n), &fibd, n);
    let ok_e = e == series(&parse_i("empty"), n);
    // I = all: 2x(1+x-x^2)^2/((1-x^2)^2(1-x-x^2)) + (1+x-x^2+x^3)/(1-x^2)
    let t = [1i128, 1, -1];
    let num = pmul(&pmul(&t, &t, 20), &[0, 2], 20);
    let d2 = [1i128, 0, -1];
    let mut a = pdiv(&pdiv(&pdiv(&num, &d2, n), &d2, n), &fibd, n);
    let b = pdiv(&[1, 1, -1, 1], &d2, n);
    for i in 0..=n {
        a[i] += b[i]
    }
    let ok_a = a == series(&parse_i("all"), n);
    println!("closed form I=empty matches to degree {}: {}", n, ok_e);
    println!("closed form I=all   matches to degree {}: {}", n, ok_a);
    if !(ok_e && ok_a) {
        exit(1)
    }
}

const PR: u128 = 2305843009213693951; // 2^61 - 1
fn pw(mut b: u128, mut e: u128) -> u128 {
    let mut r = 1u128;
    b %= PR;
    while e > 0 {
        if e & 1 == 1 {
            r = r * b % PR
        }
        b = b * b % PR;
        e >>= 1
    }
    r
}
fn bm(s: &[u128]) -> usize {
    let mut c = vec![1u128];
    let mut b = vec![1u128];
    let mut l = 0usize;
    let mut m = 1usize;
    let mut bb = 1u128;
    for n in 0..s.len() {
        let mut d = 0u128;
        for i in 0..=l.min(c.len() - 1) {
            d = (d + c[i] * s[n - i]) % PR
        }
        if d == 0 {
            m += 1
        } else {
            let t = c.clone();
            let coef = d * pw(bb, PR - 2) % PR;
            if c.len() < b.len() + m {
                c.resize(b.len() + m, 0)
            }
            for i in 0..b.len() {
                c[i + m] = (c[i + m] + PR - coef * b[i] % PR) % PR
            }
            if 2 * l <= n {
                l = n + 1 - l;
                b = t;
                bb = d;
                m = 1
            } else {
                m += 1
            }
        }
    }
    l
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 4 {
        eprintln!("usage: q35 bfs|series|closed|flip <Ispec> <n> [d]");
        exit(2)
    }
    let ini = parse_i(&args[2]);
    let n: usize = args[3].parse().unwrap();
    let ishow: Vec<usize> = (1..=30).filter(|&d| ini[d]).collect();
    println!("I cap [1,30] = {:?}", ishow);
    match args[1].as_str() {
        "bfs" => {
            assert!(n <= 28);
            bfs(&ini, n)
        }
        "series" => {
            let r = series(&ini, n);
            println!("r {:?}", r);
            let par: String = r.iter().map(|x| if x & 1 == 1 { '1' } else { '0' }).collect();
            println!("r mod 2: {}", par);
            let s: Vec<u128> = r.iter().map(|&x| (x as u128) % PR).collect();
            let l = bm(&s);
            println!(
                "BM linear complexity {} from {} terms ({})",
                l,
                s.len(),
                if 2 * l + 4 <= s.len() { "recurrence overdetermined" } else { "NOT determined" }
            );
        }
        "closed" => closed(n),
        "flip" => {
            let d: usize = args[4].parse().unwrap();
            let mut jn = ini.clone();
            jn[d] ^= true;
            let r1 = series(&ini, n);
            let r2 = series(&jn, n);
            let diff: Vec<i128> = r1.iter().zip(r2.iter()).map(|(a, b)| a - b).collect();
            println!("r_I - r_(I xor d): {:?}", diff);
        }
        _ => exit(2),
    }
}
