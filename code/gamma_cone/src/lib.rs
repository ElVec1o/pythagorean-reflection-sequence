// Gamma = <a, nu>, a: z -> t z + 1 - t, nu: z -> -z.
// Element g: z -> s t^k z + P(t), P(1) = 0, P = sum_j x_j (t^j - t^{j+1}).
// State (s, k, x) with x finitely supported ("lamp coordinates").
// Right multiplication (g o h):
//   g a      : k -> k+1, x_k     += s
//   g a^{-1} : k -> k-1, x_{k-1} -= s
//   g nu     : s -> -s
// (derived from the affine maps; re-checked symbolically in bin/verify_affine.rs)

pub const W: usize = 64; // window for x, index offset OFF
pub const OFF: i32 = 32;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct St {
    pub s: i8,
    pub k: i32,
    pub x: [i8; W], // x[j+OFF]
}

impl St {
    pub fn id() -> St { St { s: 1, k: 0, x: [0; W] } }
    #[inline]
    pub fn apply(&self, gen: u8) -> St {
        let mut h = *self;
        match gen {
            0 => { h.x[(h.k + OFF) as usize] += h.s; h.k += 1; }
            1 => { h.k -= 1; h.x[(h.k + OFF) as usize] -= h.s; }
            _ => { h.s = -h.s; }
        }
        h
    }
    pub fn supp(&self) -> Option<(i32, i32)> {
        let mut lo = None; let mut hi = None;
        for i in 0..W { if self.x[i] != 0 { if lo.is_none() { lo = Some(i as i32 - OFF); } hi = Some(i as i32 - OFF); } }
        match (lo, hi) { (Some(a), Some(b)) => Some((a, b)), _ => None }
    }
}

// ---- 128-bit encoding (bijective on the states we meet; asserted) ----
// header: s(1) | k+64 (7) | lo+64 (7) | len (6) | payload
// payload per entry: 0 -> "0"; v != 0 -> "1", sign, unary(|v|-1) of 1s, "0"
pub fn encode(g: &St) -> u128 {
    let mut code: u128 = 0; let mut nb: u32 = 0;
    let mut put = |b: u128, n: u32, code: &mut u128, nb: &mut u32| { *code |= b << *nb; *nb += n; };
    put(if g.s == 1 { 0 } else { 1 }, 1, &mut code, &mut nb);
    put((g.k + 64) as u128, 7, &mut code, &mut nb);
    match g.supp() {
        None => { put(64, 7, &mut code, &mut nb); put(0, 6, &mut code, &mut nb); }
        Some((lo, hi)) => {
            put((lo + 64) as u128, 7, &mut code, &mut nb);
            let len = (hi - lo + 1) as u128; assert!(len < 64);
            put(len, 6, &mut code, &mut nb);
            for j in lo..=hi {
                let v = g.x[(j + OFF) as usize] as i32;
                if v == 0 { put(0, 1, &mut code, &mut nb); } else {
                    put(1, 1, &mut code, &mut nb);
                    put(if v > 0 { 0 } else { 1 }, 1, &mut code, &mut nb);
                    let m = v.unsigned_abs() - 1;
                    for _ in 0..m { put(1, 1, &mut code, &mut nb); }
                    put(0, 1, &mut code, &mut nb);
                }
                assert!(nb <= 128, "encoding overflow");
            }
        }
    }
    code
}
pub fn decode(c: u128) -> St {
    let mut pos = 0u32;
    let mut get = |n: u32, pos: &mut u32| -> u128 { let v = (c >> *pos) & ((1u128 << n) - 1); *pos += n; v };
    let s = if get(1, &mut pos) == 0 { 1 } else { -1 };
    let k = get(7, &mut pos) as i32 - 64;
    let lo = get(7, &mut pos) as i32 - 64;
    let len = get(6, &mut pos) as i32;
    let mut x = [0i8; W];
    for j in lo..lo + len {
        if get(1, &mut pos) == 1 {
            let neg = get(1, &mut pos) == 1;
            let mut m = 1i32; while get(1, &mut pos) == 1 { m += 1; }
            x[(j + OFF) as usize] = if neg { -m as i8 } else { m as i8 };
        }
    }
    St { s, k, x }
}

// ---- relaxed length l_R (proved lower bound) ----
// tau_j = +1 for 0<=j<k, -1 for k<=j<0, else 0.  phi_j = (x_j + tau_j)/2.
// hull: smallest interval of vertices containing 0, k and both endpoints of every support edge.
// l_R = sum_{hull edges} w(x_j) + sum_v | phi_{v-1} - phi_v + [v=0] - [v=k][s=+1] |,  w(0)=2, w(x)=|x|.
#[inline]
pub fn tau(j: i32, k: i32) -> i32 { if k > 0 && j >= 0 && j < k { 1 } else if k < 0 && j >= k && j < 0 { -1 } else { 0 } }
pub fn hull(g: &St) -> (i32, i32) { // vertices [vlo, vhi]
    let (mut vlo, mut vhi) = (0.min(g.k), 0.max(g.k));
    if let Some((lo, hi)) = g.supp() { vlo = vlo.min(lo); vhi = vhi.max(hi + 1); }
    (vlo, vhi)
}
pub fn phi(g: &St, j: i32) -> i32 { let xj = g.x[(j + OFF) as usize] as i32; let t = tau(j, g.k); debug_assert!((xj + t) % 2 == 0); (xj + t) / 2 }
pub fn lr(g: &St) -> (i32, i32, i32) { // (l_R, edge part, vertex part)
    let (vlo, vhi) = hull(g);
    let mut e = 0; let mut v = 0;
    for j in vlo..vhi { let xj = g.x[(j + OFF) as usize] as i32; e += if xj == 0 { 2 } else { xj.abs() }; }
    for u in vlo..=vhi {
        let pl = if u - 1 >= vlo { phi(g, u - 1) } else { 0 };
        let pr = if u < vhi { phi(g, u) } else { 0 };
        let b = if u == 0 { 1 } else { 0 } - if u == g.k && g.s == 1 { 1 } else { 0 };
        v += (pl - pr + b).abs();
    }
    (e + v, e, v)
}
pub fn parity_ok(g: &St) -> bool {
    for j in -OFF..(W as i32 - OFF) { let xj = g.x[(j + OFF) as usize] as i32; if (xj + tau(j, g.k)).rem_euclid(2) != 0 { return false; } }
    true
}
