# gamma_cone

Programs and data for the preprint `paper/journal/gamma.tex` (the rotation
subgroup Gamma = <a, nu> of the generic right-triangle group: word metric,
cone theorem, full growth series). Rust, no external crates.

Build:

    cargo build --release

The binaries are then in `target/release/`. Run the commands below from this
directory (`data/` is read by relative path).

## What each program checks

| program | checks | quick run |
|---|---|---|
| `verify_affine R` | generator identities (R_i^2 = 1, a = R2R0, nu = R0R1, every R_iR_j is a word in a, nu) and the update rules for the coordinates (s, k, x), by exact composition of affine maps over Z[t, 1/t] on the ball of radius R of Gamma (paper section 1) | `verify_affine 11` (prints spheres 1, 3, 6, ..., 2361) |
| `bfs R BUDGET_MB` | breadth-first search of Gamma to radius R in the affine representation; for every element compares the true length with the metric formula l(g) of Theorem `metric` (histogram of the difference; `[n]` means zero exceptions). Writes `bfs_out.txt` in the current directory | `bfs 22 1200` (seconds, about 100 MB). Radius 27, as in the paper: `bfs 27 2400`, about 1.1 GB peak; log in `data/bfs_radius27.log` |
| `count N [SECTOR] [P]` | sphere sizes u_0..u_N from the metric formula by the transfer recursion; SECTOR is `all`, `kpos`, `kzero`, `kneg` or `cone`; with a prime P, arithmetic mod P | `count 150 all > u.txt` and compare with `data/u150_exact.txt` (also `kpos`, `kzero`, `cone` against `data/*150_exact.txt`); `count 400 all 998244353` against `data/u400_mod998244353.txt` |
| `cmpmod EXACT MOD P` | the exact coefficients reduce mod P to the modular ones | `cmpmod data/u150_exact.txt data/u400_mod998244353.txt 998244353` |
| `assembly N DIR` | the resolvent formula of Theorem `assembly` (and the cone formula, Theorem `cone`(b)) as truncated power series mod 2^61-1, against the enumeration files in DIR | `assembly 150 data` (5 lines, all `mismatches 0`) |
| `guess FILE P [MARGIN] [MAXN]` | rational, algebraic, D-finite and P-recursive tests mod P (section 4 of the paper) | `guess data/u400_mod998244353.txt 998244353 10`, compare with `data/guess_u400_p998.txt`; `guess data/u150_exact.txt 2305843009213693951 4 27` against `data/guess_bfs27.txt` |
| `controls DIR` | writes the positive-control series (a rational series of linear complexity 12, Catalan, binom(2n,n)^2) to DIR; `guess` must find a relation for each | `mkdir ctl; controls ctl` then `guess ctl/ctl_rational.txt 2305843009213693951` (reports L = 12) |
| `bracket A1 A2 B [KT]` | exact integer arithmetic: sign of the partial sum k <= KT (default 14) of the series F_+ at x = A1/B and A2/B, with the tail bound 16 (1-q)^(KT+1) x^((KT+1)^2) (valid for q <= 1/3) checked in integers; prints `BRACKET` if F_+(A1/B) > 0 > F_+(A2/B) (Remark `growthnum` of the paper: the bracket for the first zero x_1, not used in any proof) | `bracket 564680417441 564680417442 1000000000000` (under a second) |
| `zeros XMAX` | double-precision numerics for section 6: zeros of the pole conditions (cone, symmetric and antisymmetric travel, bulk) on (0.05, XMAX), the first zeros of the series F_0, F_+, F_-, the values e_m and the pairing Pi at the zeros of F_+, and the dense check of gamma = c e_(2|phi|) | `zeros 0.997`, compare with `data/zeros_0997.txt` |

## Data

- `u150_exact.txt`, `kpos150_exact.txt`, `kzero150_exact.txt`, `cone150_exact.txt`: exact coefficients to n = 150 ("n value" per line).
- `u400_mod*.txt`: u_n mod 2^61-1, 10^18+3 and 998244353 to n = 400.
- `guess_*.txt`: outputs of `guess`; `ctl_*.txt`: outputs of `controls`.
- `zeros_0997.txt`: output of `zeros 0.997`.
- `bfs_radius27.log`: log of `bfs 27 2400`.

All outputs above were reproduced from this directory, except the radius-27
breadth-first search, which was rerun here only to radius 22.
