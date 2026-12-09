# gamma_pair_check

Exhaustive check of the growth series in the section "A generating set with
rational growth" of `paper/journal/gamma.tex` (Proposition `prop:rational`,
Corollary `cor:pair`). Rust, no external crates.

The program was written independently of `code/gamma_cone/` and of
`code/genset_check/` (no shared code), as a referee check of that section.

## What it does

Elements of `G = <R0, R1, R2>` are stored as exact affine maps
`z -> e t^k conj^d(z) + P(t)` with `P` in `Z[t, 1/t]` and `t` a formal unit with
`conj(t) = 1/t` (the generic case of the paper). Generators are built by
composition from `R0 z = conj z`, `R1 z = -conj z`, `R2 z = t conj z + 1 - t`:
`a = R2R0`, `nu = R0R1`, `b = nu a nu = R0R1R2R1`. The program asserts the
identities `R_i^2 = 1`, `R0 a R0 = a^-1`, `R0 nu R0 = nu`, `R0 b R0 = b^-1` and
`b(z) = tz - (1-t)`, then computes spheres by
`S_{n+1} = (S_n * gens) \ (S_n u S_{n-1})` and compares them with the closed
forms of the paper.

| argument | group, generating set | compared with |
|---|---|---|
| `H` | `Gamma^+ = <a, b>`, `S0 = {a^+-1, b^+-1}` | `sigma_H` |
| `Gamma_Sprime` | `Gamma`, `S' = {a^+-1, b^+-1, nu}` | `(1+z) sigma_H` |
| `Gamma_S` | `Gamma`, `S = {a^+-1, nu}` | `u_0..u_16` of the paper (Section `sec:counts`) |
| `G_SR0` | `G`, `{a^+-1, nu, R0}` | `(1+z) U` |
| `G_alt` | `G`, `{a^+-1, b^+-1, nu, R0}` | `(1+z)^2 sigma_H` |
| `G_p2a` | `G`, `{R0, R1, R0R1, a^+-1, b^+-1}` (paper2a `prop:rationalgenset`) | `(1+3z) sigma_H` |

with `sigma_H = (1-z^2)^4 (1+2z-z^2) / ((1-4z^2+z^4)^2 (1-2z-z^2))`.

For `H` and `Gamma_Sprime` it also asserts, on every element of the ball, that
`P(1) = 0`, that `x_j` is odd exactly on the travel edges, that the edge-sum
formula of the proof of `prop:rational` equals the breadth-first distance, and
that `|h nu| = |h|_{S0} + 1` for the elements with `s = -1`.

## Run

    cargo build --release
    ./target/release/gamma_pair_check H 14
    ./target/release/gamma_pair_check Gamma_Sprime 14
    ./target/release/gamma_pair_check Gamma_S 14
    ./target/release/gamma_pair_check G_SR0 14
    ./target/release/gamma_pair_check G_alt 12
    ./target/release/gamma_pair_check G_p2a 12

Sphere counts and `MATCH=true/false` go to stdout, progress to stderr. The
program has no internal memory guard; the recorded runs were made one at a
time under an external cap of 1200 MB and 600 s, with peak resident memory
215 MB (radius 14). Larger radii grow by a factor of about 2.5 per step.

## Recorded output (`data/`)

`out_<set>_r<radius>.txt` is stdout, `err_<set>_r<radius>.txt` is stderr
(with the `/usr/bin/time -l` summary). All six runs print `MATCH=true`:

- `H`, radius 14: 1, 4, 12, 36, 100, 276, 724, 1908, 4856, 12436, 31084, 78132, 193068, 479236, 1175348
- `Gamma_Sprime`, radius 14: 1, 5, 16, 48, 136, 376, 1000, 2632, 6764, 17292, 43520, 109216, 271200, 672304, 1654584
- `Gamma_S`, radius 14: 1, 3, 6, 12, 24, 48, 96, 185, 356, 673, 1268, 2361, 4392, 8091, 14892
- `G_SR0`, radius 14: 1, 4, 9, 18, 36, 72, 144, 281, 541, 1029, 1941, 3629, 6753, 12483, 22983
- `G_alt`, radius 12: 1, 6, 21, 64, 184, 512, 1376, 3632, 9396, 24056, 60812, 152736, 380416
- `G_p2a`, radius 12: 1, 7, 24, 72, 208, 576, 1552, 4080, 10580, 27004, 68392, 171384, 427464

The edge-sum and `|h nu|` assertions held on all 1,977,220 non-identity elements
of the `S0`-ball and all 2,779,093 non-identity elements of the `S'`-ball of
radius 14.
