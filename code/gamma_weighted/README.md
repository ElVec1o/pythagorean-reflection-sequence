# gamma_weighted

Programs for the preprint `paper/journal/gamma_weighted.tex` (weighted growth
series of the lamplighter-type group Gamma and the free-chain turning-cost
model). Rust, no external crates. Each folder is its own Cargo project:

    cd <folder> && cargo build --release

Recorded outputs (`out.txt`, `*_out.txt`, `output_b28.txt`) are the runs cited
in the paper's status lines. Source comments use internal working names for the
checks (step, scout, review); they refer to the same Definitions and Lemmas.

| Folder | What it checks |
|---|---|
| `weighted_dijkstra` | weighted Dijkstra on Gamma, every element vs c_a E + c_nu V (7 weight pairs) |
| `freechain_enum` | brute-force enumeration of the free chain vs the transfer-matrix series to x^40 |
| `operator_checks` | dense/tridiagonal determinants, poles, residues and pairings (`runA/B/D/F.sh`) |
| `scan` | pole scan over 180 parameter quadruples, sign criterion |
| `series_check` | weighted assembly series vs Dijkstra spheres; rational closed form (reads `../weighted_dijkstra/out.txt`, run from `series_check/`) |
| `referee_ab`, `referee_cd` | independent re-checks made during the two reviews (incl. Theorem 42(5) by Dijkstra over {a, b, nu}) |

All runs are small (seconds to a few minutes, well under 1 GB of memory).
