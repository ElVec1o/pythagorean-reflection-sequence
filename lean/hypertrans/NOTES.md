# Lean formalisation of `paper/hypertrans.tex`

Lean v4.30.0, Mathlib c5ea003 and the M3 files, all read-only from `certify_run/lean` (`with_mathlib`).
Build everything: `./build_all.sh` (one Lean at a time, 3000 MB cap, about eight minutes). Single files:
`./build.sh File.lean`; `./show.sh` is the same with filtered output. `.olean/` can be deleted.

No `sorry`, no `native_decide`, no added axioms. Every `#print axioms` gives
`propext, Classical.choice, Quot.sound`.

## Main results

- `HT.growthSeriesC_hypertranscendental` (SF11): for `zeta` in C, `|zeta| = 1`, transcendental, the growth series
  `M3Port.EvalZeta.growthSeriesC zeta` satisfies no algebraic differential equation. No other hypothesis. The series
  is defined by least word length over the maps of C that are products of three reflections, so the paper's
  "transfer model" (Theorem 4.1) is not assumed: `M3Port.EvalZeta.growthSeriesC_eq` supplies it.
- `HT.companion_hypertranscendental` (SF11): the same for the companion `V = W(x, 1)`.
- `HT.isClosedU_growth` (SF11): `HT.IsClosedU` for the growth series over any field of characteristic 0.
- `HT.growthSeriesC_powIndep` (SF12): for the same `zeta`, with `U` the growth series over C, the series `U(x^k)`,
  `U(-x^k)`, `k` odd and positive, and all their derivatives are algebraically independent over `C(x)`.
- `HT.companion_powIndep` (SF12): the same for the companion `V`. See "Theorem M2" below; Theorem D of the paper.
- `HT.growthSeriesC_no_recurrence`, `HT.growthSeriesC_noRec` (SF13): for the same `zeta`, the coefficients `u_n` of the growth
  series satisfy no equation `P(n, u_n, ..., u_{n+r}) = 0`, `P` a nonzero complex polynomial. `HT.companion_noRec` (SF13): the
  same for `V`. See "Theorem R'" below; Theorem E of the paper.
- `HT.prodS_hypertranscendental`, `HT.lambert_hypertranscendental'`, `HT.Fm_hypertranscendental`, `HT.theoremD`,
  `HT.prodS_inv_pow_indep`, `HT.lambert_pow_indep`, `HT.wreath_nat` (closed form only, see below).

`Hypertranscendental f`: no nonzero polynomial in `f, f', f'', ...` with coefficients in `L[q]` vanishes. By
`Hypertranscendental.ratFunc` this is the same with coefficients in `L(q)`.
`GoodParam a`: `a` is rational, nonzero, with numerator not `1` or `-1`; or `a` is transcendental over Q.

## Every numbered statement of the paper

"yes" = proved as stated up to the encoding described below. "part" = the listed part only.

| Paper (label) | | Lean | Missing / remarks |
|---|---|---|---|
| Theorem 1 (`main:P`) | part | `prodS_hypertranscendental`, `lambert_hypertranscendental'` | `a` with `GoodParam a`. Not: `a = 1/n`, irrational algebraic non-units |
| Theorem 2 (`main:U`) | yes | `growthSeriesC_hypertranscendental` | the transfer model is not assumed. Stated for the maps of C, see `Wuniv` |
| Theorem 3 (`main:wreath`) (i) | no | | Parry formula: the wreath-product word length was not attempted |
| Theorem 3 (ii) | no | `wreath_even_hypertranscendental` | proved for the closed form; not linked to the group |
| Lemma `lem:DA` (a) | no | | only constant factors: `Hypertranscendental.of_smul` |
| Lemma `lem:DA` (b) | yes | `Hypertranscendental.of_evenPart` | |
| Lemma `lem:R`, Lemma `lem:iota`, two definitions | no | `Rel.dvd`, `isUnit_xpand`, `ExpandsMod.unique` | the rings R, E_c and the map iota_c are not built; `ExpandsMod` states their content modulo `pi^mu` |
| Lemma `lem:generic` | part | `exists_content`, `eventually_unit_value` | in the form used by the proof |
| Remarks `rem:laurent` (2.7), `rem:termwise` (2.11), `rem:generic` (4.8), `rem:kappaone` (5.13), `rem:isosceles` (6.3) | no | | |
| Theorem `thm:A` | yes | `theoremA`, `theoremA_general`; passage to C: `Hypertranscendental.transfer` | |
| Theorem `thm:Aprime` (2.9) | yes | `theoremA'`, `theoremA'_general`; for `D = 1`: `criterion_simple` | |
| Theorem `thm:D` (2.10) | yes | `theoremD`; passage to C: `DiffIndep.transfer` | |
| Proposition `prop:B` (3.1) | part | `propB` | over O (passage to C by `Hypertranscendental.transfer`), only for points that are roots of unity of odd order (`RootPlace`), which is all the paper uses |
| Corollary `cor:Phi` (3.2) | part | `phi_hypertranscendental` | `GoodParam`; irrational algebraic `lambda` missing (at a place: `phi_place`) |
| Lemma `lem:theta` | no | | theta function and Eisenstein equations; this is why `a = 1/n` is missing |
| Theorem `thm:Pa` (3.4) (i) | no | | classical |
| Theorem `thm:Pa` (3.4) (ii) | part | `prodS_hypertranscendental`, `prodS_inv_hypertranscendental`, `prod_two_complex` | `GoodParam` |
| Corollary `cor:lambert` (3.5) | part | `lambert_hypertranscendental'`, `lambert_place` | `j = 0`, `GoodParam` |
| Corollary `cor:classes` (3.6) (i) | no | | class-number generating functions; needs `lem:DA` (a) and eta-type equations |
| Corollary `cor:classes` (3.6) (ii) | part | `phi_pow_indep`, `prodS_inv_pow_indep`, `lambert_pow_indep` | `a_i = b^(e_i)`, `GoodParam b`, `e_i >= 1` strictly increasing, any linearly ordered index set. Not: general valuations, algebraically independent `a_i`, class numbers |
| Lemma `lem:staircase` (3.7), Corollary `cor:staircase` (3.8) | no | | not attempted |
| Theorem `thm:model` (4.1) | yes, for M3's array | `M3Port.EvalZeta.growthSeriesC_eq` | earlier work, used here. The array is M3's `W_+ + W_- + W_0`; that it equals the displayed formula of the paper is not a Lean statement |
| Theorem `thm:scalar` (4.2) | yes, for M3's array | `Tr.scalar`, `Tr.master` (any substitution `y`); `closedU_arr`, `closedV_arr` | for M3's array, same remark. `Tr.scalar` with `genTr` is generic `y` |
| Lemma `lem:Fm` (4.3) | yes | `FP_place`, `FF_place` | |
| Corollary `cor:Fm` (4.4) | yes | `Fm_hypertranscendental` | every `m >= -1` |
| Lemma `lem:mod2` (4.5) | part | `XV_eq`, `XU_eq` | identities behind it, in the variables `F_m = 1 + 2 F'_m` |
| Lemma `lem:resU` (4.6) | part | `PhiS_place` (inside the proof), `pair_residues` | the pole is simple modulo the stated power of 2 and its residue has the stated valuation; the printed residue is not a separate statement |
| Theorem `thm:U` (4.7) | yes, for M3's array | `U_arr_hypertranscendental`, `V_arr_hypertranscendental`; for any series with the closed form: `U_hypertranscendental`, `V_hypertranscendental` | |
| Theorem `thm:metric` (5.1) | no | | proved by hand in section 5.1 of the paper; a Lean proof of the same statement is `lean/GammaMetric.lean` (`wordLength_eq_ell`, `metric_affine`) in the repository right-triangle-growth-nondfinite, not used here |
| Lemma `lem:lower` (5.2), Propositions `prop:label` (5.3), `prop:assembly` (5.4) | no | | group side of the wreath product, not started |
| Theorem `thm:closed` (5.5) | no | | that the resolvent `UU_kappa` equals the closed form. The closed form is `UUcl` |
| Lemma `lem:X` (5.6) | part | `taylor_X`, `Xi1_coeff` | what the residue computation uses |
| Lemma `lem:rhopoles` (5.7) | part | `rp_pole`, `rho_local` | all but the value of `pi_{N-1}`, which is only shown to be a unit |
| Lemma `lem:Theta` (5.8) | part | `Xi1_coeff`, `Xi1_ne` | the coefficient of `x^3`, hence `g_kappa != 0`; not the formula for `Theta_0` |
| Proposition `prop:residue` (5.9) | part | `loc_reg`, `residue_value` | summed over `j`, as used |
| Theorem `thm:UU` (5.10) | part | `wreath_even_hypertranscendental`, `wreath_hypertranscendental`, `wreath_nat` | for `UUcl`, not for the resolvent |
| Lemma `lem:evengroup` (5.11) | no | | |
| Corollary `cor:Gamma5` (5.12) | no | | its proof uses `isClosedU_growth` and `growthSeriesC_eq` |
| Questions | - | | |
| Appendix `lem:bulk` (A.1) | yes | `Tr.bulk_sol`, `Tr.S1_sol`, `Tr.B0_sol`, `Tr.B0z_sol` | |
| Appendix `lem:lambda` (A.2) | yes | `Tr.lamV_sol` | |
| Appendix `lem:rho0` (A.3), `lem:TPhi` (A.4) | other | `Tr.GV_eq`, `Tr.GV_sol` | replaced by the explicit solution of the travel system |
| Appendix `lem:N2` (A.5) and the final sums | other | `Tr.W0_sol`, `Tr.VV_step`, `Tr.VV_zero` | replaced by a telescoping certificate |

## The scalar formula (SF1 to SF11)

Follows an internal plan. Its linking arguments were checked by hand and
then by Lean; none is false. SF2 `q`-adic sums, uniqueness, telescoping; SF1 substitutions of a two-variable array;
SF3 the ladder of `F_m`; SF4 bulk vector; SF5 `E`, `mu`, `lambda`, travel system; SF6 its solution; SF6b certificate;
SF7 sector `k = 0`; SF8 the formula; SF9 `y = x^2` and `y = 1`; SF10 differential transcendence; SF11a, SF11 the link
to the growth series. SF11 contains proof terms only. Its imports alone take 2940 to 3030 MB, so under the 3000 MB
cap it is sometimes stopped by the memory guard; `build_all.sh` then tries it again (up to 8 times, same cap; also SF12 and SF13).

## Theorem M2 (HTPairs to SF12)

Statement and hand proof: an internal report, section 4.4. Theorem D of the paper. `HT.PowIndep H` (HTRatFunc) says: the
series `H(x^k)`, `H(-x^k)`, `k` odd and positive, and all their derivatives are algebraically independent over
`RatFunc K`, inside `K((x))`. It is proved for every series with the closed form (`U_powIndep`, `V_powIndep`, `K` any
field of characteristic 0), for M3's array (`U_arr_powIndep`, `V_arr_powIndep`), and for the growth series and its
companion over C (SF12). No step of the hand proof was found false. The class theorem M1 of the report is not
formalised; the proof does not need it.

| File | Content |
|---|---|
| HTPairs | `indep_pairs`: criterion for pairs of series, by a shear at the top exponent |
| HTSubst | `Rel.expand`, `PoleAt.expand`: expansions under `q -> q^k` (Lemma S of the report) |
| HTOddForms | the numerator of the odd section |
| HTPairRes | `pair_residues`: residues of `2H_0` and `2qH_1`, ratio `c^(n+1)` modulo 2 (formula (4.1) of the report) |
| HTPairPlace | `sec_indep`: `2H_0(q^k)` and `2q^k H_1(q^k)`, `k` odd, bounded, are differentially independent |
| HTPairX | `pair_transfer`: from `q` to `x` by a count; `U_pow_indep`, `V_pow_indep` with coefficients in `K[x]` |
| HTRatFunc | coefficients in `K(x)`; `PowIndep` |
| SF12a, SF12 | the array; the growth series. SF12 is proof terms only and has the memory problem of SF11 |

Differences from the report: `2qH_1` replaces `4H_1` (no division by `q`); the orders of the points are odd multiples
of a common multiple of the exponents, not that multiple times a prime.

## Theorem R' (HTRecCore to SF13)

Statement and hand proof: internal reports (N_sharpen, sections 2 and 3.3, and its review). Theorem E of the paper.
`HT.NoRec u` (HTRecField): for every nonzero `P` in `K[X][Y_0, Y_1, ...]` and every `m` there are `c`, `d > 0` with
`P(n, u_n, u_{n+1}, ...) != 0` for `n = c + dk + j`, all `k` and all `j < m`. Consequences: the zeros contain no tail of an
arithmetic progression (`NoRec.not_ap`), and the form with `P(X, Y_0, ..., Y_r)` (`NoRec.window`). Proved for every series with
the closed form (`U_noRec`, `V_noRec`, `K` any field of characteristic 0), for M3's array and over C (SF13a, SF13).

| File | Content |
|---|---|
| HTRecCore | integer sequences: `RecAt.step` (one step, R(i)), `RecGood.nondvd` (some power of 2 fails infinitely often), `RecGood.run` |
| HTRecPer | series with periods prime to `N` modulo `2^M` (a ring, with inverses); `nondeg`: no short relation over `F_2` |
| HTRecPair | `recAt_of_pair`: from decompositions `A + 2^n B/(1-q^N)` of the two sections to `RecAt` |
| HTRecForm | `FP_dec`, `quot_dec`: these decompositions for `F'_m`, `2H_0`, `2qH_1`; `recAt_forms` |
| HTRecField | from the integers to a field of characteristic 0; finite windows; the closed forms |
| SF13a, SF13 | the array; the growth series. SF13 is proof terms only and has the memory problem of SF11 (peak 2990 MB) |

Differences from the hand proof. The induction on the degree and Taylor's formula are the same, but `P` is compared at `n` and
`n + T`, so the periodic part is never split off. Everything is over `Z`: no roots of unity, no Galois descent, no residues.
The lemmas on periods and on clean denominators and formula (4.1) (`pair_residues`) are replaced by the decomposition
`f = A + 2^n B/(1-q^N)` modulo `2^(2n)`, computed with dual numbers, and by `B_1 = q^(n+1) B_0` modulo 2. So those lemmas of the
hand proof are not themselves checked by Lean. No step of the hand proof was found false.

Not formalised: Theorem R for a general prime `p` and hypothesis (H), and its applications to `F_m` and to `sum_{d|n} a^d`; the
explicit bounds (R(ii), and the bound of the review, section 3.3); the example modulo 4; Theorem Q.

## Theorem A, A' and D: names

Labels of an internal working report.

| Report | Lean | File |
|---|---|---|
| "no ADE", any order, order 0 included | `Hypertranscendental` (coefficients in `R[q]`) | HTCriterion |
| same, coefficients in `L(q)` | `Hypertranscendental.ratFunc`, `exists_ratFunc_hom` | HTTransfer |
| `f in R` and `iota_c(f) mod pi^mu` | `ExpandsMod`, well defined by `ExpandsMod.unique` | HTCore |
| Lemma 1 (saturation) with division | `Rel.dvd` | HTCore |
| Lemma 2 (denominators invertible), modulo `pi^mu` | `isUnit_xpand` | HTBasic |
| Lemma 3 (generic value) | `exists_content`, `eventually_unit_value` | HTCriterion |
| (2.3) valuation of `m(m+1)..(m+N-1)` | `v_asc_le` | HTCriterion |
| (2.4) Taylor | `taylor_sq_zero` | HTBasic |
| (2.5) and steps (i)-(iv) at one point | `point_bound` | HTCore |
| Theorem A | `theoremA` (general base: `theoremA_general`, `criterion_general`) | HTCriterion |
| Theorem A' | `theoremA'` (general base: `theoremA'_general`) | HTCriterion |
| Theorem A, last sentence (`F` in `K` and in `C`) | `Hypertranscendental.transfer` (any field `L`) | HTTransfer |
| Corollary C2, `a` an integer, `a != 0, 1, -1` | `lambert_hypertranscendental`; `a = 2` over `C`: `lambert_two_complex` | HTLambert |

## How the statements of Theorems A, A' and D are encoded

- `E_c` and `iota_c : R -> E_c` are not built. `ExpandsMod` states their content modulo `pi^mu`: `f = P/Q` mod
  `pi^k`, `k >= mu`, `Q(0)` a unit, and `a : Z -> V` reduces to the Laurent expansion of `P(c+s)/Q(c+s)` over
  `V/{v >= mu}`. Only `mu = min(M, 2n)` is asked for, which is all the proof uses. `f in R` is not a separate
  hypothesis; it follows because `mu -> infinity`. The step "`iota_c(f)` in the report's sense satisfies
  `ExpandsMod`" is by Lemma 2 and is on paper only.
- All points lie in one `V` with `v : V -> R u {infinity}`, `v >= 0`, `v(x) = 0` implies unit, `v(pi) = 1`. For the
  report take the integers of the algebraic closure of `K`. That this `V` qualifies is standard, not proved here.
- Distinct reductions: `v(c_i - c_j) = 0` for `i != j`. The infinite set of points is a sequence.
- Completeness of `O` is not assumed. `n i` in Theorem A is any lower bound for the polar coefficients; in A' it is
  the exact minimum.
- `ell(m)` uses `floor(log_p(m+1))`; the difference from `log_p(m+1)` is bounded, so (2.2) is unchanged.

## Non-vacuity

`lambert_witt` applies `theoremA` itself with `O = V = W(k)`, `k` algebraically closed of characteristic `p`, `p | a`,
points = Teichmuller lifts of primitive `N`-th roots of unity, `N = p(i+1)+1`, and checks every hypothesis.
The result for `sum_n (sum_{d|n} a^d) q^n` over any field of characteristic 0 has no hypotheses beyond
`a != 0, 1, -1`. `theoremA'_general` is used for the products, for `F_m`, for `U`, `V` and for the wreath closed form; `theoremD`'s general form
`indep_general` for the families `b^(e_i)`. `closedU_exists` and `closedV_exists` show that the closed forms define series.
