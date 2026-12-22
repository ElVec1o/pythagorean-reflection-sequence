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
| Theorem 2 (`main:U`) | yes | `growthSeriesC_hypertranscendental` | unconditional in Lean (paper: conditional on the model). Stated for the maps of C, see `Wuniv` |
| Theorem 3 (`main:wreath`) (i) | no | | Parry formula: the wreath-product word length was not attempted |
| Theorem 3 (ii) | no | `wreath_even_hypertranscendental` | proved for the closed form; not linked to the group |
| Lemma `lem:DA` (a) | no | | only constant factors: `Hypertranscendental.of_smul` |
| Lemma `lem:DA` (b) | yes | `Hypertranscendental.of_evenPart` | |
| Lemma `lem:R`, Lemma `lem:iota`, two definitions | no | `Rel.dvd`, `isUnit_xpand`, `ExpandsMod.unique` | the rings R, E_c and the map iota_c are not built; `ExpandsMod` states their content modulo `pi^mu` |
| Lemma `lem:generic` | part | `exists_content`, `eventually_unit_value` | in the form used by the proof |
| Remark `rem:laurent`, remark after `thm:D` | no | | remarks |
| Theorem `thm:A` | yes | `theoremA`, `theoremA_general`; passage to C: `Hypertranscendental.transfer` | |
| Theorem `thm:Aprime` (2.9) | yes | `theoremA'`, `theoremA'_general`; for `D = 1`: `criterion_simple` | |
| Theorem `thm:D` (2.10) | yes | `theoremD`; passage to C: `DiffIndep.transfer` | |
| Proposition `prop:B` (3.1) | part | `propB` | over O (passage to C by `Hypertranscendental.transfer`), only for points that are roots of unity of odd order (`RootPlace`), which is all the paper uses |
| Corollary `cor:Phi` (3.2) | part | `phi_hypertranscendental` | `GoodParam`; irrational algebraic `lambda` missing (at a place: `phi_place`) |
| Lemma `lem:theta` | no | | theta function and Eisenstein equations; this is why `a = 1/n` is missing |
| Theorem `thm:Pa` (3.5) (i) | no | | classical |
| Theorem `thm:Pa` (3.5) (ii) | part | `prodS_hypertranscendental`, `prodS_inv_hypertranscendental`, `prod_two_complex` | `GoodParam` |
| Corollary `cor:lambert` (3.6) | part | `lambert_hypertranscendental'`, `lambert_place` | `j = 0`, `GoodParam` |
| Corollary `cor:classes` (3.7) (i) | no | | class-number generating functions; needs `lem:DA` (a) and eta-type equations |
| Corollary `cor:classes` (3.7) (ii) | part | `phi_pow_indep`, `prodS_inv_pow_indep`, `lambert_pow_indep` | `a_i = b^(e_i)`, `GoodParam b`, `e_i >= 1` strictly increasing, any linearly ordered index set. Not: general valuations, algebraically independent `a_i`, class numbers |
| Lemma `lem:staircase`, Corollary `cor:staircase` | no | | not attempted |
| Theorem `thm:model` (4.1) | yes | `M3Port.EvalZeta.growthSeriesC_eq` | earlier work, used here. The array is M3's `W_+ + W_- + W_0`; that it equals the displayed formula of the paper is not a Lean statement |
| Theorem `thm:scalar` (4.2) | yes | `Tr.scalar`, `Tr.master` (any substitution `y`); `closedU_arr`, `closedV_arr` | for M3's array, same remark. `Tr.scalar` with `genTr` is generic `y` |
| Lemma `lem:Fm` | yes | `FP_place`, `FF_place` | |
| Corollary `cor:Fm` | yes | `Fm_hypertranscendental` | every `m >= -1` |
| Lemma `lem:mod2` | part | `XV_eq`, `XU_eq` | identities behind it, in the variables `F_m = 1 + 2 F'_m` |
| Lemma `lem:resU` | yes | `PhiS_place` (inside the proof) | |
| Theorem `thm:U` (4.7) | yes | `U_arr_hypertranscendental`, `V_arr_hypertranscendental`; for any series with the closed form: `U_hypertranscendental`, `V_hypertranscendental` | |
| Theorem `thm:metric` (5.1) | no | | quoted in the paper; the Lean proof of the other repository was not imported or checked |
| Lemma `lem:lower`, Propositions `prop:label`, `prop:assembly` | no | | group side of the wreath product, not started |
| Theorem `thm:closed` (5.5) | no | | that the resolvent `UU_kappa` equals the closed form. The closed form is `UUcl` |
| Lemma `lem:X` | part | `taylor_X`, `Xi1_coeff` | what the residue computation uses |
| Lemma `lem:rhopoles` | yes | `rp_pole`, `rho_local` | |
| Lemma `lem:Theta` | part | `Xi1_coeff`, `Xi1_ne` | the coefficient of `x^3`, hence `g_kappa != 0`; not the formula for `Theta_0` |
| Proposition `prop:residue` | part | `loc_reg`, `residue_value` | summed over `j`, as used |
| Theorem `thm:UU` (5.11) | part | `wreath_even_hypertranscendental`, `wreath_hypertranscendental`, `wreath_nat` | for `UUcl`, not for the resolvent |
| Lemma `lem:evengroup` | no | | |
| Corollary `cor:Gamma5` | no | | the even section of the growth series is not stated separately |
| Questions, last remark | - | | |
| Appendix `lem:bulk` | yes | `Tr.bulk_sol`, `Tr.S1_sol`, `Tr.B0_sol`, `Tr.B0z_sol` | |
| Appendix, `lambda` | yes | `Tr.lamV_sol` | |
| Appendix `lem:rho0`, `T Phi`, `T H` | other | `Tr.GV_eq`, `Tr.GV_sol` | replaced by the explicit solution of the travel system |
| Appendix `lem:N2` and the final sums | other | `Tr.W0_sol`, `Tr.VV_step`, `Tr.VV_zero` | replaced by a telescoping certificate |

## The scalar formula (SF1 to SF11)

Follows an internal plan. Its linking arguments were checked by hand and
then by Lean; none is false. SF2 `q`-adic sums, uniqueness, telescoping; SF1 substitutions of a two-variable array;
SF3 the ladder of `F_m`; SF4 bulk vector; SF5 `E`, `mu`, `lambda`, travel system; SF6 its solution; SF6b certificate;
SF7 sector `k = 0`; SF8 the formula; SF9 `y = x^2` and `y = 1`; SF10 differential transcendence; SF11a, SF11 the link
to the growth series. SF11 contains proof terms only. Its imports alone take 2940 to 3030 MB, so under the 3000 MB
cap it is sometimes stopped by the memory guard; `build_all.sh` then tries it again (up to 8 times, same cap).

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
