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
- `HK.theoremK` (HKMain): `HK.T` is a symmetric set of 27 elements of `GL(82, Z)`, and the series `sum a_n z^n` over C, `a_n` the number
  of words of length `n` in `T` equal to 1, satisfies no algebraic differential equation. No hypothesis. See "Theorem K" below.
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

## Theorem K (HKLin to HKMain)

Statement and hand proof: an internal report (section 3) and its review. Not a statement of `hypertrans.tex`. The matrices are
explicit and computable (`HK.mat82`); all nine undecorated generators were compared entry by entry with a separate construction
from the text of the review: equal. `HK.cogrowth S n` is the number of maps `w : Fin n -> S` with product 1, for a finite subset `S` of
any group. `HK.cogrowth_T_ht` is the statement over any field of characteristic 0.

| File | Content |
|---|---|
| HKLin | the coefficients `q p nu` of a differential polynomial; sparse index sets |
| HKParity | `parity_lemma` (Lemma 7) |
| HKSection | `of_poly_mul`, `of_decimation`: closure properties, with HTParity |
| HKTree | reduced words of `C2*C2*C2`, faithfulness of `mu` (`red_eq_of_mu`), word counts modulo 2 (Lemma 1, `Nw_eq`) |
| HKSol | the equations (E), their solutions (Lemma 2, `Sol_iff`), lengths, gaps and residues (Lemma 3) |
| HKCount | `count_mod` (Lemma 5): rotations, inversion, decorations |
| HKDefs | the 27 matrices |
| HKBlocks, HKFull, HKAdm, HKGadget | products in the blocks; `gadget` (Lemma 4) |
| HKQuad | `EE_mod` (Lemma 6) |
| HKSet | the set `T` in `GL(82, Z)`, `card_T`, `T_symm`; part (1): `cogrowth_mod` |
| HKMain | part (2): `ht_of_odd`; part (3): `theoremK` |

No step of the hand proof was found false. Differences: faithfulness by moving a positive definite form, not by Poincare's theorem; the
solutions are indexed by `t` in N, with half length `t/2 + t(t+1) + F_(12t(t+1))`; Lemma 1 modulo 2 by recursion on the length and
Lemma 6 by two involutions, not by generating functions; Lemma 7 without replacing the series by a tail (among the coefficients of least
2-adic valuation one of maximal size is taken). HTLambert and Theorem A do not apply (parameter 1, no poles) and are not used; HTParity
and HTTransfer are.

Not formalised: the Corollary (overgroups, `SL(k, Z)`, `k >= 83`, generating multisets). `T` generates a proper subgroup of
`GL(82, Z)`. The question answered, its attribution and earlier announcements: see the review.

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

## Added 2026-12-23: SL(n,Z) cogrowth (HKSL*)

Order: `build_list_sl.txt`; after HKParity, HKTree, HKSection, HKQuad, HKSet, HTParity. Peaks 2150 to 2850 MB (HKSLGeneric 2837, HKSLMain 2776,
HKSLCrit 2753). Every `#print axioms` gives `propext, Classical.choice, Quot.sound`. No existing file was changed.

### Main results (HKSLMain)

`Hyper a d`: over every field `F : Type` of characteristic 0, both `sum a_n z^n` and `Green F a d = sum (a_n / d^n) z^n` are hypertranscendental.

| Name | Statement |
|---|---|
| `SL_multiset`, `GL_multiset` | for n >= 7 there is a finite multiset `S`, equal to its inverse, that generates the group, with `Hyper (cogrowthM S) S.card` |
| `SL_set`, `GL_set` | for n >= 11 the same with a finite set (`Finset`, `cogrowth` of HKSet) |
| `GL8_27` | `T27` in GL(8, Z): 27 elements, symmetric, `Hyper (cogrowth T27) 27` |

`cogrowthM S n` counts words of length n with product 1, equal elements of `S` being different letters. With `d = S.card`, `Green` is the
generating function of the return probabilities, that is the Green function at the identity as a function of z.
`multi_of_core` (HKSLMulti) is more general: any finitely generated group containing the core has such a multiset.

### Files

| File | Content |
|---|---|
| HKSLParity | parity lemma for a set of odd exponents that is `Generic` |
| HKSLSeq, HKSLCluster, HKSLTop, HKSLGeneric | the exponents `p k`, with `4 p k = w k + 2 k - 1`, are generic (bounded ratios) |
| HKSLEll, HKSLCrit | criterion: `a (8j+5) = 2^e cnt j` mod `2^(e+1)` implies hypertranscendence |
| HKSLCore, HKSLGadget, HKSLQuad | the 7 x 7 core (blocks 1, 4, 2) and its solutions |
| HKSLCount | five-letter count; `2^13 cnt j` mod `2^14` (four copies), `2^11 cnt j` mod `2^12` (decorated letters) |
| HKSLRing | group ring: M copies of other letters change nothing mod M; free double cosets of K change nothing mod \|K\|^2 |
| HKSLGen | elementary matrices generate SL(n, Z); with one matrix of determinant -1, GL(n, Z) (not in this Mathlib) |
| HKSLMat | the core in SL(7+m), GL(7+m); `T27` |
| HKSLMulti | multisets |
| HKSLSign, HKSLSet, HKSLRow | sets: K = signed permutations of 4 coordinates; good first rows |
| HKSLRescale | `f (c z)` is hypertranscendental if `f` is, c nonzero |

### Check of the hand argument

No false step found beyond the gap in S(b) that REVIEW.md already repairs. The Lean proof differs in these places:

* Parity lemma: the indices are chosen one at a time and only the top cluster is analysed; no count of tuples, no low clusters.
* No division by `1 + s^3`: the odd part of a product is taken.
* The set version does not use Zariski density. K is the group of all signed permutations of 4 coordinates (order 384, 2^12 divides 384^2), not
  D4 x D4. The extra letters are the double cosets of `zz` and `zz g`, g a generator, where `zz = 1 + 3e_{0,7} + 9e_{0,8} + 27e_{0,9} + 81e_{0,10}`,
  and their inverses; freeness is read off the first row.

### Wording

"For every n >= 7, SL(n, Z) and GL(n, Z) have a finite symmetric generating multiset whose cogrowth series is not D-algebraic; for n >= 11 it can be
taken to be a set. There is also an explicit symmetric set of 27 matrices in GL(8, Z), generating a proper subgroup, with the same property. The
generating sets are artificial; for 3 <= n <= 6 we know nothing."

Not formalised: that `T27` generates a proper subgroup; anything on the Green function away from the identity.

## Added 2026-12-23: bridges (HTBr*)

Order: `build_list_br.txt`; after SF11, SF12, SF13, HKMain and `M3Port/EvalZetaIsom`. HTBrTri, HTBrEven, HTBrU, HTBrIndep and HTBrRec have the
memory problem of SF11 (peak 2977 to 2997 MB when they pass): the 3000 MB cap sometimes stops them, so give them 8 attempts in
`build_all.sh`. The others stay below 2800 MB. Every `#print axioms` gives `propext, Classical.choice, Quot.sound`.

### Main results

Triangle `A B C` in the plane C: `Br.RightAt A B C` (right angle at C), `Br.legRatio A B C = |BC|/|AC|`, `Br.triGen A B C` the reflections in
CA, CB, AB, `Br.growthOf s` the growth series by least word length in the maps `s`. Hypotheses of the triangle theorems: `RightAt A B C` and
`Transcendental Z (legRatio A B C)`; nothing else.

- `HT.triangle_hypertranscendental` (HTBrU), `HT.triangle_powIndep` (HTBrIndep), `HT.triangle_no_recurrence` (HTBrRec): SF11, SF12, SF13 for
  the triangle.
- `HT.triangle_even_hypertranscendental` (HTBrU): the growth series for the five products `ab, ac, ca, bc, cb` of side reflections (`c` = hypotenuse).
  `HT.Br.triangle_even` (HTBrEven): these generate exactly the orientation-preserving elements, and the series is `sum u_(2n) q^n`.
- `HK.theoremK_overgroup` (HTBrK): a finitely generated group with an injective homomorphism from `<T>` has a finite symmetric generating
  multiset with hypertranscendental cogrowth series over C (`HK.HasHTCogrowth`).
- `HK.theoremK_SL` (`SL(k, Z)`, `k >= 83`), `HK.theoremK_GL` (`GL(82, Z)`) (HTBrSL): finite generation is an explicit hypothesis `Group.FG`, not proved
  (classical, not in Mathlib at this commit). The embedding `g -> diag(g, det g^-1, 1, ..., 1)` is proved (`toSL`, `toSL_injective`).

| File | Content |
|---|---|
| HTBrWord | `growthOf`, invariance under conjugation, `genBy_eq_closure`, `refl`, `RightAt`, `legRatio`. No M3 import |
| HTBrGeom | check of definitions: `refl P Q` is `EuclideanGeometry.reflection line[R, P, Q]`; `RightAt` is `angle A C B = pi/2`; `legRatio` by distances |
| HTBrZeta | `zeta = (1 + rho i)/(1 - rho i)`: norm 1, transcendental; the similarity `z -> C + (A - C) z` |
| HTBrTri | `exists_zeta` (bridge 1); `genBy_triGen`: the products are the group generated by the three reflections; `growthOf_genC` |
| HTBrEven | parity, pairs of letters, `length_even` (half the length), `coeff_even`, `triangle_even` |
| HTBrEvenCl | `evenPart_ht_of_closedU` |
| HTBrU, HTBrIndep, HTBrRec | proof terms only |
| HTBrCog | `cogF` (cogrowth of a finite family), `cogF_copies` (congruence modulo N), `cogF_map` |
| HTBrK, HTBrSL | `ht_of_mod`, the Corollary |

### The hand arguments

- `growthOf_triGen` as printed in W_lean_bridges/REPORT.md, 1a, is false for `rho = 0` (then `B = C` and `refl C B` is not a reflection). The hypothesis
  `rho != 0` was added; it follows from transcendence, so the theorems for the triangle are unaffected.
- No other step was found false. `|zeta| = 1` suffices for the even subgroup; transcendence is not used there.
- The Corollary of Theorem K is for generating multisets (repetitions), not sets. The series is over C.

Now obsolete in NOTES.md: "cor:Gamma5: no" becomes part (the even subgroup; not the identification of Z wr Z inside it); "Not formalised: the
Corollary" under Theorem K.
Not done: finite generation of `SL(k, Z)`; uniqueness of the closed form (`closedU_unique`), which is not one of the three bridges.

## Added 2026-12-23: geodesic language (HTGeo*)

`HTGeo.triangle_geo_not_contextFree`: let `C, A, B` be a triangle in `ℂ` with right angle at `C` (`B - C = ρ i (A - C)`, `ρ`
real, `A ≠ C`) and `ρ` transcendental. The words in the three side reflections that are shortest for their map do not form a
context-free language (`Language.IsContextFree` of Mathlib). `HTGeo.geo_not_contextFree`: the same for the reflections
`genC ζ`, `ζ` transcendental, `‖ζ‖ = 1`; `geo_not_contextFree'` states it with `cayleyLengthC`, the length that defines
`growthSeriesC`.

| File | Content |
|---|---|
| HTGeoOgden | `ogden_weak`: weak Ogden lemma for any context-free language and any finite automaton. Mathlib files only |
| HTGeoPot | `pot_step`, `geod_of_pot`: a potential that a letter changes by at most 2 (Lemma A) |
| HTGeoWord | the words `W r`; `geod_W` (Lemma B) |
| HTGeoRel | `relation`: `S^p R^(p+q) S^q = R^q S^(p+q) R^p`; `not_geod_W` (Lemma C) |
| HTGeoAut | automaton for the words `W r`; `pump_W` |
| HTGeoMain | `geo_not_contextFree` |
| HTGeoLink | `isGeod_iff`, `Geo_eq`, `geo_not_contextFree'` |
| HTGeoTri | conjugation to a triangle; `triangle_geo_not_contextFree` |

Letters: `x`, `y` are the reflections in the legs, `h` the one in the hypotenuse (`α`, `β`, `γ` in the report), and
`W r = (hx)^(r 0) y (hx)^(r 1) y ... y (hx)^(r 6)`.

The proof is the one of the report W_lean_bridges, part 3, not the printed proof of the flagship, section 8 (no word metric, no
theorem of Ginsburg and Spanier). No step was found false. Differences: in Lemma A the norm `||g(1) - 1||` is replaced by a
linear functional with coefficients of absolute value at most 1, which is what Lemma B uses; so Lemma A with the norm is not a
statement here. No intersection with a regular language is formed: `ogden_weak` carries the automaton. The bound of Ogden's lemma
on the marked letters of `v x y` is not stated; the proof only needs that block 3 has `n` letters `h`.

The remark at the end of section 8 of the flagship ("if and only if") is false for r = (1,1,2,1,1,2,1) and is not formalised.

Memory: the files that import `M3Port.EvalZeta` peak at 2920 to 3000 MB, nearly all of it imports, so the 3000 MB cap may stop
one now and then; run it again. All built in this way. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## Added 2026-12-23: units, class numbers, Lambert (HTUN*)
Build order: build_list_un.txt (HTUN1..HTUN8), each with ./build_par.sh. All axioms: propext, Classical.choice, Quot.sound only. No sorry.
- HTUN1: F1, F2 finite identities (no domain needed).
- HTUN2: I1, I2' (series identities from F1/F2).
- HTUN3: delta = a d/da derivation, closed system D1,D2,D3,D5.
- HTUN4: specialisation to K, closed system D1k..D5k.
- HTUN5: DA machinery, S5 closure, DA(Ss), DA(Xs), DA(Gs).
- HTUN6: Dq of prodS (log derivative).
- HTUN7: prodS a * prodS 1/a DA; prodS(+-1) DA; lambert a - lambert 1/a DA.
- HTUN8 capstones: prodS_ht', prodS_inv_ht', lambert_ht' (all rational a not 0,1,-1, or transcendental), class_products_ht (Q>=2).
NOT done: k^j Lambert series (needs lambertJ place lemma + closure of dser^j Ss); independence part.
No false blueprint step found.
Build order: build_list_un2.txt (HTUN9..HTUN14), each with ./build_par.sh, after build_list_un.txt. Axioms of all capstones: propext, Classical.choice, Quot.sound. No sorry, no native_decide. Existing files and statements untouched.
- HTUN9: `lambertJ j a = sum k^j a^k q^k/(1-q^k)`, `lambertJ_place`, `lambertJ_ht` (GoodParam a, all j). Proof = `lambert_place` with the constant k^j (unit at the pole since N is).
- HTUN10: `DA_lambertJ_sub`: L^(j)_a - (-1)^j L^(j)_(1/a) is differentially algebraic (delta^j Ss in the subring T5 generated by Ss,Cs,C2s,Gs,Hs, stable under delta; specialisation t=0 lands in Cl (S5 a)); capstone `lambertJ_ht'` (GoodParam' a, all j >= 0).
- HTUN11: `Cl.trans`, `Cl.dq2` (two-set Cl.dq), `not_indep_card` (exchange bound, L22), `diffIndep_iff`, `indep_of_prefix`.
- HTUN12: `prolong` (L23): not DiffIndep => i0, M with Cl (Tset n) (dq^[n] (g i0)) for all n.
- HTUN13: `final_count` (counting step, abstract).
- HTUN14: `iter_mul_split`, `iter_div`, `DiffIndep.mul_DA` (L24, m != 0 arbitrary, DA), capstone `class_products_indep` (L25): for prime p, every r, m in {1, prodS 1, prodS (-1)}: DiffIndep (i : Fin r) => m * (prodS (p^(i+1)))^-1.
Not done: independence for lambertJ (several j or several a_i); only j=0 exists (`lambert_pow_indep`). Class products for non-prime Q.
No false blueprint step found. L21 as written has one typo only in notation: delta^j Ss uses (-1)^j on the alpha^(-k) term, which is what is proved.
Build order: build_list_un3.txt (HTUN15), with ./build_par.sh after build_list_un2.txt. Axioms of both capstones: propext, Classical.choice, Quot.sound. No sorry, no native_decide.

## (A) k^j Lambert series, several j or several a_i: STOPPED, not claimed
- Paper (private/hypertrans/paper/hypertrans.tex): Cor 3.6 (cor:lambert) = ONE parameter a (transcendental or non-unit), any j >= 0: L^(j)_a is hypertranscendental. Already in Lean (HTUN9/10, `lambertJ_ht'`).
- Cor 3.7(ii) (cor:classes) = independence of L_{a_1},...,L_{a_r} for j = 0 only (a_i with valuations strictly increasing). Lean: `lambert_pow_indep`. No statement with k^j and several a_i, and none with several j.
- Several a_i with the same j>0: the printed proof of 3.6 gives (A1) with the same m_i, kappa_i, M_i (the residue [s^-1] is -N^(j-1) zeta, a unit), so a hand extension looks routine, but it is not stated or reviewed anywhere. No reviewer has checked it.
- Several j with the same a: the criterion of thm:D needs strictly increasing valuations v(a_i); equal a gives equal valuations, so thm:D does not apply. For a = 1 and j odd the series is Eisenstein (DA), so any such statement needs hypotheses. Nothing in the paper, REPORT/REVIEW (S1_round2, which concerns Z wr Z, not this) or the blueprint. Treated as unclaimed; not formalised.

## (B) class numbers for non-prime Q
- Paper: cor:classes(ii), a_i = b^{e_i}, v(b) > 0 in a field with a discrete valuation; the last sentence specialises to a prime p. Hand proof is the printed one (thm:D + data of cor:Phi); the Lean pipeline (HTIndepApp, HTUN14) is the formal version of it. No external review beyond the paper's own proof.
- The existing Lean never used primality except for Q >= 2 (any integer Q >= 2 is a GoodParam with a p-adic place, p | Q). So the series statement holds for every integer Q >= 2, and strictly increasing exponents.
- Caveat: the products count conjugacy classes (Feit-Fine, Wall) only for prime power Q; the counting is quoted, not formalised (blueprint section 8). The Lean statement is about the series only.
- HTUN15: `class_products_indep_exp` (any integer Q >= 2, any strictly increasing e_i >= 1, m in {1, prod(1-q^n), prod(1+q^n)}) and `class_products_indep_int` (e_i = i+1).

## Added 2026-12-23: printed word metric and transfer formula (HTWM*)

Files HTWM*.lean, build with `./build_par.sh $(cat build_list_wm.txt)`. No sorry, native_decide or added axiom
(`#print axioms`: propext, Classical.choice, Quot.sound only). No existing file or statement was changed.

Route (blueprint Y_blueprint/metric/BLUEPRINT.md): printed formula = `metricAll` (lRTrue + 2 cTrue) after a change of
coordinates (t = zeta^-1, k = -kstar, y_j = d(-j-1)), one telescoping sum, and local identities at the two marked vertices.

| file | content | blueprint |
|---|---|---|
| HTWM0 | local identities at marked sites | L5-L9 |
| HTWM1 | sums, hull weights, `lR_c_eq` (lRTrue + 2 cTrue + [delta] = 2(sumW + turns + kap)) | L1-L4, L10 |
| HTWM2, 2b, 2c, 2l1-8, 2f | the table kappa is the minimum of the local costs (`least_zero`, `least_s_*`, `least_e_*`) | L11-L13 |
| HTWM3a | state `St`, `gM` (state as `M3.Elt`), `wt_eq`, `kappa_eq`, `finsum_eq_nsum`, `weight_form` | L14, L17, L18 (formal part) |
| HTWM3c, 3d, 3e | `costs`, `least_costs`, `word_metric_formal` | L19 (formal part) |
| HTWM3f | `St.map`, `toElt`, `map_eq` | L15 |
| HTWM3g | `affC_word`, `length_affC`, `ofElt`, `Wuniv_eq_states`, `state_unique` | L14, L15, L16 |
| HTWM3h | `St.length_eq` (cayleyLengthC = lRTrue + 2 cTrue) | L15 |
| HTWM3j | `trivial_value` | L20 |
| HTWM3i | capstones `length_kappa`, `word_metric`, `length_trivial` | L18-L20 |
| HTWM4a | `Disp`, `SD`, `leD`, `loD`, `lamD`, `Disp.unique` | L21 |
| HTWM4b | `le_eq`, `lo_eq` | L22 |
| HTWM4c | `dispM3` (existence) | L21 |
| HTWM4d | `pair_disp`, `W0_disp`, `kG`, `W0D` | L23, L24 |
| HTWM4e | `transfer_disp` (any `Disp`) | L25 |
| HTWM5 | `transfer_formula` (proof term) | L25 |

Memory: any file importing Mathlib-level M3Port files peaks at 2.9 GB just from the imports (cap 3000). HTWM3f-3j and HTWM5
are kept tiny for that reason; HTWM3a, 3c, 3d, 3e do not import M3Port.
Namespace notes: HTWM0-2 live in `M3` (names `M3.isNeg`, `M3.nsum_congrw` renamed to avoid clashes with M3ChainRec, M3Sums).
Not formalised: Lemmas 2.2, 2.3 and 3.x of the paper (not needed by this route). `word_metric` states the printed minimum as `IsLeast X.costs n`.
