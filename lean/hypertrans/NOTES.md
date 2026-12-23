# Lean formalisation of `paper/hypertrans.tex`

Lean v4.30.0, Mathlib c5ea003 and the M3 files, all read-only from `certify_run/lean` (`with_mathlib`).
Build everything: `./build_all.sh` (one Lean at a time, 3000 MB cap; four files, HTW16, HTW20, HTW21 and
HTQuasimodMain, are compiled with a 3400 MB cap by `build_w2.sh`, because their imports alone take 3.0 GB). Single files:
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
  `HT.prodS_inv_pow_indep`, `HT.lambert_pow_indep`, `HT.wreath_nat` (the closed form; linked to the group by
  `HTGM13.main_wreath_ii`, see below).
- `HT.W.theoremW` (HTW14): for complex `a`, `0 < |a| < 1`, and every `D = kappa + 1 >= 1`, the series
  `sum_{k>=1} a^k q^k/(1-q^k)^D` satisfies no algebraic differential equation (coefficients in `C[q]`). Archimedean proof,
  independent of the criterion. See "Added 2026-12-23 (w)"; paper Theorem `thm:W`. In the vocabulary of the other files:
  `HT.W.serW_hypertranscendental` (HTW16); with coefficients in `C(q)`: `HT.W.serW_ratFunc` (HTW20).
- `HT.W.corollaryW2` (HTW21): for every complex `a != 0` that is not a root of unity, `prod (1 - a q^n)`, its inverse and
  `sum a^k q^k/(1-q^k)` are hypertranscendental; `HT.W.prodS_ht_all`, `HT.W.prodS_inv_ht_all`, `HT.W.lambert_ht_all`: the same
  over every field of characteristic 0. `HT.W.prodS_ht_disc`, `HT.W.prodS_inv_ht_disc` (HTW20): the product for `0 < |a| < 1`.
  See "Added 2026-12-23 (w2)"; paper Corollaries `cor:W1`, `cor:W2`.
- `HT.triangle_not_algebraic_fieldQ`, `HT.companion_not_algebraic_fieldQ` (HTQuasimodMain), `HT.UN.fieldQ_stable`,
  `HT.UN.DA_of_isAlgebraic_fieldQ`, `HT.UN.ramanujan_E2`, `ramanujan_E4`, `ramanujan_E6`: Theorem `thm:quasimod`, for
  `E2, E4, E6` defined as formal power series by divisor sums (not identified with Mathlib's analytic Eisenstein series).
  See "Added 2026-12-23 (eis)".
- `HTGM13.main_wreath_ii`: for every finite group `F` with at least two elements, the growth series of the wreath product
  `(Z x F) wr Z` (a Lean group) for the generating set `X_F` is hypertranscendental; Theorem C(ii) of the paper. With
  `HTGM6.label_metric` (`prop:label`) and `HTGMc.growth_eq_UUcl`. See "Added 2026-12-23 (gm2)" for what is and what is not formal.

`Hypertranscendental f`: no nonzero polynomial in `f, f', f'', ...` with coefficients in `L[q]` vanishes. By
`Hypertranscendental.ratFunc` this is the same with coefficients in `L(q)`.
`GoodParam a`: `a` is rational, nonzero, with numerator not `1` or `-1`; or `a` is transcendental over Q.

## Every numbered statement of the paper

"yes" = proved as stated up to the encoding described below. "part" = the listed part only. "other route" = the Lean proof replaces the printed argument by a different one. Numbers are those of the current paper (main theorems A to H; section 4 is the archimedean criterion, where the printed proof of Theorem 4.1 takes the numbers 4.2 to 4.15; the supplement is lettered B).

| Paper (label) | | Lean | Missing / remarks |
|---|---|---|---|
| Theorem A (`main:P`) | yes | `HT.PL.prodS_ht_good`, `HT.PL.prodS_inv_ht_alg`, `HT.PL.lambert_ht_alg` | `a` transcendental or a non-unit; for rational `a` also `HT.UN.prodS_ht'`, `HT.UN.prodS_inv_ht'`, `HT.UN.lambert_ht'`. Algebraic units are not part of the theorem; for those of infinite order see Cor. 4.19, for roots of unity Question 9.1 |
| Theorem G (`main:lamp`) | yes | `LL.cogrowth_ht`, `LL.lamplighter_ht` | the Lean proof uses another route, see section 8 |
| Theorem B (`main:U`) | yes | `triangle_hypertranscendental`, `triangle_even_hypertranscendental` with `Br.triangle_even` | |
| Theorem C (`main:wreath`) (i) | no | | the rational growth series is not formalised |
| Theorem C (ii) | yes | `HTGM13.main_wreath_ii`, with `HTGM12.XF_generates`, `HTGM13.sphere_finite` | every finite `F` with `|F| >= 2`, the Lean group `LL.Wr (Multiplicative Z x F)`, the set `HTGM12.XF F`, word length `HTGM12.IsLen`. The proof does not follow the printed one at Prop. 6.3 and Thm. 6.4 (see those rows). Missing: `|X_F| = 2|F|^2 + 6|F| - 2` |
| Theorem D (`main:indep`) | yes | `triangle_powIndep`, `companion_powIndep` | |
| Theorem E (`main:rec`) | yes | `triangle_no_recurrence`, `companion_noRec` with `NoRec.window` | other proof |
| Theorem F (`main:cog`) | yes, but one remark | `HK.theoremK`, `HS.SL_multiset`, `HS.GL_multiset`, `HS.SL_set`, `HS.GL_set`, `HS.GL8_27` | that the set in `GL(8,Z)` generates a proper subgroup |
| Theorem H (`main:geo`) | yes | `HTGeo.triangle_geo_not_contextFree` | |
| Lemma 2.1 (`lem:DA`) (a) | no | `Hypertranscendental.of_smul` | only for constant factors |
| Lemma 2.1 (b) | yes | `Hypertranscendental.of_evenPart` | |
| Def. 2.2 (`def:R`), Lemmas 2.3 (`lem:R`), 2.4 (`lem:iota`), Def. 2.6 (`def:polar`) | no | `Rel.dvd`, `isUnit_xpand`, `ExpandsMod.unique` | the rings R, E_c and the map iota_c are not built; `ExpandsMod` replaces them |
| Lemma 2.5 (`lem:generic`) | part | `exists_content`, `eventually_unit_value` | in the form used in the proof |
| Remarks 2.7 (`rem:laurent`), 2.11 (`rem:termwise`) | no | | |
| Theorem 2.8 (`thm:A`) | yes | `theoremA`, `theoremA_general`; passage to C: `Hypertranscendental.transfer` | |
| Theorem 2.9 (`thm:Aprime`) | yes | `theoremA'`, `theoremA'_general`; for `D = 1` also `criterion_simple` | |
| Theorem 2.10 (`thm:D`) | yes | `theoremD`; passage to C: `DiffIndep.transfer` | |
| Proposition 3.1 (`prop:B`) | part | `propB` | over O, only for points that are roots of unity of odd order |
| Corollary 3.2 (`cor:Phi`) | yes | `phi_hypertranscendental` (good `lambda`); `HT.PL.phi_ht_alg` (algebraic `lambda` with `lambda^-1` not integral over Z, any base field of characteristic 0) | |
| Lemma 3.3 (`lem:theta`) | no | `HT.UN.DA_prodS_pair`, `HT.UN.DA_lambertJ_sub` | its content (`P_a P_{1/a}` differentially algebraic) is in Lean in the field used there; the case of rational `a` with `1/a` good uses it |
| Theorem 3.4 (`thm:Pa`) (i) | part | `HT.UN.DA_prodS_one`, `HT.UN.DA_prodS_neg_one` | `a = +-1`, with `DA` the negation of `Hypertranscendental`. The case `a = 0` is not stated |
| Theorem 3.4 (ii) | yes | `HT.PL.prodS_ht_alg`, `HT.PL.prodS_inv_ht_alg`, `HT.PL.prodS_ht_good` | |
| Theorem 3.5 (`thm:dichotomy`) | part | "only if": `HT.UN.prodS_ht'`, `HT.UN.prodS_inv_ht'` (rational `a` not in {0,1,-1}); "if": `a = +-1` as in the row of Thm. 3.4(i) | the equivalence is not one Lean statement |
| Corollary 3.6 (`cor:lambert`) | yes | `HT.PL.lambertJ_ht_alg`, `HT.PL.lambertJ_ht_good` (every `j >= 0`, one parameter `a` transcendental or a non-unit; `j = 0`: `HT.PL.lambert_ht_alg`) | |
| Theorem 3.7 (`thm:lamindep`) | yes | `HT.LJ.lambertJ_block_indep` | |
| Remark 3.8 (`rem:lamdep`) | part | `HT.UN.DA_lambertJ_sub` | the difference is differentially algebraic; the dependence is not a Lean statement |
| Remark 3.9 (`rem:radical`) | yes | `HT.UN.prodS_ht_pow2`, `HT.UN.lambert_ht_pow2` | |
| Corollary 3.10 (`cor:classes`) (i) | yes, as a statement on the series | `HT.UN.class_products_ht` | the three products of (3.3), every integer `Q >= 2`. Not formalised: that they count conjugacy classes |
| Corollary 3.10 (ii) | part | `prodS_inv_pow_indep`, `lambert_pow_indep` (`a_i = b^(e_i)`, `b` good, `1 <= e_1 < e_2 < ...`, Lambert for `j = 0` only); class-number families `HT.UN.class_products_indep_exp`, `HT.UN.class_products_indep_int` (series `m P_{Q^{e_i}}^-1`, `m` in {1, P_1, P_{-1}}, every integer `Q >= 2`, strictly increasing `e_i >= 1`) | several parameters with the same `j`: Thm. 3.7. Missing: general valuations, algebraically independent `a_i`, independence for several different `j`, the counting |
| Lemma 3.11 (`lem:staircase`), Corollary 3.12 (`cor:staircase`) | no | | |
| Theorem 4.1 (`thm:W`) | yes | `HT.W.theoremW` (every `D >= 1`), `HT.W.theoremW_D1`, `HT.W.theoremW_D2`, with the predicate `HT.W.HyperT`; for `HT.Hypertranscendental`: `HT.W.serW_hypertranscendental`; over C(q): `HT.W.serW_ratFunc` | |
| Lemmas 4.2 to 4.4, Def. 4.5, Lemmas 4.6 to 4.11, Prop. 4.12, Lemma 4.13, Props. 4.14, 4.15 (labels `W:sep`, `W:cauchy`, `W:half`, `W:good`, `W:aegood`, `W:tannery`, `W:radial`, `W:TR`, `W:polar`, `W:sepbound`, `W:boundary`, `W:majorant`, `W:hardy`, `W:unique`) | yes, in the forms used | `ht_of_sep`, `norm_Gd_le`, `norm_one_sub_le`, `Good`, `ae_good`, `tendsto_terms`, `radial_tendsto`, `twist` / `TR_le_of_dvd` / `TR_le_add` / `TR_zero_arg` / `TR_unbounded`, `polar_bounds` / `polar_part`, `sep_bound`, `sep_boundary`, `hardy_majorant`, `hardy_bound`, `hardy_uniqueness` (all in `HT.W`) | the printed proof of Thm. 4.1, written from the Lean files. Of Lemma 4.9(iv) only the unboundedness is proved. Some printed justifications differ from the formal ones (convergent series instead of polynomially bounded coefficients; Borel-Cantelli instead of Mathlib's `ae_not_liouvilleWith`; mean value theorem instead of coefficient comparison) |
| Corollary 4.16 (`cor:W1`) | yes | `HT.W.prodS_ht_disc`, `HT.W.prodS_inv_ht_disc`; the identity of the proof: `HT.W.Dq_prodS'`, `HT.W.prodS_ht_iff` | |
| Lemma 4.17 (`lem:kronecker`) | yes | `HT.W.exists_embedding_norm_lt_one` | for `a != 0`, not a root of unity, with `a^-1` integral over Z (weaker hypothesis than the printed one); an embedding of Q(a) in C is given |
| Lemma 4.18 (`lem:twist`) | part | (a): `HT.W.of_embedding` | for a family of series defined over every commutative ring and compatible with ring homomorphisms. (b) is not formalised and not used in Lean |
| Corollary 4.19 (`cor:W2`) | yes | `HT.W.corollaryW2` (complex `a`); `HT.W.prodS_ht_all`, `HT.W.prodS_inv_ht_all`, `HT.W.lambert_ht_all` (any field of characteristic 0) | the cases are not the printed ones: `a^-1` integral (Theorem W, Kronecker, twist); `a` algebraic with `a^-1` not integral (`HT.PL.*_alg`); `a` transcendental (`HT.UN.prodS_ht'`, `HT.UN.lambert_ht'`) |
| Remarks 4.20 (`rem:W2dep`), 4.21 (`rem:Wstatus`) | - | | |
| Theorem 5.1 (`thm:closedU`) | yes | `isClosedU_growth` with `M3Port.EvalZeta.growthSeriesC_eq` and `Br.exists_zeta`; `closedV_arr` with `Vser_eq` | no printed proof in the main text. That the equations determine `U` and `V` is not a Lean statement |
| Lemma 5.2 (`lem:Fm`) | yes | `FP_place`, in the variables `F'` with `F_m = 1 + 2F'` | |
| Corollary 5.3 (`cor:Fm`) | yes | `Fm_hypertranscendental` | |
| Lemma 5.4 (`lem:mod2`) | part | `XV_eq`, `XU_eq` | the polynomial identities behind it |
| Lemma 5.5 (`lem:resU`) | part | inside the proof of `PhiS_place` | the pole is simple modulo the stated power of 2 and its residue has the stated valuation; the printed residue is not a separate statement |
| Theorem 5.6 (`thm:U`) | yes | `U_arr_hypertranscendental`, `V_arr_hypertranscendental`, `companion_hypertranscendental`; for any series with the closed form (UV): `U_hypertranscendental`, `V_hypertranscendental` | |
| Theorem 5.7 (`thm:quasimod`) | yes, for formal `E2, E4, E6` | `HT.UN.fieldQ_stable`; `HT.UN.DA_of_isAlgebraic_fieldQ`, `HT.UN.DA_of_isAlgebraic_fieldQ_laurent`; `triangle_not_algebraic_fieldQ`, `companion_not_algebraic_fieldQ`, `triangle_even_not_algebraic_fieldQ`; Ramanujan: `HT.UN.ramanujan_E2`, `ramanujan_E4`, `ramanujan_E6` | `E2, E4, E6` are defined by divisor sums (HTEisDefs) and are not identified with Mathlib's analytic Eisenstein series; nothing on modularity. For a Laurent series the second claim is about `x^n z`. The sentence "In particular" has no statement of its own |
| Lemma 5.8 (`lem:resodd`) | part | `pair_residues` | for `2H_0` and `2qH_1`: the simple poles, the valuations and the ratio of the residues modulo 2; not the printed residues |
| Lemma 5.9 (`lem:subst`) | part | `Rel.expand`, `PoleAt.expand` | in the form used in the proof |
| Theorem 5.10 (`thm:subst`) | yes | `U_arr_powIndep`, `V_arr_powIndep`; for any series with the closed form (UV): `U_powIndep`, `V_powIndep` | |
| Lemmas 5.12 (`lem:clean`), 5.13 (`lem:periods`) | other route | `FP_dec`, `quot_dec`, `recAt_of_pair`, `nondeg` | a decomposition over Z |
| Theorem 5.11 (`thm:rec`) | yes | `U_arr_noRec`, `V_arr_noRec`, `NoRec.not_ap`, `NoRec.window`; for any series with the closed form (UV): `U_noRec`, `V_noRec` | |
| Remark 5.14 (`rem:recother`) | no | | |
| Lemma 5.15 (`lem:pot`) | part | `HTGeo.pot_step`, `HTGeo.geod_of_pot` | with a linear functional instead of the norm, as used |
| Lemma 5.16 (`lem:geodW`) | yes | `HTGeo.geod_W` | |
| Lemma 5.17 (`lem:notgeod`) | yes | `HTGeo.relation`, `HTGeo.not_geod_W` | |
| Remark 5.18 (`rem:geoiff`) | no | | |
| Theorem 6.1 (`thm:metric`) | yes, for the concrete maps | `HTGM3.evalC_eq`, `HTGM3.gmap_injective`, `HTGM3.metric_maps`, `HTGM3.wordLenC_eq`, `HTGM3.word_is_triple`, with `t` transcendental (not necessarily of modulus 1) | another proof than the printed one (section B.8): a copy of `wordLength_eq_ell` of `lean/GammaMetric.lean` in the repository right-triangle-growth-nondfinite. The word metric of the triangle group G (another group) is `HTWM.word_metric`, see the step (2) row below |
| Proposition 6.2 (`prop:label`) | yes, for a model of `P_F` | `HTGM6.label_metric`; link with the model of Gamma: `HTGM6.evalL_g`, `HTGM6.ellL_triv` | `P_F` is the set `PL F` with the action `actL` of the letters of `S_lab`, without group structure. Another proof than the printed one (Lipschitz and descent) |
| Proposition 6.3 (`prop:assembly`) | no | | the resolvent `UU_kappa` is not defined in Lean. Together with Thm. 6.4 it is replaced by `HTGMc.growth_eq_UUcl` |
| Theorem 6.4 (`thm:closed`) | no | `UUcl` | its right side is defined in Lean; the equality with the resolvent `UU_kappa` is not proved there. Proved instead, for `kappa = |F|` and by another proof (peeling, x-adic uniqueness, telescoping; no operators): the growth series of the model of `P_F` is `UUcl |F|` (`HTGMc.growth_eq_UUcl`) |
| Lemma 6.5 (`lem:X`) | part | `taylor_X`, `Xi1_coeff` | what the residue computation uses |
| Lemma 6.6 (`lem:rhopoles`) | part | `rp_pole`, `rho_local` | all but the value of `pi_{N-1}`, which is only shown to be a unit |
| Lemma 6.7 (`lem:Theta`) | part | `Xi1_coeff`, `Xi1_ne` | the coefficient of `x^3`, hence `g_kappa != 0`; not the formula for `Theta_0` |
| Proposition 6.8 (`prop:residue`) | part | `loc_reg`, `residue_value` | summed over `j`, as used |
| Theorem 6.9 (`thm:UU`) | part | `wreath_even_hypertranscendental`, `wreath_hypertranscendental`, `wreath_nat` | for the right side of Thm. 6.4, not for the resolvent |
| Lemma 6.10 (`lem:evengroup`) | part | `HTGM12.card_sphere`, `HTGM12.XF_generates`, with `HTGM12.pair_mem`, `HTGM12.mem_pair`, `HTGM12.hat_inj`, `HTGM12.hat_surj` | what Theorem C(ii) uses (bijection of spheres, generation). Not the subgroup of index 2 and the isomorphism |
| Corollary 6.11 (`cor:Gamma5`) | part | `Br.triangle_even`, `triangle_even_hypertranscendental` | the even subgroup, its generators and its growth series. Missing: the subgroup `Z wr Z` |
| Remark 6.12 (`rem:kappaone`) | no | | |
| Lemma 7.1 (`lem:tree`) | part | `HK.red_eq_of_mu` (`mu` is faithful), `HK.Nw_eq` (the count modulo 2, as used) | not the formula for G, F |
| Lemma 7.2 (`lem:sol`) | yes | `HK.Sol_iff` | |
| Lemma 7.3 (`lem:len`) | part | `HK.red_gs`, `HK.ell_strictMono`, `HK.ell_gap`, `HK.ell_residue` | as used |
| Lemma 7.4 (`lem:gadget`) | part | `HK.gadget` | for the word with a letter R in front and all blocks, as used |
| Lemmas 7.5 (`lem:count`), 7.6 (`lem:kmod2`) | part | `HK.cogrowth_mod` | the resulting congruence modulo 2^12 |
| Lemma 7.7 (`lem:parity`) | yes | `HK.parity_lemma` | |
| Theorem 7.8 (`thm:K`) | yes | `HK.theoremK`, `HK.cogrowth_T_ht` | not that T generates a proper subgroup |
| Corollary 7.9 (`cor:over`) | yes | `HK.theoremK_overgroup` | |
| Lemmas 7.10 (`lem:core`), 7.11 (`lem:five`) | part | `HS.gadget_mp`, `HS.gadget_mpr`, `HS.Sol7_iff`, `HS.card_five7` | as used |
| Lemma 7.12 (`lem:ell`) | part | `HS.ell_even`, `HS.ell_odd`, `HS.p_residue` | not the generating function |
| Lemma 7.13 (`lem:parity2`) | yes | `HS.parity_generic`, `HS.ht_of_p` | the indices are chosen one at a time |
| Proposition 7.14 (`prop:criterion`) | yes | `HS.criterion` | with `c_{n-1}` replaced by its value modulo 2 |
| Theorem 7.15 (`thm:sln`) | yes, but one remark | as for Thm. F; more generally `HS.multi_of_core`, `HS.set_of_core` | the free action in (2) is replaced by a computation in the group ring. Missing: the last sentence of (3) |
| Remark 7.16 (`rem:cog`) | part | `HS.multi_of_core` | the first sentence, without the example Sp |
| Lemmas 8.1 (`lem:lcount`), 8.2 (`lem:lformula`), Proposition 8.3 (`prop:lgen`) | other route | | identity (8.1) is proved in Lean in the form `A(Y/m)(1-q) = ...` by a strip recursion and an Abel step (files HTLL2 to HTLL14); the printed spectral proof is not formalised |
| Remark 8.4 (`rem:sws`) | no | | |
| Proposition 8.5 (`prop:wp`) (a) | yes | `LL.wordProblem_linearTime`, `LL.wordProblem_elementaryOps` | own counter of elementary statements |
| Proposition 8.5 (b) | yes, with Mathlib's input convention | `LL.wordProblem_oneTape_quadratic`, `LL.wordTrivial_reverse` | |
| Proposition 8.5 (c) | part | `LL.wordProblem_anyGenerators` | reduction and bound, with the substitution in the input encoding; no machine for the substitution |
| Remark 8.6 (`rem:pak`) | no | | the computability argument is not formalised |
| Questions 9.1 (`q:unit`), 9.2 (`q:Gamma`), 9.4 (`q:lamstd`, `q:area`) | - | | |
| Remark 9.3 (`rem:isosceles`) | no | | |
| Supplement Theorem B.1 (`thm:model`) | yes, for M3's array | `M3Port.EvalZeta.growthSeriesC_eq` | earlier files, used here. That the array is the printed formula (M3) is not a Lean statement |
| Theorem B.2 (`thm:scalar`) | yes, for M3's array | `Tr.scalar`, `Tr.master`; for `y = x^2` and `y = 1`: `closedU_arr`, `closedV_arr` | |
| Remark B.3 (`rem:generic`) | no | | |
| Lemma B.4 (`lem:bulk`) | yes, for M3's array | `Tr.bulk_sol`, `Tr.S1_sol`, `Tr.B0_sol`, `Tr.B0z_sol` | |
| Lemma B.5 (`lem:lambda`) | yes, for M3's array | `Tr.lamV_sol` | |
| Lemmas B.6 (`lem:rho0`), B.7 (`lem:TPhi`) | other route | `Tr.GV_eq`, `Tr.GV_sol` | an explicit solution of the linear system |
| Lemma B.8 (`lem:N2`) and section B.7 | other route | `Tr.W0_sol`, `Tr.VV_step`, `Tr.VV_zero` | a telescoping certificate |
| Step (2) of the proof of Thm. B.1 (word length of G) | yes, for the specialisation `t = zeta^-1` | `HTWM.word_metric`, `HTWM.length_kappa`, `HTWM.length_trivial`, with `metricAll` (earlier files) | the printed form of the metric of G, as the minimum of local costs. The printed proof is not followed |
| Transfer formula for the growth series of G | yes, for any `Disp` | `HT.transfer_formula`, with `HT.transfer_disp`, `HT.dispM3` | that its right side is the series of (M3) is not a Lean statement |
| Lemma B.9 (`lem:lower`) and section B.8 | yes, for the concrete maps | `HTGM2.lem_lower` | the rest of section B.8 (arcs and pairings) is not formalised |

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
- Paper (paper/journal/hypertrans.tex): Cor 3.6 (cor:lambert) = ONE parameter a (transcendental or non-unit), any j >= 0: L^(j)_a is hypertranscendental. Already in Lean (HTUN9/10, `lambertJ_ht'`).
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

Route (internal notes): printed formula = `metricAll` (lRTrue + 2 cTrue) after a change of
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

## Added 2026-12-23 (al)

## Added 2026-12-23 (pl)

Status 2026-12-23: DONE, 851 lines in 7 files, no sorry / native_decide / axioms (`#print axioms` of every
capstone = propext, Classical.choice, Quot.sound). Build: `./build_par.sh $(cat build_list_pl.txt)`.
Peak RSS 2.6-2.9 GB of the 3000 MB cap (the Mathlib.NumberTheory.Padics.Complex import); HTPL2 does not import it.

## Statement (HTPL7, namespace HT.PL)
`NonUnitAlg a := IsAlgebraic Q a /\ not (IsIntegral Z a /\ IsIntegral Z a^-1)`  (algebraic, not an algebraic unit;
excludes 0, 1, -1, roots of unity, 1+sqrt 2, ...).
- `of_padic_places`: S compatible with ring maps + hypertranscendental at every `RootPlace O V` (any base O, point
  ring V) => `S l` hypertranscendental for algebraic `l` with `l^-1` not integral over Z.
- `phi_ht_alg` (cor:Phi), `prodS_ht_alg`, `prodS_inv_ht_alg` (thm:Pa(ii)), `lambertJ_ht_alg` (all j), `lambert_ht_alg`
  (cor:lambert), and `prodS_ht_good`, `lambertJ_ht_good`: `Transcendental Q a \/ NonUnitAlg a`.
NOT claimed (open): algebraic units, in particular a = 1, -1. The criterion is unchanged; no existing statement edited.

## Route (REPORT_B confirmed; no maximal unramified extension)
Base `O = NV tau = {y in F | ||tau y|| <= 1}` (ValuationSubring of F = Q(l^-1), discrete: ramified allowed),
point ring `V = NV id` = integers of `PadicAlgCl p` (Mathlib), real valuation `-log||x||/s` normalised so `v(pi) = 1`.
Discreteness: `||tau y||^(n!) in p^Z` (spectralNorm_eq_norm_coeff_zero_rpow, degree <= finrank), giving an integer
`ord`; `pi` = element of minimal positive ord, `l = u pi^e` by Euclidean division. Points: primitive roots of unity of
order `N i = 2p(i+1)+1` in V (`1 - eta` is a unit because `(eta-1) | N`, an elementary geometric-sum identity).
Embedding: coefficient of `minpoly Q b` with `den != 1` gives prime p with norm > 1; a root of norm > 1 by an
induction on `prod (X - C a)` (not spectralValue); `algHomAdjoinIntegralEquiv` gives tau.

## Files
HTPL1 `isUnit_one_sub_of_pow_eq_one`, `RootPlace.ofPrimitiveRoots` (2nd constructor, base /= point ring).
HTPL2 `NV` (valuation subring of a norm), `isUnit_NV`, `NVhom`, `logv`, `addVal`.
HTPL3 p-adic facts: root of unity norm 1, `||n|| = 1`, `exists_prim_root`, `norm_pow_factorial_mem`.
HTPL4 `ord`, `ord_mul/pow/inv`, `norm_le_one_iff_ord` etc.
HTPL5 `exists_place_padic` (the place: B, l, u, e with `l = u * B.pi^e`).
HTPL6 `exists_padic_embedding` (non-integral algebraic b => p, tau with ||tau b|| > 1).
HTPL7 capstones.

## Risks seen
Memory: files importing Padics.Complex peak at 2.8-2.9 GB; do not add imports (esp. Mathlib.Tactic) to them.
Gotchas: `algebraMap _ _` needs explicit rings (instance `instAlgebraNV` in HTPL5); notation `Q[b]` needs
`open scoped IntermediateField`; `spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow` takes K, L explicitly.

## Added 2026-12-23 (gm)

Build: `./build_par.sh HTGM1.lean HTGM2.lean HTGM3.lean` (list in `build_list_gm.txt`; 3 s each, peak 2.3 GB, only HTGM3 imports Mathlib, narrow imports).
No sorry, no native_decide, no axiom; `#print axioms` = propext, Classical.choice, Quot.sound for all capstones
(HTGM1 `wordLength_eq_ell`, HTGM2 `lem_lower`, HTGM3 `metric_maps`, `wordLenC_eq`, `gmap_injective`, `word_is_triple`).

## Statement (HTGM3, concrete maps)
t : C with `Transcendental Q t` (no |t| = 1 needed). `genC`: a z = t z + (1-t), a^-1 z = (z-(1-t))/t, nu z = -z.
`evalC t w = (((id o g1) o g2) o ...)` (right multiplication). Triple g = (s,k,phi) (`HTGM1.G`, phi : Z -> Z finitely supported),
x_j = 2 phi_j - tau_j (`xf`), `gmap t g z = s t^k z + (1-t) * sum_j x_j t^j` (= paper's z -> s t^k z + sum x_j (t^j - t^(j+1))).
`ell g = E(g) + V(g)`: E = sum over edges of hull(g) of w(x_j) (w(0)=2), V = sum_v |phi_v - phi_{v-1} - [v=0] + [v=k][s=+1]|.
* `evalC_eq`: every word is the map gmap of `eval w` (so every element of Gamma has the form (s,k,x)).
* `gmap_injective`: the map determines the triple (t not a root of unity, t transcendental).
* `metric_maps`: every triple is a map of Gamma, with a word of length ell g, and every word for it has length >= ell g.
* `wordLenC_eq`: `wordLenC t (gmap t g) = ell g` (wordLenC = sInf of lengths of words).
* `lem_lower` (HTGM2): m_j >= |x_j|, m_j = x_j mod 2, #nu >= V(g), for every word (m_j = `crossCnt`).

## Lemma list / files
HTGM1 (930 lines): copy of lean/GammaMetric.lean (namespace renamed, proofs unchanged; was built under v4.13.0, builds unchanged under v4.30.0).
  Proof: ell is 1-Lipschitz (`ell_act_le`, from the local effect of a generator) and every g != 1 has a neighbour with smaller ell (`descent`, case by case). NOT the referee's arcs/pairings proof.
HTGM2 (~120): lem:lower by induction on the word (`edge_aux`, `V_actA/Ai/Nu`, `V_foldl_le`, `lem_lower`).
HTGM3 (~330): lamp sum (finsum), `gmap_actA/Ai/Nu`, `evalC_eq`, `pow_eq_pm` (t^n = +-1 => n = 0), `finsum_zero_coeff`
  (Laurent polynomial in transcendental t vanishes => coefficients 0), `gmap_injective`, `metric_maps`, `wordLenC_eq`.

## Exact checks before formalising (Rust, BFS, < 50 MB)
Gamma: radius 14, 32408 elements, formula = BFS distance on all, 0 mismatches; spheres 1,3,6,12,24,48,96,185,356,673,1268,2361,4392,8091,14892.
P_F, F=Z/2, generators (a,f b)^{+-1}, nu: radius 10, 166576 elements, formula of prop:label (hull includes labelled edges) 0 mismatches;
spheres 1,5,18,58,181,545,1612,4672,13428,38152,107904. Also checked by hand: right multiplication rules (ga etc.) and xf changes by sg(s) at one edge for each generator (these are `xf_actA`, `xf_actAi`).

## Printed proof of thm:metric (arcs, pairings)
Not formalised. No false step found in what was read; the lines marked for checking in the internal notes were not mechanised. Replaced by the Lipschitz/descent proof, which proves the same theorem.

## Not done (outside the lane / not attempted)
(Superseded: prop:label and the growth series of P_F are now in Lean, see "Added 2026-12-23 (gm2)". The two items below are kept as written at the time.)
* prop:label (Gamma x_Z (F wr Z), generators S_lab): not formalised. Would need a lower bound via crossing counts of labelled edges (lem_lower plus visited interval) and an upper bound by detours inserted in a geodesic word, est. 700-1200 lines. Verified by BFS only.
* prop:assembly (growth series = resolvent U_kappa): not formalised; power-series/resolvent identity, est. > 3000 lines.
* Not linked to `HTWM`/`metricAll`; Gamma^ev = Z wr Z (lem:index) not done.

## Added 2026-12-23 (lj)

Status 2026-12-23: PLAN ONLY. Estimated size is above 2500 lines, so by the brief nothing was formalised. No Lean file written.

## Exact target (HTLJ-final, namespace HT.LJ)

    theorem lambertJ_block_indep (p : ℕ) [Fact p.Prime] (j r : ℕ) (b : Fin r → ℚ)
        (hinj : Function.Injective b) (hval : ∀ i, 1 ≤ padicValRat p (b i))
        (hsign : p = 2 → ∀ i i', b i' ≠ -b i)
        {L : Type} [Field L] [CharZero L] :
        HT.DiffIndep fun i => HT.UN.lambertJ j ((b i : ℚ) : L)

(1 ≤ padicValRat forces b i ≠ 0. For p = 2 and b i ≠ 0 the sign hypothesis is exactly "no b i' = - b i".)
Proof route: W = WittVector p (AlgebraicClosure (ZMod p)) as in `of_places'` (HTIndepApp), `DiffIndep.transfer` to L.
Hand proof: PROOF.md Lemmas R, K, I, V (fixed j: ordinary Vandermonde only; REVIEW 3.1/4). Review verdict: no step false.

## Lemmas (23)

New files HTLJ1 .. HTLJ8 (order in build_list_lj.txt).
1. HTLJ1 `AllRoots`: structure `RootPlaceAll W p`: for every N >= 2 prime to p a finite set of all phi(N) primitive N-th roots
   (Teichmuller lifts), units N, 1 - zeta^k (N not dividing k), pairwise differences units. Built on `exists_place_witt` method.
2. HTLJ1 `lambertJ_data_all`: at each such zeta: ExpandsMod of lambertJ j (u p^w) modulo 2 N w, polar part
   eta = -N^(j-1) zeta b^N of exact valuation N w, higher polar terms >= 2Nw. (Lemma R; copy of `lambertJ_place`/`propB_data` but
   N any integer prime to p, not only odd.)
3. HTLJ2 `evalADEs` Taylor for a block: `taylor_sq_zero'` reused; new `block_taylor` with several indices at top order.
4. HTLJ2 `block_bound` (Lemma K): generalisation of `point_bound'` (HTIndepCore): index set B, sum over i in B of S_i value times eta_i
   has valuation >= mu - v(D!). Main new work (~450 lines, copy of point_bound' with a Finset of indices).
5. HTLJ3 `exists_minimal`: minimal total degree annihilator and S_i(f) != 0 (as in `indep_general`, lines 113-140), block version.
6. HTLJ3 `value_ne_zero`: g in R nonzero has generic value of valuation v(g) at all large primitive roots (`exists_content`, `eventually_unit_value`, reuse).
7. HTLJ4 `rational_approx` (Lemma I, part 1): g_i = P_i/d mod pi^M, d(zeta) unit for large N (from ExpandsMod / `exists_quotient`).
8. HTLJ4 `lagrange_small` (Lemma I, part 2): polynomial Q of degree <= Bd with v(Q(zeta)) >= M at Bd+1 primitive N-th roots (unit differences) has all coefficients of valuation >= M.
9. HTLJ4 `coeffs_small_of_values` (Lemma I): combines 7, 8.
10. HTLJ5 `vandermonde_val` (Lemma V step 1 for one j): det of (u_i^(N0+p l)) over l < r is a unit times prod (u_i^p - u_k^p); finite valuation. Uses `Matrix.det_vandermonde`.
11. HTLJ5 `adjugate_bound`: W x = s with v(s) >= M implies v(x) >= M - v(det W).
12. HTLJ5 `lemmaV`: for units u_i of W with u_i^p pairwise distinct (units in Z_p cast), N^j factor divides out; there is delta with (V1) => v(x_i) >= M - delta.
13. HTLJ6 `rat_pow_inj`: b -> b^p injective on the family (p odd: Q has no p-th roots of unity but -1 with p odd fine; p = 2: hsign).
14. HTLJ6 `block_choice`: I_0, w, B, w', theta from the minimal annihilator.
15. HTLJ6 `star_inequality` (inequality (*)): v(sum_{i in B} N^j u_i^N g_i(zeta)) >= N theta - v(D!), from 4, 2, 14 (outside B: size N w').
16. HTLJ7 `contradiction_step`: M = A + delta + 1; 9, 12 give v(g_i) >= A+1 for i in B, contradiction (Theorem 1 step 2).
17. HTLJ7 `block_place_indep`: DiffIndep over W (no more than `fun i => lambertJ j (b i)` with b i in W as above).
18. HTLJ8 `witt_cast`: rational b_i with v_p >= 1 become p^w u, u a W-unit (Z_(p) -> W), v computed via `realVal`.
19. HTLJ8 `lambertJ_block_indep` (capstone), via `DiffIndep.transfer` as in `of_places'`.
20. HTLJ8 `lambertJ_block_indep_C`: L = C, and corollary j = 0, b_i = p^i style (sanity: matches `lambert_pow_indep` hypotheses for r = 1).
21. HTLJ8 `corollary_equal_val`: example b = (2, 6) at p = 2 (equal valuation) and (3, 6, 12) at p = 3.
22. (optional) HTLJ8 `DiffIndep.add_DA` (Lemma S, additive twin of `mul_DA`, HTUN14) only for Theorem 2 / inverses; NOT needed for Statement L.
23. (optional) confluent determinant for several j with same b; NOT needed for Statement L.

Lemmas 22 and 23 are outside Statement L and not planned.

## Reuse (statements unchanged)

HT.DiffIndep, evalADEs (HTIndep/HTIndepCore); `point_bound'` as template; `taylor_sq_zero'`, `eval₂_sub_mem'`, `evalADEs_congr`,
`Rel.evalADEs`; ExpandsMod, Rel, Pol, geom, qsum, `qsum_C_dvd`, `propB_data` (HTLocal/HTIndepData) as templates;
`lambertJ`, `lambertJ_eq_qsum`, `map_lambertJ` (HTUN9); `exists_place_witt` pattern, `realVal` (HTPlaces, HTField);
`DiffIndep.transfer`, `.fraction`, `.of_map`, `.extend` (HTIndepTransfer); `exists_content`, `eventually_unit_value` (HTCriterion).
The existing `RootPlace` carries ONE odd root per N, i+3 <= N i; it cannot serve Lemma I (needs all primitive N-th roots, all N prime to p),
so item 1 is new. `indep_general` assumes a linear order of the exponents, so the block step (items 3-5) is new.

## Expected size

| File | Lines |
|---|---|
| HTLJ1 (items 1-2) | 450 |
| HTLJ2 (3-4) | 550 |
| HTLJ3 (5-6) | 350 |
| HTLJ4 (7-9) | 400 |
| HTLJ5 (10-12) | 350 |
| HTLJ6 (13-15) | 450 |
| HTLJ7 (16-17) | 250 |
| HTLJ8 (18-21) | 250 |
| Total | about 3000, with debugging risk on HTLJ2 and HTLJ4 (ExpandsMod / ideal-quotient bookkeeping) |

Memory: HTIndepCore-style files peak near 2500 MB; HTLJ2 must import only HTIndepCore, not SF*.

## Hand-proof points to attack first in Lean

Lemma V Step 2 is not needed for Statement L. Lemma K uses n >= 0 (add the hypothesis). Letter M is used twice in Theorem 1 (rename).

## STATUS (final): COMPLETE. Files HTLJ1..HTLJ12 (see build_list_lj.txt), no sorry/native_decide/axioms.
Capstone `HT.LJ.lambertJ_block_indep` (HTLJ12): axioms [propext, Classical.choice, Quot.sound].
W-level theorem `HT.LJ.lj_W` (HTLJ10). Deviation from plan: 12 files; Dirichlet replaced by
`Nat.exists_prime_gt_modEq_one` (PrimesInAP import exceeds the 3000 MB cap). No false step found.

## Added 2026-12-23 (ll)

Plan written 2026-12-23, before any Lean. Sources: internal research notes.
Build only with `./build_par.sh`; file order in `build_list_ll.txt`. NOTES.md and build_all.sh are not touched.

## 1. Exact Lean statement (final file HTLL8)

    structure LL.Wr (F) [Group F]          -- restricted wreath product F wr Z: (lamp : Z -> F with finite mulSupport, pos : Z)
    LL.gen (b : Bool) (f : F) : Wr F        -- b = true: f t = (delta_f, 1); b = false: (f t)^-1
    LL.S F : Finset (Wr F)  := image of gen -- the 2|F| generators {ft}^{+-1}
    LL.cogrowth S n := Fintype.card {w : Fin n -> S // (List.ofFn fun i => (w i : Wr F)).prod = 1}   -- same text as HK.cogrowth (HKSet)
    theorem LL.cogrowth_ht (F) [Group F] [Fintype F] [Nontrivial F] :
      HT.Hypertranscendental (PowerSeries.mk fun n => ((cogrowth (S F) n : ℕ) : ℂ))
    theorem LL.lamplighter_ht : same for F = Multiplicative (ZMod 2)  (Grigorchuk-Zuk generators)

`HT.Hypertranscendental f` (HTCriterion): no nonzero P in C[X][Y_0, Y_1, ...] with P(f, f', f'', ...) = 0, i.e. no algebraic
differential equation over C[z]; by `Hypertranscendental.ratFunc` (HTTransfer) the same over C(z).
The count is the true word count in the group (Lean `Group` instance on `Wr F`, proved), not a closed form.
Proved over Q (coefficients), then `Hypertranscendental.extend` to C.

## 2. Mathematics, checked by exact computation (scratch Rust/PARI, peak < 250 MB, deleted afterwards)

m = |F|, rho = 1/m, q = x^2, Y = x/(1+x^2) (so Y^2 = q/(1+q)^2), b_n = a_n/m^n.
* V1 (Rust, S_3 wr Z, nonabelian, n <= 8, every reachable group element, 5.6 million states): the number of words of length n
  equal to (eta, K) is  sum over +-1 paths g from 0 to K with supp(eta) in E(g) of m^(n-|E(g)|),  E(g) = set of edges crossed.
  0 mismatches (a_n = 12, 576, 32400, 2125440). This target-general form is what the induction needs.
* V2 (PARI): closed walks from 0 in the strip [-p, r]: sum_j N_{2j} (q/(1+q)^2)^j = g(p,r) :=
  (1+q)(1-q^(p+1))(1-q^(r+1)) / ((1-q)(1-q^(p+r+2))); p,r <= 3.
* V3: exact-range counts C_e = sum_{p+r=e} [g(p,r)-g(p-1,r)-g(p,r-1)+g(p-1,r-1)] = S_e - 2S_(e-1) + S_(e-2), S_e = sum_{p+r=e} g(p,r);
  C_e = 2(1+q)/(1-q) (phi(e+2) - 2 phi(e+1) + phi(e)), phi(N) = N q^N/(1-q^N), e >= 1; C_0 = 1. Also from raw walk counts.
* V4: the Dirichlet family  gh_K = alpha (x^K - x^(2r+2-K)) (K >= 0), beta (x^-K - x^(2p+2+K)) (K <= 0), 0 outside [-p, r],
  alpha = (1+q)(1-q^(p+1))/((1-q)(1-q^D)), beta = same with r, D = p+r+2, solves  V_K = delta_K0 + Y(V_(K-1)[edge] + V_(K+1)[edge]).
* V5: sum_e rho^e C_e = (1+q)/(1-q) (1 - 2(m-1) q/(1-q) + 2(m-1)^2 L_{1/m}(q)), L_a = sum_k k a^k q^k/(1-q^k), m = 2,3,4 to q^14;
  the resulting series gives a_n = 1, 4, 32, 304, 3200, 35904 (m = 2), as in REVIEW.
Abel step (finite, by induction on K, boundary = phi(K+1), phi(K+2) of order > K):
  sum_{e=1}^K rho^e (phi_(e+2) - 2 phi_(e+1) + phi_e) = rho phi_1 + rho^2 (1-2m) phi_2 + (m-1)^2 sum_{N=3}^K rho^N phi_N + boundary.
Then  A(Y/m) = (1+q)/(1-q) (1 - 2(m-1) q/(1-q) + 2(m-1)^2 iota(L_{1/m})),  iota(f)(x) = f(x^2).  (Review: Prop. 3, verified.)

Proof of the theorem from this, all over Q: if A were differentially algebraic (DA), then A(Y/m) is DA (composition with a rational
series, new lemma; `Y` and `dq Y` are algebraic over Q[x]), hence iota(L_{1/m}) is DA (closure: HTUN5 `DA.mul/sub/inv/of_mul_left`),
hence L_{1/m} is DA only if... no: the direction used is `Hypertranscendental.of_evenPart`: L_{1/m} HT ==> iota(L_{1/m}) = dbl L HT.
`HT.UN.lambertJ_ht' 1 (1/m)` gives L_{1/m} HT (GoodParam' (1/m): rational, m >= 2). Contradiction.
So the duality a <-> 1/a and the x -> x^2 change of variable are not needed separately: the Lean analytic input is exactly
lambertJ_ht' with j = 1, a = 1/m. No new classical input.

## 3. Lemmas (<= 20)

| # | File | Statement |
|---|---|---|
| 1 | HTLL1 | `Wr F` is a group; `gen`, `S F`, `card S = 2|F|`; words over `S` = words over `Bool x F` (`cogrowth_eq`) |
| 2 | HTLL1 | `cogrowthSeries`, definition only |
| 3 | HTLL2 | paths `Fin n -> Bool`; `endp`, `edgs`; append recursion `PS (n+1) K Phi = sum_b PS n (K - step b) (Phi o insert e)` |
| 4 | HTLL2 | edge set of a walk 0 -> K is `Ico lo hi`, `lo <= min 0 K`, `hi >= max 0 K`; `|E| <= n` |
| 5 | HTLL3 | word-count recursion `cnt (n+1) h = sum_{(b,f)} cnt n (h gen(b,f)^-1)` |
| 6 | HTLL3 | target-general formula: `cnt n (eta,K) = m^n PS n K (E |-> [supp eta in E] rho^|E|)` (induction on n; pointwise lemma sum_f ... = m [..] rho^|insert|) |
| 7 | HTLL4 | strip recursion `V_K = [K=0] + X (flag V_(K-1) + flag V_(K+1))` for confined walk counts, and its `subst Y` |
| 8 | HTLL4 | uniqueness of solutions (order argument) |
| 9 | HTLL4 | explicit solution; value at 0 is `g(p,r)` (also `1` if p < 0 or r < 0) |
| 10 | HTLL5 | exact range: for a closed walk with E nonempty, `sum_{p+r=e} (ind differences) = [|E| = e]`; `c_n(e) = sum_{p+r=e} DeltaDelta N'` |
| 11 | HTLL5 | series `S_e`, `C_e`; coefficient of `sum_n b_n Y^n` equals `sum_{e<=N} rho^e [x^N] C_e` |
| 12 | HTLL6 | `phi_N` series, relation `phi_N (1-q^N) = N q^N`, coefficients of `iota L` |
| 13 | HTLL6 | Abel step and rational identity: `A(Y/m) (1-q) = (1+q)(1 - 2(m-1) psi_1 + 2(m-1)^2 iota L)` |
| 14 | HTLL7 | composition: `DA f ==> DA (f.subst r)` for `r` with `(r, dq r)` algebraic over `Q[x]` |
| 15 | HTLL8 | `cogrowth_ht`, `lamplighter_ht`, `#print axioms` |

Existing files used: HTUN10 (`lambertJ_ht'`, `GoodParam'`), HTUN5/HTAL1 (DA closure), HTParity (`of_evenPart`, `dbl`),
HTTransfer (`extend`), HTCriterion/HTCore (`Hypertranscendental`, `dq`), HKSet (definition of cogrowth, copied, not imported:
HKSet imports GL(82)). Not reused: HTWreath* (closed form of a different series), HTBr*/HK* counts.
Expected size: 1300 to 1800 lines in 8 files.

## 4. Review remarks that affect the Lean statement
* REVIEW correction 1: the paper's cor:lambert covers j = 0 only; this is now closed by HTUN9/HTUN10 (`lambertJ_ht'`).
* REVIEW2: Pak's Problem 2.17 assumes a polynomial-time word problem for the group; lamplighter groups have one.
  This is a remark on the problem, not a hypothesis of the Lean theorem.

## 5. Outcome (2026-12-23)
Done, 15 files HTLL1..HTLL15 (build order in `build_list_ll.txt`), 1801 lines, each built with `./build_par.sh`
(peak RSS 2.2 to 2.85 GB under the 3000 MB cap). No sorry, no native_decide, no new axioms;
`#print axioms LL.cogrowth_ht` and `LL.lamplighter_ht`: propext, Classical.choice, Quot.sound.
Capstones (HTLL15): `LL.cogrowth_ht` (every finite F with Nontrivial F; `cogrowth (S F) n` is the Lean count of words of
length n over {(delta_f,1)^{+-1}} equal to 1 in `Wr F`) and `LL.lamplighter_ht` (F = Multiplicative (ZMod 2),
generators t^{+-1}, (a t)^{+-1}). Conclusion: `HT.Hypertranscendental` over C.
Actual file split differs from the plan: HTLL5/6 = strip sums and Abel step, HTLL7 = composition, HTLL8..11 = exact
edge-count series, HTLL12..14 = assembly, HTLL15 = capstone. No hand step was found false.
Not formalised: Pak's Problem 2.17 remark (word problem), nothing else outstanding for this statement.

## Added 2026-12-23 (pt)

Files (build with ./build_par.sh, peak 2.8 GB for HTLL20, others ~1.8 GB), order in build_list_pt.txt:
HTLL16 pure two-list algorithm `wp`, `wp_correct : wp w = true <-> (w.map gen).prod = 1` (no machine, no time).
HTLL17 Mathlib `Turing.FinTM2` `wpTM F` (stacks inp,left,right,out; labels main,loop,drR,drL), exact one-step lemmas.
HTLL18 exact step counts: `run_exact`, plus `runWP_len`.
HTLL19 `wpComputable : TM2ComputableInPolyTime (fun w => w) (fun b => [b]) wordTrivial`, time = 2*X+5.
HTLL20 `wordProblem_polyTime`, `wordProblem_linearTime`, `cogrowth_eq_wordTrivial`, `cogrowth_ht_polyTime`.
No sorry, no native_decide, no axioms beyond propext/Classical.choice/Quot.sound (printed in HTLL20).

## What is certified
For every finite group F (in `Type`, Group, Fintype, DecidableEq): a deterministic multi-stack Turing machine
(Mathlib `Turing.TM2`, finite K, Lambda, sigma, finite stack alphabets) started on the input stack holding the word
`w : List (Bool x F)` (one symbol per generator label; (true,f) = f t, (false,f) = (f t)^-1, as `LL.gen`) halts with
`[b]` on the output stack, all other stacks empty, where `b = decide ((w.map gen).prod = 1)`, in at most 2|w|+5
applications of `TM2.step`. `cogrowth_ht_polyTime` adds: cogrowth numbers = number of accepted words of length n, and
the cogrowth series is hypertranscendental (for F nontrivial).

## What is NOT certified
- One `TM2.step` runs a whole statement block (at most 4 stack operations here: pop/peek/push/load/branch/goto).
  Constant factor only, but the bound 2n+5 is in blocks, not in elementary operations.
- Passage from Mathlib TM2 to a textbook one-tape/multitape machine with an explicit time bound is not formalised
  (classical, polynomial overhead).
- Independence of generating set; uniformity in F (machine depends on F, as in Pak's per-group convention).
- Input encoding: one stack symbol per letter, alphabet Bool x F (finite). Output [b].
- That this settles Pak's Open Problem 2.17 (informal "explicit"): not claimed.
- `wordTrivial` itself is defined with classical `decide` (spec only); the machine is the computable content.

## Added 2026-12-23 (alg)

## What the paper claims
- thm:Pa(ii): `a != 0` transcendental, or algebraic and not an algebraic unit => `P_a = prod(1-a q^n)` and `1/P_a`
  have no algebraic differential equation over C(q).
- Proof, case A (`a` transcendental, or `v_p(a) > 0` for some prime p of Q(a)): `1/P_a = sum a^k q^k/(q;q)_k`, cor:Phi
  (criterion prop:B at Teichmuller-type roots of unity `zeta` of orders N, `p` not dividing N, in the unit group of the
  integers of an extension of Q(a) with the valuation `v_p`). Case B (non-unit with `v_p(a) <= 0` for all p, i.e. `1/a`
  has `v_p > 0`): reduction to case A for `1/a` through `Theta_a = (1-a) P_a P_{1/a} (q;q)_inf` and lem:theta
  (`P_a P_{1/a}` differentially algebraic). In Lean case B is DONE for rational `a` (`GoodParam'`, HTUN8 `DA_prodS_pair`).
- cor:lambert: same `a`, any `j >= 0`: case A by prop:B with `r_k = k^j q^k/(1-q^k)`; case B via `L_a - L_{1/a}` and
  the Weierstrass/Eisenstein ring. Lean has `j = 0` only (HTUN8 `lambert_ht'`), and `j >= 0` for a single rational/transcendental `a`.

## What case A needs for irrational algebraic `a`
A DVR `V` of characteristic 0 with `RootPlace V V` (HTPlaces): `pi` uniformiser, odd `N_i >= i+3`, `c_i^N_i = 1`,
`N_i` unit, `1 - c_i^j` unit for `N_i` not dividing `j`, `c_i - c_j` unit; and a ring hom `Q(a) -> Frac V` with
`a -> nonzero non-unit`. `W(k)` has `Frac W(k)` unramified over `Q_p`, so a ramified `Q(a)_p` does NOT embed: one needs
the maximal unramified extension of the completion `Q(a)_p`, or an equivalent DVR with residue field containing
roots of unity of unbounded odd order. Then `Hypertranscendental.transfer` (HTTransfer) with `F = Q(a)`.

## Mathlib (checked in with_mathlib)
Has: `IsDedekindDomain.HeightOneSpectrum`, `adicCompletion`, `adicCompletionIntegers` (complete DVR, FINITE residue
field), `NumberField.RingOfIntegers`, `Valuation.Extension` basics, `WittVector` (alg. closed residue field only),
`minpoly.exists_algEquiv_of_root'`, `IsAlgClosed.lift`. Does NOT have: the maximal unramified extension of a local
field, Cohen structure theorem, Hensel-lifted Teichmuller lifts over a ramified complete DVR with residue field
extension tower, or a DVR union-of-unramified-DVRs lemma (value group stays Z).

## Estimate for the general case (route R1)
Build `V = union_m O_p[T]/(f_m)` (unramified towers, `f_m` lifts of irreducible polynomials over `F_q`, Hensel for
compatible embeddings), prove it is a DVR with uniformiser `pi` and `Z`-valued `realVal`, extract `c_i` as
Teichmuller-type lifts, embed `Q(a)`, and prove `v_p(a) > 0` from `HeightOneSpectrum.valuation < 1`: about 3000-5000
lines, 40-80 h. Not attempted.

## Ranked ways (and what was found)
1. R1 above (full case, valuation theory, > 1500 lines).
2. Specialisation / automorphism reduction to the transcendental case: does NOT work (`a` algebraic is not a
   specialisation-stable condition; `a = 1` is a bad algebraic point, so no soft argument can exist).
3. Components over Q (write `f = sum e_i f_i`): `f_i` rational series but of the form `sum_{k = r mod m} ...`; the pole
   coefficient at `k = N` may vanish for the odd `N` that the places force. Dead.
4. Norm `prod_sigma P_{sigma a} = prod_n Q(q^n)`, `Q` the reversed minimal polynomial: needs a new theorem on `prod_n Q(q^n)`
   (multi-index sums, higher-order poles). Not covered by the criterion as stated.
5. **Radical base change `a -> a^2` (DONE, no valuations).** If a field endomorphism `sigma` sends `c` to `-c`, then
   `P_c P_{-c} = P_{c^2}(q^2)` and `L_c + L_{-c} = 2 L_{c^2}(q^2)`; products, conjugates and `of_evenPart` give
   `HT(P_{c^2}) => HT(P_c)` (resp. Lambert). Iterating from a rational `b` (HTUN8, all rational `b != 0, 1, -1`,
   including `b = 1/n`) covers `a` with `minpoly Q a = X^(2^k) - b`.
6. Same with `d`-th roots, `d` not a power of 2: needs the `d`-section analogue of `of_evenPart` (substitution
   `q -> q^d` commutes with `q d/dq` up to the factor `d`; split the coefficients of `K[q]` by residue mod `d`), about 300 lines, then
   `prod_{omega^d = 1} P_{omega a} = P_{a^d}(q^d)` (`IsPrimitiveRoot.pow_sub_pow_eq_prod_sub_mul`) and conjugacy
   from `minpoly = X^d - b`. Not done.

## Files (build_list_alg.txt, build with ./build_par.sh; each `#print axioms` = propext, Classical.choice, Quot.sound)
- HTAL1: `DA.mul`, `DA.map`, `map_prodS`, `prodS_mul_neg`, `evenPart_expand`, `prodS_ht_of_sq`.
- HTAL2: `prodS_ht_pow2_QB` (over AlgebraicClosure Q), `prodS_ht_pow2` (any char-0 field K).
- HTAL3: `lambert_add_neg_even`, `lambert_ht_of_sq`.
- HTAL4: `lambert_ht_pow2_QB`, `lambert_ht_pow2`.
Hypothesis of the capstones: `minpoly Q a = X^(2^k) - C b`, `b` rational, `b != 0, 1, -1`. Examples: sqrt 2, 2^(1/4),
sqrt(1/3), sqrt(-2) (b = -2... with k=1: minpoly X^2+2). Not covered: non-radical algebraic `a` such as roots of
`x^2 - 2x - 2`, `1 + sqrt 3`; units are not an issue for the product only when `a^(2^k)` is rational.
Gotcha: inside HT files `AlgebraicClosure Q` instances (`Algebra.IsAlgebraic`, `Normal`) are not found by inference;
HTAL2 builds them with `convert AlgebraicClosure.isAlgebraic Q` and `IsAlgClosure.normal`.

## Added 2026-12-23 (pt2)

Build with ./build_par.sh (prereqs HTLL1, HTLL16-19 must have oleans). Order: build_list_pt2.txt. All three built, no sorry,
no native_decide, no new axioms; `#print axioms` gives [propext, Classical.choice, Quot.sound] on every capstone.
HTLL1-20 untouched. Peak RSS ~1.8 GB each.

## HTLL21 (imports HTLL1): `gen` generates `Wr F`
- `LL.gen_subgroup_closure F : Subgroup.closure (Set.range gen) = ⊤`
- `LL.gen_closure : Submonoid.closure (Set.range gen) = ⊤` (letter set is closed under inverses)
- `LL.exists_word h : ∃ w : List (Bool × F), (w.map gen).prod = h`
No finiteness hypothesis on F. Proof: delta f k = (f at k, lamplighter 0) is up f * (up 1)^-1 conjugated by up 1; finite-support
induction (Finset.induction_on) on pos-0 elements; then multiply by (up 1)^(-pos).
Certifies: S generates F wr Z. Does not certify anything about complexity.

## HTLL22 (imports HTLL19, HTLL21): independence of the finite generating set
- `WP g w := decide ((w.map g).prod = 1)` for letters `g : α → G`; `WP_subst`: `WP h w = WP g (w.flatMap σ)` when
  `((σ b).map g).prod = h b`; `length_flatMap_le`; `exists_subst` (finite β, monoid-generating g: σ and uniform bound m).
- `polyTime_precomp`: from `TM2ComputableInPolyTime (fun w : List A => w) eb f` build, for any `e : I → List A` with
  `f (e w) = f' w`, the same machine and polynomial with encoding `e`.
- `polyTime_anyGenerators` (any monoid G, finite family h, hypothesis: letters of g generate G as a monoid): exists σ, m, and
  c' : TM2ComputableInPolyTime (fun w : List β => w.flatMap σ) eb (WP h) with c'.tm = c.tm, c'.time = c.time, and for all w:
  |w.flatMap σ| <= m|w| and c'.time.eval |w.flatMap σ| <= c.time.eval (m |w|).
- `monoid_closure_letters`: for a group generating family g (Subgroup.closure = ⊤) the letters `Sum.elim g (g ·)⁻¹` generate as monoid.
- `wordProblem_anyGenerators` (F finite group): for every finite family h : β → Wr F (so every finite generating set), exist σ, m
  with product condition, bound m, and a machine with time 2X+5 for WP h on the input encoding `w.flatMap σ`; step count
  <= 2 m |w| + 5.
WHAT IS CERTIFIED: the same FinTM2 machine decides the word problem of the new generating set on the recoded input, within the
same polynomial evaluated at the recoded length (<= m n). WHAT IS NOT: that a Turing machine (or finite transducer) computes
the recoding w -> w.flatMap σ. In Mathlib's structure the encoding `ea` is an arbitrary function, so the substitution lives
there; it is a letter-by-letter homomorphism of free monoids and any reader must be told so. The in-machine version (composition,
Mathlib `proof_wanted TM2ComputableInPolyTime.comp`) is NOT done. Nothing is claimed for infinite generating sets (finiteness of β
is used, via Finite β, to get m). Independence is stated as an implication in either direction (swap roles); no Iff with identical
encodings.

## HTLL23 (imports HTLL19): block -> elementary statement counter
- `Turing.TM2.Stmt.ops`, `stepAuxOps` (mirrors `stepAux`), `stepAuxOps_le`, `runOps`, `runOps_le : runOps M n c <= n * B` if every block has ops <= B.
- `LL.mProg_ops : (mProg F l).ops <= 6`.
- `LL.wordProblem_elementaryOps w`: exists k, Reach k init final, k <= 2|w|+5, runOps (mProg F) k init <= 12|w|+30.
Certifies: at most 12n+30 elementary TM2 statements (push/peek/pop/load/branch/goto/halt counted once each) along the run.
Does NOT certify: that this is Mathlib's notion of a step (the counter is our definition, generic and 12 lines), the sharper
hand count 6n+3(|L|+|R|)+14 <= 9n+17 (not formalised), any one-tape/TM0 bound (B1/B2 of the report not done), binary alphabet.
Note: the report's bound 12n+30 is the best here; "at most 6 per block" is an upper bound by `ops` (longest path), as the report said.

## Added 2026-12-23 (tm)

Built with ./build_par.sh, order in build_list_tm.txt. No sorry/native_decide/axioms; #print axioms = propext, Classical.choice, Quot.sound. Existing HTLL files unchanged (HTTM4 adds `instance : Inhabited ML`, Fintype (MΓ F k)).
Peak 1.8 GB. About 640 lines. The untimed fallback was NOT needed; the timed bound is proved.

## Statement (HTTM4 `LL.wordProblem_oneTape_quadratic`)
Machine `wpTM0 F = TM1to0.tr (TM2to1.tr (mProg F))` : Mathlib `TM0.Machine` (one tape, each step ONE move or ONE write).
From `TM0.init (TM2to1.trInit MK.inp w)`, `StepsTo (TM0.step wpTM0) m init c` (exactly m steps), `TM0.step c = none` (halted),
`c.Tape.head.2 MK.out = some (wordTrivial w)`, and `m <= 3 (2n+5)(42n+106)` (n = |w|; = 252n^2+1266n+1590).
`wordProblem_oneTape_correct`: head output `some true` iff `(w.map gen).prod = 1`. `wpTM0_supports`: finite support (TM0.Supports with trStmts/trSupp); alphabet `TM2to1.Γ'` is Fintype.
HTTM5 `wordTrivial_reverse`: input convention, see below.

## Method
HTTM1: `StepsTo` (exact step count), `mw`, `tm1_to_tm0_steps`: one TM1 step costs <= mw+1 TM0 steps (Mathlib only has TransGen).
HTTM2: counted TM2->TM1: `aux_steps`, `stmt_steps`, `tr_respects_steps`, `tr_steps`. Reuses Mathlib `tr_respects_aux₂`, `stk_nth_val` unchanged. Block cost: stack action on stacks <= H costs 2H+3; dispatch 1.
HTTM3: `mw_tr <= 2`, so 1 TM1 step <= 3 TM0 steps; `tm2_to_tm0_steps`.
HTTM4: instantiation: acts <= 3, cost <= 6H+15, heights <= n + 3k (crude, no run invariant), k <= 2n+5 from HTLL18 `run_exact`.

## What it certifies
A finitely supported single-tape Post-Turing machine over a finite alphabet, started on the encoded input, halts within O(n^2) TM0 steps with the answer under the head.
## What it does NOT certify
- Input convention (Mathlib's, not removable): the tape holds w REVERSED, head on the last letter, first cell carries the bottom mark (extra track). Reading u from the head rightwards, the machine decides `wordTrivial u.reverse`, equivalent to the word problem of u with letters flipped (`flipL`). A prelude machine to avoid this is not built.
- Alphabet is Bool x (tracks of Option), not binary; no multitape/RAM statement; textbook quintuple format follows (TM0 is a special case) but is not formalised.
- Constants come from crude height bound (true heights <= n+1 would give about 36n^2 with a run invariant). Not optimised.
- Generating-set change / in-machine substitution not done.
- No false steps found in the REPORT's plan; its line estimate (600-950) was high.

## Added 2026-12-23 (w): Theorem W (HTW1 - HTW15); paper: Theorem `thm:W`, section `sec:arch`

Status: PROVED in Lean 4 / Mathlib (toolchain and Mathlib of ../with_mathlib), for every exponent D = kappa + 1 >= 1.
No sorry, no native_decide, no axiom. Every file ends with `#print axioms`; all print
`[propext, Classical.choice, Quot.sound]`.

Build: `./build_all.sh` compiles them (HTW1, HTW2, ..., HTW15, in this order, up to 8 attempts each). Alone:
`./build_par.sh HTW1.lean HTW2.lean HTW3.lean HTW4.lean HTW5.lean HTW6.lean HTW7.lean HTW8.lean HTW9.lean HTW10.lean HTW11.lean HTW12.lean HTW13.lean HTW14.lean HTW15.lean`
(order matters; about 1 minute; peak RSS 2874 MB under the 3000 MB cap).

### Final statement (HTW14.lean, definitions in HTW1.lean)

    def evalD (f : PowerSeries R) (P : MvPolynomial ℕ R[X]) : PowerSeries R :=
      MvPolynomial.eval₂ Polynomial.coeToPowerSeries.ringHom (fun j => (PowerSeries.derivative R)^[j] f) P
    def HyperT (f : PowerSeries R) : Prop := ∀ P : MvPolynomial ℕ R[X], P ≠ 0 → evalD f P ≠ 0
    def coefW (κ : ℕ) (a : ℂ) (n : ℕ) : ℂ := ∑ d ∈ n.divisors, (((n / d - 1 + κ).choose κ : ℕ) : ℂ) * a ^ d
    def serW (κ : ℕ) (a : ℂ) : PowerSeries ℂ := PowerSeries.mk (coefW κ a)
    def StatementW (κ : ℕ) : Prop := ∀ a : ℂ, a ≠ 0 → ‖a‖ < 1 → HyperT (serW κ a)

    theorem theoremW (κ : ℕ) : StatementW κ
    theorem theoremW_D1 (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1) :
        HyperT (PowerSeries.mk fun n : ℕ => ∑ d ∈ n.divisors, a ^ d)
    theorem theoremW_D2 (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1) :
        HyperT (PowerSeries.mk fun n : ℕ => ∑ d ∈ n.divisors, ((n / d : ℕ) : ℂ) * a ^ d)

serW κ a is the q-expansion of sum_{k>=1} a^k q^k / (1 - q^k)^(κ+1). HyperT: no nonzero polynomial with
coefficients in C[q], in any finite number of the variables f, f', f'', ..., vanishes. (Coefficients in C(q): clear
denominators; the project has HTTransfer.lean for that step, not re-done here.)

### Limits of what is in Lean

* `HyperT` / `evalD` are copies of `HT.Hypertranscendental` / `HT.evalADE`. HTW15 proves they are the same
  (`Iff.rfl`, `rfl`). HTW1 - HTW15 do not contain the single statement `HT.Hypertranscendental (serW κ a)`:
  importing HTCriterion together with HTW14 needs more than 3000 MB at import time. It is now `serW_hypertranscendental`
  in HTW16, built with a 3400 MB cap; see "Added 2026-12-23 (w2)".
* HTW1 - HTW15 contain no link between `serW` and the series of the other files (`HT.lambert`, `HT.prodS`). The link,
  the paper's Corollaries `cor:W1` and `cor:W2`, Lemma `lem:kronecker` and Lemma `lem:twist`(a) are in HTW16 - HTW21;
  see "Added 2026-12-23 (w2)". Lemma `lem:twist`(b) is not formalised.

### The proof that was formalised (differs from the hand write-up, same theorem, more general D)

The hand write-up (unpublished, D = 1, 2 only; "write-up" in the file headers) had sections 4 - 6 (truncation, explicit polar constants, two-constants lemma, Laurent extraction); these were
replaced by a softer argument; section 7 (Hardy class) was kept but the kernel integral was replaced.

1. Algebra (HTW2 `ht_of_sep`): if for all n and all P in the variables Y_0..Y_n, P(f) = 0 implies
   (dP/dY_n)(f) = 0, then f is hypertranscendental (least total degree). No minimal order / separant bookkeeping.
2. Fix P with P(f) = 0 and put S = dP/dY_n, h(q) = S(q, f(q), ..., f^(n)(q)), analytic in the disc (HTW5).
3. Boundary values (HTW8, HTW9): for almost every theta the point w = e^{i theta} is `Good` (not a root of unity,
   |1 - w^k| >= c/k^2, approximable by N-th roots of unity zeta within 8/N^2, infinitely many N), and
   f^(j)(x w) -> phi_j(w) as x -> 1- (Tannery).
4. Separant vanishes on the boundary (HTW10, HTW11, HTW12 `sep_boundary`): on the radius through zeta the terms
   with N | k of f^(j) equal zeta^(-j) times a positive series, of size between (1/2)|a|^N T_{j,N}(x) and
   (3/2)|a|^N T_{j,N}(x). Choose x_N with |a|^N T_{n,N}(x_N) = eps (intermediate value theorem). Then x_N -> 1,
   the orders j < n tend to 0, the order n stays in the annulus [eps/2, 3 eps/2], the other terms tend to
   phi_j(w). A limit point z gives P(w, phi_0, ..., phi_n + z) = 0 with eps/2 <= |z| <= 3 eps/2. This for
   eps = 4^(-l) gives infinitely many zeros of a polynomial in z, so it is zero, so S(w, phi(w)) = 0.
   Hence h(x w) -> 0 along almost every radius.
5. Hardy bound (HTW4, HTW13 `hardy_bound`): |h|^p <= C (1 + sum_k c_k |1 - z^k|^(-1/2)) with sum c_k finite, and
   |u|^(-1/2) <= sqrt 2 * Re u^(-1/2) for Re u > 0; the right side is the real part of an analytic function, so
   its circle average is its value at 0 (mean value property). No kernel integral, no change of variables.
6. Hardy uniqueness (HTW3, Jensen's formula): an analytic h with bounded means of |h|^p and radial limit 0 almost
   everywhere is 0. Then `eq_zero_of_ev` gives S(f) = 0 as a formal series (HTW14).

### Files

| file | content | main names |
|---|---|---|
| HTW1 | definitions, final statement as a Prop | evalD, HyperT, coefW, serW, StatementW, coefW_zero, coefW_one |
| HTW2 | separant criterion | ht_of_sep |
| HTW3 | Hardy uniqueness via Jensen | hardy_uniqueness |
| HTW4 | Hardy majorant, (sum x)^s <= sum x^s | kernel_re, hardy_majorant, rpow_tsum_le |
| HTW5 | power series with polynomially bounded coefficients as analytic functions | PB, ev, ev_evalD, eq_zero_of_ev |
| HTW6 | the terms q^k/(1-q^k)^(κ+1), Cauchy estimate | tser, G, Gd, norm_Gd_le |
| HTW7 | serW as the sum of its terms, all derivatives | ev_tsum, serW_family, PB_serW |
| HTW8 | Diophantine boundary points, almost every point is good | Good, ae_good |
| HTW9 | boundary function, Tannery | phi, tendsto_terms, radial_tendsto |
| HTW10 | positivity on a radius through a root of unity | TR, twist, TR_le_of_dvd, TR_le_add, TR_unbounded, polar_bounds |
| HTW11 | polynomial lemmas | tendsto_eval₂, eval₂_congr_vars, lineHom, line_root_imp |
| HTW12 | limit along roots of unity | polar_part, sep_bound, b_small, NP_tendsto, exists_root_annulus, sep_boundary |
| HTW13 | Hardy bound for S(q, f, ..., f^(n)) | poly_bound, norm_Gd_le', hardy_bound |
| HTW14 | Theorem W | theoremW, theoremW_D1, theoremW_D2 |
| HTW15 | HyperT = HT.Hypertranscendental | hyperT_iff, evalD_eq |

There is no pre-existing file changed. HTW1 - HTW14 do not import any other HT* file.

### Six cosmetic remarks of the last review of the hand write-up

They concern explicit constants and remarks in write-up sections 4 - 5 (e^2 versus e^(1/4) in Lemma 4.1, the
threshold 900 -> 209, the range of C10 for real a only, the remark B_1 = [0,1], "S has degree <= d - 1", the double
count of eta for D = 1 in Lemma 5.3). None of these constants or lemmas occurs in the Lean proof (sections 4 - 5
are bypassed; the degree drop is `totalDegree_pderiv_lt` inside `ht_of_sep`). They concern the hand write-up only.

### Remarks for later

* Memory: analysis imports alone are 2740 - 2880 MB; keep new files small. HTCriterion + analysis does not fit.
* The paper prints a complete proof that follows the Lean proof (steps 1 - 6 above; paper section 4.2, Lemma 4.2 to
  Proposition 4.15), valid for all D >= 1, not the hand write-up. The printed proof has had one AI pass (its author's) and no
  independent review.

## Added 2026-12-23 (w2): Theorem W in the project vocabulary, Corollaries `cor:W1`, `cor:W2` (HTW16 - HTW21)

Date 2026-12-23. Lean v4.30.0, Mathlib of `../with_mathlib` (read-only). No `sorry`, no `native_decide`, no added
axiom. Every file ends with `#print axioms`; every line printed is `[propext, Classical.choice, Quot.sound]`.
No earlier file was changed.

### Memory, and the one deviation from the 3000 MB cap

A Lean process that imports `HTCriterion` (where `HT.Hypertranscendental` is defined) together with the analysis
files behind `HTW14` needs more than 3000 MB for the import alone: four runs under `build_par.sh` were killed at
3009 - 3038 MB (also with `LEAN_NUM_THREADS=1`); the true peak is 3045 MB. This cannot be avoided by a bridge file:
a non-`module` Lean file loads the full transitive closure of its imports, and any environment that contains the
theorem `HT.Hypertranscendental (serW κ a)` contains both closures.

So the three files that state results in `HT.Hypertranscendental` AND depend on Theorem W (HTW16, HTW20, HTW21) were
built with `build_w2.sh`: identical to `build_par.sh` except cap 3400 MB, one Lean at a time, start only at >= 55%
free memory (measured at start: 62%, 57%, 66%). Peaks: 3045, 3130, 3096 MB. Everything else (all real proof work:
HTW17, HTW18, HTW19) is under the 3000 MB cap. `build_all.sh` uses `build_w2.sh` for these three files and for
HTQuasimodMain.

Build order and measured peaks (2026-12-23):

| file | cap | peak RSS | imports |
|---|---|---|---|
| HTW17 | 3000 | 2842 MB | HTUN8, HTW1 |
| HTW18 | 3000 | 2703 MB | Mathlib only (NumberField embeddings, IntermediateField.Adjoin) |
| HTW19 | 3000 | 1600 MB | HTTransfer, Mathlib.Analysis.Complex.Basic |
| HTW16 | 3400 | 3045 MB | HTCriterion, HTW14 |
| HTW20 | 3400 | 3130 MB | HTW16, HTW17, HTW18, HTW19 |
| HTW21 | 3400 | 3096 MB | HTW20, HTPL7 |

### Files

| file | content | main names | cap |
|---|---|---|---|
| HTW16 | Theorem W as `HT.Hypertranscendental` | `serW_hypertranscendental` | 3400 |
| HTW17 | `serR` (the series over any ring), link with `HT.lambert`, `HT.prodS`; log-derivative step | `serR`, `serR_complex`, `map_serR`, `serR_zero`, `serR_one`, `Dq_prodS'`, `DA_logDeriv`, `prodS_ht_of_serR`, `serR_ht_of_prodS`, `prodS_ht_iff`, `prodS_inv_ht_of_serR` | 3000 |
| HTW18 | Kronecker consequence (paper Lemma `lem:kronecker`) | `exists_embedding_norm_lt_one` | 3000 |
| HTW19 | Galois twist (paper Lemma `lem:twist`(a)) | `of_embedding` | 3000 |
| HTW20 | Corollary W1; Corollary W2 Case 2; form over C(q) | `serR_ht_disc`, `lambert_ht_disc`, `prodS_ht_disc`, `prodS_inv_ht_disc`, `serW_ratFunc`, `serR_ht_of_inv_integral`, `lambert_ht_of_inv_integral`, `prodS_ht_of_inv_integral`, `prodS_inv_ht_of_inv_integral`, `prodS_ht_unit`, `lambert_ht_unit` | 3400 |
| HTW21 | Corollary W2, all cases | `prodS_ht_all`, `prodS_inv_ht_all`, `lambert_ht_all`, `serR_one_ht_all`, `corollaryW2` | 3400 |

All names are in the namespace `HT.W`.

### Statements as proved

Vocabulary: `HT.Hypertranscendental f` (HTCriterion): no nonzero `P : MvPolynomial ℕ R[X]` has `HT.evalADE f P = 0`
(coefficients in `R[q]`). `HT.prodS a` = prod_{n>=1} (1 - a q^n) (HTProd). `HT.lambert a` = sum_n (sum_{d|n} a^d) q^n
(HTLambert). `serW κ a` (HTW1) and `serR κ a` (HTW17, any commutative ring; `serR κ a = serW κ a` over C by `rfl`)
= sum_{k>=1} a^k q^k/(1-q^k)^(κ+1).

Step 1 (HTW16, HTW20):

    theorem serW_hypertranscendental (κ : ℕ) (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1) :
        HT.Hypertranscendental (serW κ a)
    theorem serW_ratFunc (κ : ℕ) (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1) {𝓚 : Type*} [Field 𝓚]
        [Algebra ℂ[X] 𝓚] [IsFractionRing ℂ[X] 𝓚] (φ : 𝓚 →+* ℂ⸨X⸩)
        (hφ : ∀ p : ℂ[X], φ (algebraMap ℂ[X] 𝓚 p) = HahnSeries.ofPowerSeries ℤ ℂ (p : PowerSeries ℂ))
        (P : MvPolynomial ℕ 𝓚) (hP : P ≠ 0) :
        MvPolynomial.eval₂ φ (fun j => D^[j] (HahnSeries.ofPowerSeries ℤ ℂ (serW κ a))) P ≠ 0

The project's definition has coefficients in C[q]; no lift is needed for it. `serW_ratFunc` is the form over C(q)
(the existing `Hypertranscendental.ratFunc`; such a `φ` exists by `HT.exists_ratFunc_hom`).

Step 2, Corollary W1 (HTW17, HTW20):

    theorem Dq_prodS' (a : R) : HT.UN.Dq (HT.prodS a) = -(serR 1 a) * HT.prodS a        -- any commutative ring
    theorem prodS_ht_iff (a : K) :                                                       -- any field, char 0
        HT.Hypertranscendental (HT.prodS a) ↔ HT.Hypertranscendental (serR 1 a)
    theorem lambert_ht_disc (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1) : HT.Hypertranscendental (HT.lambert a)
    theorem prodS_ht_disc (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1) : HT.Hypertranscendental (HT.prodS a)
    theorem prodS_inv_ht_disc (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1) : HT.Hypertranscendental (HT.prodS a)⁻¹

Step 3, Corollary W2 (HTW18 - HTW21); `K : Type`, `[Field K] [CharZero K]`:

    theorem exists_embedding_norm_lt_one (a : K) (h0 : a ≠ 0) (ha' : IsIntegral ℤ a⁻¹)
        (hru : ∀ n : ℕ, 0 < n → a ^ n ≠ 1) :
        ∃ φ : ℚ⟮a⟯ →+* ℂ, φ (IntermediateField.AdjoinSimple.gen ℚ a) ≠ 0 ∧
          ‖φ (IntermediateField.AdjoinSimple.gen ℚ a)‖ < 1
    theorem of_embedding (S : ∀ {R : Type} [CommRing R], R → PowerSeries R)
        (hS : ∀ {R R' : Type} [CommRing R] [CommRing R'] (i : R →+* R') (a : R),
          PowerSeries.map i (S a) = S (i a))
        {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K] (x : F) (φ : F →+* L)
        (H : Hypertranscendental (S (φ x))) : Hypertranscendental (S (algebraMap F K x))
    theorem serR_ht_of_inv_integral (κ : ℕ) (a : K) (h0 : a ≠ 0) (ha' : IsIntegral ℤ a⁻¹)
        (hru : ∀ n : ℕ, 0 < n → a ^ n ≠ 1) : HT.Hypertranscendental (serR κ a)
    -- same hypotheses: lambert_ht_of_inv_integral, prodS_ht_of_inv_integral, prodS_inv_ht_of_inv_integral
    theorem prodS_ht_unit (a : K) (h0 : a ≠ 0) (_ha : IsIntegral ℤ a) (ha' : IsIntegral ℤ a⁻¹)
        (hru : ∀ n : ℕ, 0 < n → a ^ n ≠ 1) : HT.Hypertranscendental (HT.prodS a)
    theorem lambert_ht_unit   -- same hypotheses, HT.lambert a

    theorem prodS_ht_all (a : K) (h0 : a ≠ 0) (hru : ∀ n : ℕ, 0 < n → a ^ n ≠ 1) :
        HT.Hypertranscendental (HT.prodS a)
    theorem prodS_inv_ht_all   -- same hypotheses, (HT.prodS a)⁻¹
    theorem lambert_ht_all     -- same hypotheses, HT.lambert a
    theorem serR_one_ht_all    -- same hypotheses, serR 1 a
    theorem corollaryW2 (a : ℂ) (h0 : a ≠ 0) (hru : ∀ n : ℕ, 0 < n → a ^ n ≠ 1) :
        HT.Hypertranscendental (HT.prodS a) ∧ HT.Hypertranscendental (HT.prodS a)⁻¹ ∧
          HT.Hypertranscendental (HT.lambert a)

Which `a` are covered: every `a ≠ 0` that is not a root of unity, in every field of characteristic 0 (in universe
`Type`), for the product, its inverse, the Lambert series and `sum a^k q^k/(1-q^k)^2`. (`a = 1, -1` are roots of unity,
so they are excluded by `hru`.) The case split in `prodS_ht_all`, `lambert_ht_all`:
1. `a⁻¹` integral over Z (contains all algebraic units): Theorem W + Kronecker + twist (new).
2. `a` algebraic, `a⁻¹` not integral: `HT.PL.prodS_ht_alg`, `HT.PL.lambert_ht_alg` (earlier files, p-adic).
3. `a` transcendental: `HT.UN.prodS_ht'`, `HT.UN.lambert_ht'` (earlier files).

### Differences from the hand write-up (internal notes) and from the paper

* Lemma `lem:kronecker` is proved with a weaker hypothesis: only `a⁻¹` integral, not `a`. Kronecker (Mathlib
  `NumberField.Embeddings.pow_eq_one_of_norm_le_one`) is applied to `a⁻¹` in `ℚ(a)`: some embedding has
  `‖φ a⁻¹‖ > 1`. The product of the conjugates (norm ±1) is not used.
* The descent to a subfield and the twist (paper Lemma `lem:twist`(a)) are the existing `Hypertranscendental.extend` and
  `Hypertranscendental.of_map` (HTTransfer). Lemma `lem:twist`(b) (specialisation of a transcendental parameter) is NOT
  formalised and not used: the transcendental case comes from the earlier p-adic files.
* Corollary W1 uses the existing `HT.UN.Dq_prodS` and the closed-set calculus of HTUN5; new is `DA_logDeriv`
  (`f` DA, `f ≠ 0`, `q f' = x f` gives `x` DA), the converse of the existing `DA.of_logDeriv`.

### What remains (not in Lean, not claimed)

* `a` a root of unity: nothing new. (`a = ±1` for the product are DA: `HT.UN.DA_prodS_one`, `DA_prodS_neg_one`;
  product at roots of unity of order >= 3 and Lambert series at every root of unity are open, Question 9.1.)
* `a = 0`: not stated (the series are the constants 1 and 0).
* The weighted Lambert series `HT.UN.lambertJ j a`, `j >= 1`, for `a` with `a⁻¹` integral (units): not covered
  (Theorem W has no weights `k^j`). For transcendental `a` and `a⁻¹` non-integral it was
  already in Lean (`HT.PL.lambertJ_ht_good`).
* `serR κ a` for `κ >= 2` outside the case `a⁻¹` integral: not covered (no p-adic statement for these series).
* The single-statement form needs the 3400 MB cap (above).
* Paper Lemma `lem:twist`(b).
* The source comments of HTW16 and HTW20 still mention a file `NOTES_W2.md`; that file is this section.

## Added 2026-12-23 (eis): the Eisenstein part of Theorem `thm:quasimod` (paper Thm. 5.7)

Date 2026-12-23. Plan: internal notes.
13 new files, 1565 lines, no `sorry`, no `native_decide`, no new axiom. Every file ends with `#print axioms`; all
answers are `[propext, Classical.choice, Quot.sound]`. Build: `build_all.sh`, in the order of the table "Files" below.
Nothing existing was edited.

### What is proved (statements as in the files)

All three claims of `thm:quasimod`, in the field form printed in the paper, and Ramanujan's three equations.

`E2, E4, E6` are defined by divisor sums (HTEisDefs): `Fs R r = dsum fun k _ => k^r` (`= sum sigma_r(N) q^N`,
`coeff_Fs_sigma` with Mathlib's `ArithmeticFunction.sigma`), `E2 = 1 - 24 Fs 1`, `E4 = 1 + 240 Fs 3`, `E6 = 1 - 504 Fs 5`;
`coeff_E2/4/6` give the coefficients. No link to Mathlib's analytic `EisensteinSeries.E` is made (it would need the
modular-forms import and gives nothing for a statement about formal series).

- Ramanujan (HTRamanujan), for every commutative `ℚ`-algebra `R`, as identities in `R⟦X⟧`, `Dq = q d/dq`:
  `ramanujan_E2 : 12 * Dq (E2 R) = E2 R ^ 2 - E4 R`
  `ramanujan_E4 : 3 * Dq (E4 R) = E2 R * E4 R - E6 R`
  `ramanujan_E6 : 2 * Dq (E6 R) = E2 R * E6 R - E4 R ^ 2`
  and the convolution identities `conv3`, `conv5`, `conv7a`, `conv7b` (`conv7b : Fs ℚ 7 = Fs ℚ 3 + 120 * (Fs ℚ 3 * Fs ℚ 3)`
  is `E8 = E4^2`).
- General closure (HTDAClosure, HTDAExpand), `K : Type` a field of characteristic 0:
  `DA.of_cl : (∀ x ∈ S, DA x) → HT.Cl S y → DA y` for ANY set `S`;
  `DAalg K : Subalgebra K[X] K⟦X⟧` (the DA series), `DA.of_isAlgebraic_DAalg : IsAlgebraic (DAalg K) y → DA y`;
  `DA.dq`, `DA.Dq`, `DA.expand : DA f → DA (PowerSeries.expand m hm f)`, `DA.add`, `DA.pow`, `DA.poly`.
- The field `𝔔` (HTQuasimodQ): `SQ K` = the set of all `expand m hm (E2 K)`, `expand m hm (E4 K)`, `expand m hm (E6 K)`,
  `m ≠ 0`; `fieldQ K : IntermediateField (RatFunc K) (LaurentSeries K) := genField (SQ K)`
  `= IntermediateField.adjoin (RatFunc K) (coe '' SQ K)`.
- Claim 1 (HTQuasimodD): `fieldQ_stable : z ∈ fieldQ K → ld z ∈ fieldQ K`, `ld = LaurentSeries.hasseDeriv K 1 = d/dx`.
  Ring form (HTQuasimod): `SQ_stable : y ∈ Algebra.adjoin K[X] (SQ K) → Dq y ∈ Algebra.adjoin K[X] (SQ K)`.
- Claim 2 (HTQuasimodQ): `DA_of_isAlgebraic_fieldQ : IsAlgebraic (fieldQ K) (y : LaurentSeries K) → DA y` (`y` a power
  series); for a Laurent series `z`: `DA_of_isAlgebraic_fieldQ_laurent : IsAlgebraic (fieldQ K) z →
  ∃ n y, (y : LaurentSeries K) = (algebraMap (RatFunc K) _ RatFunc.X)^n * z ∧ DA y`.
  Ring form: `DA_of_cl_SQ`. Also `isAlgebraic_fieldQ_iff : IsAlgebraic (fieldQ K) ↑y ↔ HT.Cl (SQ K) y`.
- Claim 3 (HTQuasimodMain), with `U = PowerSeries.map (Int.castRingHom ℂ) (Br.growthOf (Br.triGen A B C))`,
  `V = PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.map (Polynomial.evalRingHom 1) M3Port.elementSeries)`:
  `triangle_not_algebraic_fieldQ (hR : Br.RightAt A B C) (ht : Transcendental ℤ (Br.legRatio A B C)) :
     ¬ IsAlgebraic (UN.fieldQ ℂ) ((U : PowerSeries ℂ) : LaurentSeries ℂ)`
  `companion_not_algebraic_fieldQ : ¬ IsAlgebraic (UN.fieldQ ℂ) ((V : PowerSeries ℂ) : LaurentSeries ℂ)`
  `triangle_even_not_algebraic_fieldQ` (the series `sum u_{2n} x^n`, generators `Br.even5`),
  ring forms `triangle_not_quasimodular`, `companion_not_quasimodular`, `triangle_even_not_quasimodular`
  (`¬ HT.Cl (UN.SQ ℂ) _`), and the general forms `triangle_not_algebraic_of_DA`, `companion_not_algebraic_of_DA`:
  not algebraic over `genField S` for ANY set `S` of DA power series.

### What was simplified relative to the plan (internal notes)

1. File 1 (G). `Cl.trans` and `Cl.exists_finite` were planned as 40-60 lines each of subalgebra coercions. Instead:
   `HT.Cl s` IS the closure operator of Mathlib's algebraic-independence matroid (`Cl_iff_closure`, 3 lines), so
   transitivity is `Matroid.closure_subset_closure_of_subset_closure` and finiteness is
   `Matroid.exists_mem_finite_closure_of_mem_closure` (the matroid is finitary). 6 lines in all. Added `DAalg` (the
   DA series as a subalgebra that is algebraically closed in `K⟦X⟧`).
2. File 2. Only `Dq_expand` is needed for closedness (`Cl.dq_of_Dq`); `dq_expand` is a corollary, kept for reference.
3. File 4 (`HTQuasimodE2`, `S2`, strategy C) was NOT written. It is superseded twice: by the full theorem, and by
   `triangle_not_algebraic_of_DA` / `not_isAlgebraic_genField_of_DA` (any set of DA generators: all derivatives of
   `E2(x^m)`, the Euler products `expand m (prodS 1)` via `DA_prodS_one`, ...). No `S2` definition is needed.
4. `DA E2` no longer goes through HTUN3-HTUN7 (`DA_Gs`, the five-series system at `a = 2`): by R1-R3 the set
   `{E2, E4, E6}` is a finite closed set (`SE_closed`), which gives `DA_E2`, `DA_E4`, `DA_E6` at once. `HTQuasimod` imports only HTUN5 (through HTDAClosure) and the Ramanujan chain.
5. Files 5-6. No Laurent series in `t` and no `Par (ℚ((t)))`. HTEisJ proves (J1), (J2) for ANY domain `R` of
   characteristic 0, `a b = 1`, `a ≠ 1`, and multipliers `x, β, κ` with `β (a-1) = x (1+a)`, `κ (a-1)^2 = x^2 a`
   (the pole of `I1`, `I2'` at `a = 1` is cleared inside `FractionRing R`). This is a reusable denominator-free form
   of `I1`, `I2'`; `R = ℚ⟦t⟧`, `a = e^t`, `x = t` is one instance.
6. File 5, Bernoulli side. `bt2 := β + β⁺` (Mathlib's two Bernoulli series), so `bt2 (e^t - 1) = t (1 + e^t)` is the sum
   of two Mathlib lemmas, with no `C (1/2)`. `kap := β - t β'`, so `kap (e^t-1)^2 = t^2 e^t` is one
   `linear_combination` from `β (e^t-1) = t` and its derivative, and `[t^n] kap = (1-n) B_n/n!` in closed form
   (the plan had seven antidiagonal sums for `β β⁺`). Only `bernoulli' 6 = 1/42` had to be added.
7. File 7. The evaluations are uniform in `j`: `tau j S = C ((1 - (-1)^j)/j!) * Fs j`, etc.; no separate odd/even
   lemmas. `tau_J1 m`, `tau_J2 m` are the general `t`-coefficients of (J1), (J2).
8. File 8. Each `conv*` is: specialise `tau_J1`/`tau_J2`, expand the antidiagonal, pass to the coefficient of `q^N`
   (so the rational constants live in `ℚ`, where `linear_combination` works), one `linear_combination`.
   The three equations are stated for every commutative `ℚ`-algebra, not only fields.
9. File 10 (field form) was split so that the instance-heavy part is pure Mathlib and independent of everything else:
   `HTQuasimodField` proves, for any field `K` and any set `S` of power series,
   `IsAlgebraic (genField S) ↑y ↔ IsAlgebraic (Algebra.adjoin K[X] S) y`. The transitivity step uses
   `Subalgebra.algebraicClosure` and `IsAlgebraic.restrictScalars`, no hand-made tower.
10. Two risks of the plan (claim 1 only in ring form, claim 2 only for power series) are removed:
    `HTLaurentDeriv` proves that `hasseDeriv 1` on `K((x))` extends `PowerSeries.derivative` and satisfies the Leibniz and
    inverse rules (Mathlib has the Hasse derivatives as linear maps only), which gives `fieldQ_stable`;
    `DA_of_isAlgebraic_fieldQ_laurent` treats Laurent series.

### Files

| File | Lines | Content | peak RSS, imports |
|---|---|---|---|
| HTDAClosure | 148 | `Cl_iff_closure`, `Cl.trans`, `Cl.exists_finite`, `DA.of_cl`, `DAalg`, `DA.dq`, `DA.Dq` | 2780-2833 MB; HTUN5 |
| HTDAExpand | 107 | `Dq_expand`, `dq_expand`, `Cl.expand`, `DA.expand` | 2759-2836 MB; HTDAClosure, Mathlib.RingTheory.PowerSeries.Expand |
| HTEisDefs | 91 | `Fs`, `E2`, `E4`, `E6`, coefficients, `map_E*` | 2260-2280 MB; HTUN4, Mathlib.NumberTheory.ArithmeticFunction.Misc |
| HTEisJ | 132 | (J1), (J2) over any char-0 domain | 2292 MB; HTUN4, Mathlib.RingTheory.Localization.FractionRing |
| HTEisT | 126 | `et`, `ent`, `bt2`, `kap`, their coefficients, `J1t`, `J2t` | 2410-2424 MB; HTEisJ, Mathlib PowerSeries.Exp, NumberTheory.Bernoulli |
| HTEisTau | 168 | `tau`, `tau_mul`, evaluations, `tau_J1`, `tau_J2` | 2429-2493 MB; HTEisT, HTEisDefs |
| HTRamanujan | 145 | `conv3`, `conv5`, `conv7a`, `conv7b`, `ramanujan_E2/E4/E6` | 2456-2507 MB; HTEisTau |
| HTQuasimod | 153 | `SE_closed`, `DA_E2/4/6`, `SQ`, `DA_of_cl_SQ`, `SQ_stable` | 2788-2791 MB; HTDAExpand, HTRamanujan |
| HTQuasimodField | 144 | `genField`, `isAlgebraic_genField_iff`, Laurent version (pure Mathlib) | 2587-2693 MB; Mathlib only |
| HTQuasimodQ | 77 | `fieldQ`, claims 2 and 3 in general form | 2766-2848 MB; HTQuasimod, HTQuasimodField |
| HTLaurentDeriv | 110 | `ld`, `ld_coe`, `ld_mul`, `ld_inv` (pure Mathlib) | 2586-2678 MB; Mathlib only |
| HTQuasimodD | 83 | `fieldQ_stable` (claim 1) | 2736-2755 MB; HTQuasimodQ, HTLaurentDeriv |
| HTQuasimodMain | 81 | claim 3 for `U`, `V`, the even series (proof terms) | 2980 MB, stopped at the 3000 MB cap, so built with the 3400 MB cap; HTQuasimodQ, HTBrU |

### Limits, plainly

- `E2, E4, E6` are the formal `q`-expansions by divisor sums; they are not identified with Mathlib's analytic
  Eisenstein series, and nothing about modularity is used or proved.
- "Differentially algebraic" is `HT.UN.DA = ¬ HT.Hypertranscendental` (no nonzero differential polynomial over `K[x]`),
  defined for power series. For a Laurent series the statement is about `x^n z`.
- `d/dx` on `K((x))` is `LaurentSeries.hasseDeriv K 1`; `ld_coe` shows it restricts to `PowerSeries.derivative`.
- The last sentence of the printed theorem ("U does not lie in the differential field generated by the quasimodular
  forms of level 1 in the variables x^m") is the special case "not algebraic over 𝔔" together with `fieldQ_stable`;
  no separate Lean statement.
- `HTQuasimodMain` needs 2980 MB for its imports (HTBrU); of these 13 files it is the only one built with `build_w2.sh`.

## Added 2026-12-23 (gm2): chain to `main:wreath`(ii), Theorem C(ii) (HTGM4 - HTGM13)

Plan: internal notes (two versions).
Build: `build_all.sh`, in the order of the table below (cap 3000 MB; no file needs `build_w2.sh`). Prerequisite oleans outside the list:
HTGM1, HTClosed, SF3, HTLL1, and HTWreathLoc, HTWreathPole, HTWreathRes, HTWreathVal, HTWreathLim, HTWreath (the last six were
absent from `.olean` on 2026-12-23 and were rebuilt with `build_par.sh`, files unchanged).
No `sorry`, no `native_decide`, no `axiom`. All 54 `#print axioms` lines: `[propext, Classical.choice, Quot.sound]` or a subset.
18 files, 3720 lines, each at most 316 lines. Whole list rebuilds in about 1 minute.

### Status

| file | content | paper | peak RSS |
|---|---|---|---|
| HTGM4 | marked hull `InHullE`, `ellE`, exact steps `stepAE/stepAiE/stepNuE`, Lipschitz | proof of Prop. 6.2 | 426 MB |
| HTGM5 | `descentE` (one of nu, a, a^-1 with the crossed mark cleared lowers `ellE` by 1) | proof of Prop. 6.2 | 887 MB |
| HTGM6 | `PL F`, `GenL`, `actL`, `ellL`; `label_metric`; `ellL_refl`; `ball_finite` | **Prop. 6.2 (`prop:label`)** | 1608 MB |
| HTGM6b | `evalL_g` (first component is Gamma), `ellL_triv` (no labels: `ellL = HTGM1.ell`) | link to Thm. 6.1 (`thm:metric`) | 1568 MB |
| HTGM7 | `psum` (locally finite sums over any index type), Fubini, `psum_emb`, `coeff_psum_pow`, `Kloc` | tool | 2015 MB |
| HTGM8 | half sequences `Hs F`, `B`, `R`, `Bcons_ne`, `R_succ`, `build`, `build_inj`, `build_surj` | new | 1709 MB |
| HTGM8b | `ellL_build`: length = left weight + junction + right weight | new | 1710 MB |
| HTGM9 | `Gs`, `Us`, `Pv`; `peelB`; `G_eq_K`; `E1` | new (replaces Prop. 6.3) | 2019 MB |
| HTGM9b | `psum_two`, `U_peel`, `E2` | new | 2021 MB |
| HTGM9c | `growth_sum`: growth of `P_F` = sum (S) | new | 1996 MB |
| HTGM10 | `S_rec` (the paper's equation `eq:f` for `f(kappa x^e)`), `g_rec`, `h_rec`, `g_one`, `h_one`, `local_unique` | `eq:f`, uniqueness | 2877 MB |
| HTGM11 | generic ring: `ut_rec`, `tele`, `final_alg` | algebra of Thm. 6.4 | 2010 MB |
| HTGM11b | `closed_sum`: (E1), (E2) imply sum (S) = `UUcl kappa` | proof of Thm. 6.4 | 2923 MB |
| HTGM11c | `growth_psum`, **`growth_eq_UUcl`** | **conclusion of Prop. 6.3 + Thm. 6.4** | 2819 MB |
| HTGM12 | `Phi : P_F -> W`, `Phi_up`, `Phi_dn`, `Phi_nu`, `hat_inj`, `hat_surj` | Lemma 6.10 (coordinates) | 1687 MB |
| HTGM12b | `bW`, `zW`, `fW`, `XF`, `step`, `hat_act`, parity | Lemma 6.10 | 1688 MB |
| HTGM12c | `pair_mem`, `mem_pair`, `len_even`, `len_exists`, `card_sphere`, `XF_generates` | **Lemma 6.10 (`lem:evengroup`)**, used part | 1737 MB |
| HTGM13 | `growthW_eq`, **`main_wreath_ii`**, `sphere_finite`, `PF_hypertranscendental` | **Theorem C(ii) (`main:wreath`(ii))** | 2800 MB |

### What is proved, and what is not

Paper numbers: Prop. 6.2 = `prop:label`, Prop. 6.3 = `prop:assembly`, Thm. 6.4 = `thm:closed`, Thm. 6.9 = `thm:UU`,
Lemma 6.10 = `lem:evengroup`. The doc comments in the Lean files HTGM12, HTGM12c and HTGM13 say "Lemma 6.9" for `lem:evengroup`
and "Thm. 6.6" for `thm:UU`; the labels are the reference. The theorem `growth_eq_UUcl` of the file HTGM11c is in the namespace
`HTGMc`.

Proved: Theorem C(ii) for the group `LL.Wr (Multiplicative Z x F)` (a `Group` instance from HTLL1) and the explicit set `HTGM12.XF F`,
with word length `HTGM12.IsLen`. `XF` generates, spheres are finite.

Not formalised:
1. Theorem C(i) (rational growth for the standard generators; Parry). Independent of this chain.
2. Prop. 6.3 (`prop:assembly`) and Thm. 6.4 (`thm:closed`) as printed, i.e. with the resolvent expression `UU_kappa` of `eq:UU`.
   Proved instead: their composite at `kappa = |F|`, "growth series of `P_F` = `UUcl |F|`" (`growth_eq_UUcl`), by a different proof
   (peeling + x-adic uniqueness + telescoping; no operators, no convergence). The resolvent `UU_kappa` is not defined in Lean.
   A possible further file (define `UU` from `beta = (1-q) delta_0 + kappa D_B K beta`, `y = kappa D_T (K y + b)`) was not written.
3. `P_F` is a model: a set `PL F` with the right action `actL` of the letters of `S_lab`. It is not given a group structure, and it is not
   identified with the fibre product `Gamma x_Z (F wr Z)` as a group. What links it to honest groups: `evalL_g` (first component = `HTGM1.eval`
   in the model of Gamma, which HTGM1 identifies with affine maps), and `hat_inj`/`hat_surj`/`hat_act` (the model is `W x Bool` with the
   letters acting by right multiplication in `W`). The final theorem does not depend on this point: it is a statement about `W` only.
4. Lemma 6.10 (`lem:evengroup`) in the form "index-2 subgroup, isomorphism": proved is what the theorem uses (bijection of spheres, generation).
5. `|X_F| = 2|F|^2 + 6|F| - 2` is not formalised.
6. The identification of `HT.UUcl` with the printed `X(r, o; kappa, x)` is that of HTClosed (existing file, not re-checked here).

### Simplifications and corrections against the plan (internal notes)

1. (HTGM10/11) A gap of the plan, "cancellation of X", is not needed. The two Wronskian identities are used only in the forms
   `x (N_{a+1} - N_a) = ...` and `x (N'_{a+1} - N'_a) = ...`, which follow from the two recurrences by `linear_combination`
   without dividing by `x`; `V_a` contains `x N_a + x^2 N'_a`. Similarly `J_1` is rewritten through the recurrence at `a = 0`.
2. (HTGM11) The certificate and the final algebra are proved in an ARBITRARY commutative ring (`structure Dat`), with light imports:
   2.0 GB instead of 2.9 GB, and `ring` never sees a power series.
3. (HTGM11) A gap of the plan, "coefficients of the final linear_combination": computed. `total - X = (1-q)^3 d^2 Phi - (1-q)^3 d E'' (Delta d - 1)`,
   and `Phi = 0` has an explicit certificate in `(1-x)u = 1`, `(1-q)w = 1`, `(1-xo)m = 1` (sympy printed the coefficients; Lean checks them
   with `ring`). `grind` did not prove it.
4. (HTGM11b) One index function `idx p = |2p-1| / 2` gives `U_p = C u~_{idx p}` for all `p in Z` (covers `U_{1-p} = U_p`).
5. (HTGM10) `serK_mul`: a product lemma missing in the plan; it is `qsum_mul_qsum` (Cauchy product) plus `dbl_mul` of SF3.
6. (HTGM4-6) `descentE` is a 3-way disjunction (no `Gen`, no `Option`). The step formulas allow ANY change of the mark of the crossed edge,
   so Lipschitz needs no case split on labels. `isOneE` needs only `s = true`, `k = 0` and the two `not InHullE`.
7. (HTGM7) `Kloc` needs NO divisibility hypothesis on `v` (the plan had `X^|a| | v a`): `a -> X^|p-a| v_a` is always locally finite.
   `psum_emb` (reindex along an injection whose range contains the support) replaces most equivalences; `psum_two` replaces sum types.
8. (HTGM8) `B` and `R` are `finsum`s of termwise weights `bt`, `rt` with a "live" predicate (some later entry nontrivial), not recursions
   with fuel; no independence-of-N lemma. One lemma `two_sided` splits `fsum f + fsum g` at the vertex 0. `build` + `build_inj` + `build_surj`
   replace the `halfEquiv` of the plan.
9. (HTGM9) One lemma `peelB` with an arbitrary cofactor `c(l_0)` serves three times: (E1) (`c = x^|phi - a|`), the sum over `k >= 0`
   (`c = U_{a+1}`), the sum over `k = 0` (`c = G_{a+1} + G_a`). Local finiteness of the cofactor families comes from `LF.curry_outer`.
   All finiteness comes from `ball_finite` through `FB.of_le` (inject the index set into `P_F`).
10. (HTGM12) Plan: nine pair cases in coordinates. Done instead: ONE-letter rules. `Phi` does not depend on the mode `s`, and with
   `eps = (k + [s=-1]) mod 2`: `(a, f b)` multiplies by `sigma(eps, f)`, `(a, f b)^-1` by `sigma(1-eps, f)^-1`, `nu` by `1`
   (`sigma(0,f) = f b`, `sigma(1,f) = z f b`). So only two coordinate computations; the nine pairs are algebra in `W` (`group`).
   `P_F` is in bijection with `W x Bool` (not only the even part with `W`).
11. File split differs from the plan: HTGM8/8b, HTGM9/9b/9c, HTGM11/11b/11c, HTGM12/12b/12c, plus HTGM6b. 18 files instead of 10,
   3720 lines instead of the estimated 1670-2340. No file imports more than fits in 3000 MB.
12. Errors found in the plan: none in the mathematics. The two GAPs and the missing product lemma are closed as in 1, 3, 5.

## (wr) Theorem main:wreath(i) and the size of X_F (files HTGM14, HTWR1 to HTWR5)

- `HTGM14.card_XF`: the set X_F has exactly 2|F|^2 + 6|F| - 2 elements, for every finite group F.
- `HTWR1`/`HTWR2`: word length of the wreath product (Z x F) wr Z for Y_F = {z^{+-1}} u (F minus 1) u {b^{+-1}}: `lower`, `upper`, `isLen_iff`.
- `HTWR3`: finite spheres and the series identities behind Parry's formula. `HTWR4.main_wreath_i`: the growth series is rational (explicit numerator and denominator, `growthY_eq`; the hypothesis F nontrivial is not needed). `HTWR5.parry_general`: the formula for any lamp group Lambda with a finite generating set.
- Only the standard axioms (propext, Classical.choice, Quot.sound) occur in the printed lists.

Continuous integration: `.github/workflows/lean-hypertrans.yml` runs `ci_build.sh`, which rebuilds every file in the order of `build_all.sh` from Mathlib's cache and fails on any error, sorry, sorryAx or ofReduceBool. Its first run is the first test of that workflow.
