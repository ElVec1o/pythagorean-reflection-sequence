# The Universal Right-Triangle Reflection Sequence

Version 12.18.0, 2026-12-24.

**New in 12.23.0.** `lean/hypertrans/LP2_Parity.lean`: for any group and any symmetric multiset S, the number of closed words satisfies a_{2m} = |S|^m and a_{2m+1} = e|S|^m modulo 2 (e = multiplicity of 1 in S), so the cogrowth series mod 2 is the rational function (1+ez)/(1-|S|z^2). `lean/hypertrans/LP3_Reduction.lean`: for Z/2 wr Z with {s,t,t^-1} and {s,s^-1,t,t^-1}, 2^(2N+1) a_n equals the sum over sign patterns on |x|<=N of the (0,0) entry of (Adj + w Sgn)^n for n <= 2N+2; a_n = 0 for odd n. Standard axioms only, no sorry. The sharp-asymptotics note (an unreviewed draft, not part of this release) is not claimed.

**New in 12.22.0.** `LL.pak_lamplighter` and related theorems (`lean/hypertrans/LP1_Cogrowth.lean`): for Z/2 wr Z with the 8-element symmetric set of the walk considered in Section 2.4 of Pak, "Complexity problems for group algebras and Cayley graph walks" (arXiv 1803.06636), the cogrowth series is differentially transcendental (also for any finite group F, the normalised sequence, and the even-indexed subsequences). Standard axioms, no sorry; the closed form was also checked against brute force in the group and an exact path count (Rust, `code/lamplighter_cogrowth`). `ht5_sln` and `ht6_lamplighter` were reworded to state precisely what is answered and what is not: for linear groups with explicit symmetric sets, not for arbitrary finitely generated groups (a nonconstructive negative answer is already in Pak 2018). No human review; we have not checked that the question is still open or asked Pak.

**New in 12.21.0.** Two families at roots of unity, fully formal (standard axioms, no sorry), over any field of characteristic 0: `HT.R.PW.prodS_ht_rootOfUnity` (the product prod(1 - a q^n) is differentially transcendental for every root of unity a of order at least 3; also its inverse) and `HT.R.LZ.lambert_ht_rootOfUnity` (the Lambert series sum a^k q^k/(1 - q^k) is differentially transcendental for every root of unity a, including 1 and -1). Files `lean/hypertrans/PW*.lean` and `LZ*.lean`. The argument has had no human review and novelty has not been checked against the literature. General periodic coefficients are not covered.

**New in 12.20.0.** `HT.R.ZP9.divisorSum_hypertranscendental` (`lean/hypertrans/ZP9z_Final.lean`): the sum of d(n) q^n satisfies no algebraic differential equation over C[q]. The proof is fully formal, standard axioms only, no sorry: it discharges the hypothesis `DivisorPeriod` of 12.19.0 through files ZP0-ZP9 (an explicit N holomorphic on the slit plane with polynomial bounds; polynomial growth of zeta on -1/2 <= Re s <= 3/2 by Phragmen-Lindelof; a Mellin-Barnes integral of Gamma zeta^2; a contour shift with explicit principal parts; the functional equation; the identity theorem). The argument has had no human review, and the case of the product prod(1 - a q^n) at roots of unity is not covered.

**New in 12.19.0.** Lean files `lean/hypertrans/HTR0`-`HTR8` (standard axioms only, no sorry). `HT.R.theoremA` (HTR7b) is an archimedean criterion for differential transcendence at the cusp, the analytic core of a candidate proof for the roots-of-unity question (Question q:unit). `HT.R.divisorSum_ht_of_period` (HTR8) applies it: if the period relation `DivisorPeriod` holds, then the sum of d(n) q^n satisfies no algebraic differential equation. `DivisorPeriod` (continuation of g(tau) - g(-1/tau)/tau to the slit plane with polynomial bounds) is classical but not yet proved in Lean; its sign is checked numerically in `code/pari/divisor_period_sign.gp`. The candidate proof itself is not in any paper and has had no human review; the case of the product prod(1 - a q^n) is not covered.

**New in 12.18.0.** The combined paper `paper/journal/hypertrans.pdf` (80 pages) is split into six standalone papers in `paper/journal/split/`: `ht1_valuation` (a valuation criterion for differential transcendence of q-series, 17 pp), `ht2_archimedean` (an archimedean criterion, Theorem W, 15 pp), `ht3_triangle` (the growth series of the generic right-triangle reflection group, 30 pp), `ht4_wreath` (growth of (Z x F) wr Z, rational and differentially transcendental, 20 pp), `ht5_sln` (cogrowth of SL(n,Z) and GL(n,Z), 11 pp), `ht6_lamplighter` (cogrowth and the word problem of F wr Z, 8 pp). Each has its own Lean appendix and keeps every status and caveat of the combined version; the split itself has had no review. The combined version stays in place. Fixes in all versions: a stale table row on |X_F|, a spurious exponent in the definition of A in the SL(n,Z) section, missing references (Dicks-Schick 2002, Maillet 1903), and Rem. rem:geoiff added to the list of statements not machine-checked. The papers linked from the OEIS entries (`paper1`, `paper1b`) are unchanged.

**New in 12.17.1.** `.github/workflows/lean-hypertrans.yml` now passes: GitHub's runner rebuilt all 274 files of `lean/hypertrans` from scratch (about 20 minutes), with no sorry, sorryAx or ofReduceBool. Fixes: the workflow builds the `with_mathlib` libraries that hypertrans imports; the build order puts `HTWR1`-`HTWR5` after `HTGM12c`. New file `HTA0`: the product at `a = 0` is the constant 1 and is not hypertranscendental. No change to the paper.

**New in 12.17.0.** Checked in Lean 4 (`lean/hypertrans/`, standard axioms only). (1) `HTW16`-`HTW21`: the theorem of 12.16.0 in the vocabulary of the other files and with coefficients in `C(q)`; `prod(1-aq^n)` and its inverse for `0<|a|<1`; and, by Kronecker's theorem and a Galois twist, `prod(1-aq^n)`, its inverse and `sum a^k q^k/(1-q^k)` for every `a != 0` that is not a root of unity, in every field of characteristic 0 (`HT.W.corollaryW2`, `HT.W.prodS_ht_all`, `HT.W.lambert_ht_all`). Roots of unity stay open. (2) The statement on quasimodular forms (`thm:quasimod`): Ramanujan's three equations as identities of formal power series, the field generated by `E_2(x^m), E_4(x^m), E_6(x^m)` is stable under `d/dx`, series algebraic over it are differentially algebraic, and `U`, `V` are not algebraic over it (`HT.triangle_not_algebraic_fieldQ`). Here `E_2, E_4, E_6` are formal series defined by divisor sums; they are not identified with Mathlib's analytic Eisenstein series, and nothing on modularity is proved. (3) `HTGM4`-`HTGM13`: for every finite group `F` with at least two elements, the growth series of `(Z x F) wr Z` for the generating set `X_F` is differentially transcendental (`HTGM13.main_wreath_ii`), with the labelled word metric (`HTGM6.label_metric`). In this chain the printed assembly step and closed form are replaced by one statement with a different proof (`HTGMc.growth_eq_UUcl`; the resolvent of the paper is not defined in Lean), the labelled group is a model (a set with an action, not a group), and the lemma on the even subgroup is formalised only as far as it is used. Also in Lean (`HTWR1`-`HTWR5`, `HTGM14`): the rational growth series of `(Z x F) wr Z` for the standard generators (`HTWR4.main_wreath_i`; Parry's formula for a general lamp group, `HTWR.parry_general`) and `|X_F| = 2|F|^2+6|F|-2` (`HTGM14.card_XF`). CI: `.github/workflows/lean-hypertrans.yml` rebuilds `lean/hypertrans` from scratch with `ci_build.sh`; its first run had not happened when this was written. Four files (`HTW16`, `HTW20`, `HTW21`, `HTQuasimodMain`) need a Lean process of about 3400 MB. New in the paper (80 pages): the proof of the archimedean theorem is printed in full in section 4, in place of the sketch; it was written from the Lean files and has had one AI pass, by its author, and no independent review. AI-reviewed only (for the earlier hand proof of the archimedean theorem: four passes by one model family), not refereed by a person; novelty not established.

**New in 12.16.0.** Checked in Lean 4 (`lean/hypertrans/HTW1`-`HTW15`, standard axioms only): for every complex `a` with `0<|a|<1` and every `D>=1`, the series `sum_{k>=1} a^k q^k/(1-q^k)^D` satisfies no algebraic differential equation in `q` with coefficients in `C[q]` (archimedean argument: Hardy-class estimates and boundary points on roots of unity; no valuation). Not formalised: the product `prod(1-aq^n)` (proved by hand only), the consequences for algebraic units of infinite order, the passage to `C(q)`. New in the paper (71 pages): section 4 (the criterion), the dichotomy for rational `a` and the statement on quasimodular forms as numbered theorems; the title now reads "Valuation and archimedean criteria". AI-reviewed only (four passes by one model family), not refereed by a person; novelty not established, the closest known results (Adamczewski-Dreyfus-Hardouin) treat a different setting.

**New in 12.15.0.** Checked in Lean 4 (`lean/hypertrans/`, standard axioms only): the cogrowth series of `F wr Z` with generators `{ft}^+-1` is differentially transcendental for every finite group `F != 1` (lamplighter `Z/2` included); the word problem of these groups is decided on a Mathlib stack machine in `2n+5` blocks, in at most `12n+30` elementary statements, and in quadratic time on a single-tape machine; polynomial time transfers to any finite generating set (substitution in the input encoding); differential transcendence of `prod(1-aq^n)` and the Lambert series for every algebraic `a` that is not an algebraic unit; independence of `L_j(b_i)` for several parameters with the stated valuation hypotheses; the word metric of `Gamma` for transcendental `t`. Not formalised: algebraic units (including `a=+-1`), the labelling and assembly steps for `Gamma`. Pak's problem is not claimed to be answered: its statement names no machine model. AI-reviewed only, not refereed by a person.

**New in 12.14.0.** More of `paper/journal/hypertrans.tex` is now checked in Lean 4 (`lean/hypertrans/`, standard axioms only):
differential transcendence of `prod(1-aq^n)`, its inverse and the Lambert series for every rational `a` outside `{0,+-1}` and every transcendental `a`;
the `k^j`-weighted Lambert series (single `a`); the three class-number products and their independence for any integer `Q >= 2`;
and the word metric and transfer formula of the right-triangle group `G`. Not formalised: the metric of the wreath-related group `Gamma`, irrational
algebraic `a`, independence of the `k^j` series for several `j` or `a`, and the lamplighter cogrowth result (not in the paper). AI-reviewed only.

**New in 12.13.0.** New Lean-checked results (standard axioms only) in `lean/hypertrans/`, with the paper `paper/journal/hypertrans.tex`:
an explicit symmetric set of 27 matrices in `GL(82,Z)` whose cogrowth series satisfies no algebraic differential equation;
the same for finite symmetric generating multisets of `SL(n,Z)` and `GL(n,Z)`, `n >= 7` (sets for `n >= 11`; 27 matrices in `GL(8,Z)`);
the main triangle theorems for any right triangle with transcendental leg ratio, and for the even subgroup; and the language of geodesic words of the
triangle group is not context-free. The key gadget and parity idea come from Garrabrant, Pak and Soukup. Not formalised: the printed word-metric proof (now an
appendix marked as such), the lamplighter cogrowth result, the cases `a = +-1/n`. AI-reviewed only; no person has read the proofs. The heaviest files need
up to 3000 MB and are retried by `build_all.sh`.

**New in 12.12.0.** Two theorems on the growth series `U` of the generic right-triangle group (and on `V`), both
checked in Lean (standard axioms): `U(x^k)`, `U(-x^k)`, `k` odd, and all their derivatives are algebraically
independent over `C(x)`; and the coefficients of `U` satisfy no polynomial recurrence
`P(n,u_n,...,u_{n+r})=0`, linear or nonlinear. Lean uses a different proof of the second from the printed one.
AI-reviewed only. The last Lean files need close to 3000 MB, so `build_all.sh` may retry them.

**New in 12.11.1.** `paper/journal/hypertrans.tex`: corrects a sentence on specialising a free argument; compares with two
December 2026 preprints, one of which uses the same proof scheme as the criterion in a two-variable setting; adds a
proof of the word metric previously quoted; drops a hypothesis from one corollary; adds a remark on isosceles
triangles. AI-reviewed only.

**New in 12.11.0: differential transcendence.** New paper `paper/journal/hypertrans.tex`. The growth series of the
generic right-triangle reflection group satisfies no algebraic differential equation of any order. This is checked in
Lean 4 (`lean/hypertrans/`, `HT.growthSeriesC_hypertranscendental`; standard axioms only), with no transfer-model
hypothesis; so is the general 2-adic criterion it rests on. The paper also gives, for finite nontrivial `F`, a rational
and a differentially transcendental generating set of `(Z x F) wr Z`; that result is a hand proof, and in Lean only its
closed formula is covered, not the link to the group. `lean/hypertrans/NOTES.md` lists what is and is not formalised.
AI-reviewed only, not refereed by a person. Also: stale statements about the Lean link in paper 2 are corrected.

**New in 12.10.8 (corrections).** Four errors fixed. In `gamma`, a priority sentence in the abstract was false (H5(Z) x F2 is a counterexample) and is removed. In `paper1`: pure-travel elements can collide in W_T (the old sentence said they stay distinct); a regime boundary is 56.0 degrees, not 56.3; the example values of zeta_T now are roots of the printed polynomials (legs (2,1), (4,3)). No theorem changes.

**New in 12.10.7.** `M3Port/EvalZetaIsom.lean`: every element of W_univ is an isometry of ℂ, and W_univ is the subgroup of
`ℂ ≃ᵢ ℂ` generated by the three reflections (`isometry_of_mem_Wuniv`, `Wuniv_eq_image`; standard axioms only).

**New in 12.10.6.** The step from W_gen to the plane group is now in Lean. Fix ζ ∈ ℂ with |ζ| = 1, transcendental.
`lean/with_mathlib/M3Port/EvalZeta.lean` and `EvalZetaGrowth.lean` prove:
- evaluating t ↦ ζ is an injective monoid homomorphism from W_gen onto W_univ, the maps of ℂ generated by z ↦ z̄,
  z ↦ −z̄ and z ↦ ζ⁻¹z̄ + 1 − ζ⁻¹;
- it preserves Cayley length;
- the growth series of W_univ equals W(x, x^2) as a Mathlib power series (`growthSeriesC_eq`).
All use the standard axioms only. The combinatorial half of the main theorem is now formal end to end, from the
reflections of the plane to the power series W(x, x^2). The analytic half is by hand only. Not refereed by a person.

**New in 12.10.5.** Model word length = Cayley length, in Lean. `lean/with_mathlib/M3Port/CayleyLength.lean` and
`CayleyGrowth.lean` define W_gen as the maps generated by R_x, R_y, R_h on Laurent polynomials, and prove:
- the Cayley length of each element's map equals the model word length (`cayleyLength_Phi`);
- the model's element classes correspond one-to-one with W_gen (`phiCls_bijective`);
- every sphere is finite;
- the growth series of W_gen equals W(x, x^2) as a Mathlib power series (`growthSeries_eq`).
All use the standard axioms only. Still by hand: evaluation at a transcendental zeta (W_gen to plane isometries), and
the analytic half. Not refereed by a person.

**New in 12.10.4.** The growth series is now a Mathlib power series.
- `lean/with_mathlib/M3Port/PowerSeries.lean` proves the element-count series equals the assembly series in
  `PowerSeries (Polynomial ℤ)` (`elementSeries_eq_m3Series`).
- `M3Port/PowerSeriesU.lean` proves U = W(x, x^2) in `PowerSeries ℤ` for the model's word length (`uSeries_eq`, via
  `metricAll`).
- Both use the standard axioms only. This closes the "integer arrays, not power series" caveat of 12.10.3.
- Still by hand: identifying the model's word length with Cayley length in the group. Not refereed by a person.

**New in 12.10.3.** The last two formalisation-level gaps on the main theorem are closed.
- **Metric identity.** The identity |g| = l_R + 2c (`RJMetricAll.metricAll`) now has a written hand proof, Appendix A of
  the proof note in the companion repository. It had one hostile AI review: no mathematical error, minor fixes applied.
- **Formal link.** `lean/with_mathlib/M3Port/` proves the Mathlib-free definitions of `lean/M3Defs.lean` equal to the
  Mathlib ones, and states the assembly identity for them (`M3Port.M3prime_exists_correctedSpan`; standard axioms only).
  `M3Defs.lean` is compiled unchanged; 17 M3 files are ported with proof-only changes.
- **Doc fixes.** Stale comments in `PhiLipschitz.lean` and a wrong file pointer in paper1 are corrected.
Still not linked: the coefficient series are integer arrays, not Mathlib power series. Not refereed by a person.

**Main theorem in one place.** The proof that the growth series of the generic right-triangle reflection group is
not D-finite is collected in a self-contained 33-page note, with the Lean checks and certificates it uses. It lives in
its own repository, [right-triangle-growth-nondfinite](https://github.com/ElVec1o/right-triangle-growth-nondfinite),
DOI [10.5281/zenodo.25051694](https://doi.org/10.5281/zenodo.25051694). This repository remains the full archive.

**New in 12.10.1.** Twelve issues were found while condensing the main theorem into a single proof note, and all are fixed:
- Stale credits are corrected: q_1 now comes from `lem:q1hand`, and S_e(q_m) != 0 from `thm:realpoles`.
- The paper2a abstract now gives the radius as r > 1.3602 (the 1.361 figure is removed).
- A false bound for complex q is corrected.
- The analytic Fredholm theorem now has a reference.
- Steps that were only sketched are written out: orbit = element count, the model bridge, the odd-ladder collapse, and the evaluation at -x_m.
- `lem:posseg` now has a hand proof, with its rational arithmetic in `lean/PossegBracket.lean` (core Lean, kernel `decide`, no axioms).
- A hand-only form of the asymptotic, with unspecified r < beta_2, is stated.

The proof note itself had one hostile AI review (verdict: minor fixes, all applied). It has not been refereed by a person.

**New in 12.10.0 (corrections and de-numericisation of the flagship).** An audit of the main theorem of paper 2
(transcendence, natural boundary and growth rate of U and V for the generic group) found the chain proved by hand,
with overclaims in the wording. These are now fixed:
- (R-J) is no longer listed as a dependency where thm:realpoles replaces it.
- A396406 is described as the generic sequence. The (1,2) and (3,4) triangles deviate at depths 33 and 164.
- The (M2) cycle-count wording and the domain of RJPhi are stated precisely.

The smallest travel pole q_1 is now located by hand (`lem:q1hand` in paper2a): 0.4489 < q_1 < 0.45, so beta_2 < 3/2.
The digits rest on finite rational arithmetic checked in `lean/Q1Bracket.lean` (core Lean, kernel `decide`, no axioms).
Simplicity of the eigenvalue at travel poles no longer uses Koelink-Swarttouw.

The error radius r > 1.3602 is independently re-certified with FLINT/Arb ball arithmetic (`code/c2cert`).

The hand proof had one hostile AI review (sound, minor fixes applied); it has not been refereed by a person.

**New in 12.9.0.** `gamma_weighted` (companion to `gamma`): for every pair of positive integer weights on the
generators `a^{+-1}`, `nu` of the group Gamma of `gamma`, the weighted growth series is not D-finite and has the unit
circle as natural boundary; with `b^{+-1}` added it is rational. A free-chain "turning-cost" model gives the same
conclusion when `c_t <= c_e + 2 c_p` (a sufficient condition, not a boundary). Open: the free chain beyond that
threshold, a group model for it, the group `G` of paper 2 as an instance, and any "iff". Reviewed only by AI
(Opus) referees, no fatal error found; not refereed by a person. New Lean files `T2SiteCost`, `T2Convex`
(integer cost arithmetic only); programs in `code/gamma_weighted/`.

**New in 12.5.0.** `lamplighter_q35`: partial results toward the converse of Bodart's Question 3.5, which stays
open: a necessary condition for rational growth (the rigid sets must grow at an algebraic-integer rate), and the
converse for the series refined by letter type. Small Lean file `BodartTwoVar` (the two-element rigidity
criterion and finite coefficient checks).

**New in 12.4.0.** The orthoscheme results are now two papers: `orthoscheme_embedding` (for generic edge
lengths the reflection group is the right-angled Coxeter group, n >= 3) and `orthoscheme_collision`
(collision depth and non-generic shapes). They supersede the orthoscheme parts of `merged_novel_paper` and
`paper_orthoscheme`, which stay at their old addresses. Distinct edge lengths fail to suffice in every
dimension 3 to 7. New small Lean file `OrthoschemePingPong`.

**New in 12.3.0.** `paper2a`: asymptotic for the full group, `u_n = (C_+ + (-1)^n C_-) beta_2^n + O(r^n)`
for every `r > 1.3602`, assuming the model (M), with `C_+ > 0 > C_-`. The absence of other poles inside that
radius is a computer certificate (`code/g_asym_cert/`). New small Lean files: `GAsymBracket` (the rational
inequalities behind `C_- < 0`) and `AdmissiblePoints` (one lemma of the orthoscheme embedding theorem).

**New in 12.2.1.** Restores `paper/journal/paper1b.pdf` (linked from OEIS) as a short note, and corrects those entries: the orthoscheme growth is proved for generic edge lengths, not for all distinct ones (`lean/ClassCCounterexample.lean`).

**New in 12.2.0.** `gamma`: the exact exponential growth rate `1/x_1 = 1.770913...`
of the two-generator group and the asymptotic `u_n = C x_1^(-n) (1 + O(theta^n))`
with `C > 0` (hand proof; not refereed). `paper2` and `hahn_exton_qcosine` are
retired to `paper/retired/`; the abstract of `paper_orthoscheme` now says what the
companion paper settles.

**New in 12.1.0.** `paper/journal/lamplighter_q35`: a partial answer to Question 3.5
of Bodart (arXiv:2507.13203): for the groups `G_I` with generators `{a, t, t^-1, z}`,
the growth series is rational whenever `I` is eventually periodic. The
characterisation asked for remains open. Not refereed; checks in `code/q35`.

**New in 12.0.0.** (1) `paper/journal/gamma`: for the index-2 subgroup generated by
one rotation and one half-turn, a closed word-length formula and a hand proof, with
no computer assistance, that the growth series is not D-finite and has `|x| = 1` as
the natural boundary of its meromorphic continuation. (2) `paper2a`: the main theorem
for `U` and `V` now rests on the transfer model (M) alone; the gate estimate, the
positivity theorem and the interval certificates are no longer used for it. Neither
paper is refereed or has been read by an outside expert.

[![DOI](https://zenodo.org/badge/1235839920.svg)](https://doi.org/10.5281/zenodo.20370090)
[![OEIS A396406](https://img.shields.io/badge/OEIS-A396406-blue)](https://oeis.org/A396406)
[![OEIS A396927](https://img.shields.io/badge/OEIS-A396927-blue)](https://oeis.org/A396927)

Take a right triangle in the plane with positive unequal legs and reflect it
repeatedly across its three sides. The number of distinct images at each word
length is the same sequence for every such triangle through depth 32, and this
is sharp: the `(1,2)` triangle deviates at depth 33. That common sequence is
OEIS [A396406](https://oeis.org/A396406). This repository holds the six papers,
the Lean 4 formalisation and the computational certificates behind its word
metric, its group-theoretic origin, its growth rate, and the arithmetic nature
of its generating function.

Author: Vico Bonfioli, independent researcher, `vicobonfioli@gmail.com`.


## The sequence

A396406, offset 0. The 43 terms held here are `code/data/u_terms_43.txt`:

```
1, 3, 5, 8, 13, 21, 34, 55, 89, 144, 225, 351, 554, 875, 1345, 2066,
3203, 4971, 7574, 11543, 17683, 27108, 41067, 62263, 94622, 143881,
217101, 327832, 495443, 749195, 1127236, 1697179, 2554961, 3848384,
5777651, 8679441, 13031206, 19574659, 29338781, 43997388, 65932461,
98849591, 147969934
```

For `1 <= n <= 9`, `u_n = F(n+3)` (Fibonacci); the first deviation is at
`n = 10`, where `u_10 = 225 = F(13) - 8`. The isosceles case `a = b` is a
different sequence, `1, 3, 5, 8, 11, 13, 16, ...`.

**Provenance of the last four terms.** `u_0 ... u_38` are the published terms.
`u_39 ... u_42` were recovered from stored double-precision logarithms of an
earlier run by exponentiating and rounding. The recovery reproduces all 39
published values exactly on the overlap, and every recovered value lies within
`9e-08` of an integer, so the rounding is unambiguous. The source log file is
not part of this release. Since then two of them have been checked: a modular
breadth-first search of the `(2,7)` triangle, whose group agrees with the
universal one through depth 52, returns `u_39 = 43997388` and
`u_40 = 65932461` as lower bounds (`rem:WT-numerics`(c) of `paper1.tex`,
`code/zeta_probe/wt_growth/`), a consistency check and not a certificate; and a
fresh run of the exploration-stage disk BFS, which does not ship, reproduces
`u_39` exactly. `u_41` and `u_42` are unchecked. The recovered terms are used
only by the finite-horizon exclusion searches (`prop:no-dfinite`,
`prop:no-recurrence-strong`, `prop:height-gap` in `paper1.tex`). The full note
is at the head of `code/data/u_terms_43.txt`.

`paper/OEIS/b396406.txt` is the b-file for `n = 0..38`;
`paper/OEIS/b396406_depth42.txt` extends it to `n = 42` and therefore carries
the four recovered terms.


## Repository layout

```
paper/
  journal/    the six release papers, .tex and .pdf
  OEIS/       b-files and the published-sequence index
lean/         Lean 4, Mathlib-free project (101 targets)
  with_mathlib/   Lean 4, Mathlib project (174 default targets)
code/
  data/       u_terms_43.txt
  zeta_probe/     symbolic group model, word metric, certificates, Rust tools
    rj_certificates/  interval certificates for (R-J) and the pole count, model BFS (paper 2)
  rust_bfs/       disk-streaming exact-rational orbit BFS
  rust_christol_bfs/  mod-p kernel census
  triangle_relations/ shortest-relation and stratum scripts (paper 4)
  g_modules/, mordell/, ideal/   symbolic and rank-0 descent scripts
data/         raw JSON output consumed by the scripts
code/reproduce/  standalone reproduction scripts
```

`private/` is in `.gitignore` and never ships, as is
`code/zeta_probe/route_b/`, which is exploration scratch.


## The papers

All the current papers are in `paper/journal/`, source and PDF. The transcendence paper is a short headline paper `paper2a` with a methods-and-certificates companion `paper2b`. The earlier single-document `paper2` and the note `hahn_exton_qcosine` are retired to `paper/retired/` and are no longer maintained.

| File | Pages | Title |
|---|---|---|
| `paper1` | 70 | The Universal Right-Triangle Reflection Sequence: a word-length metric, effective universality, and the lamplighter structure of A396406 |
| `paper2a` | 57 | The growth series of the generic right-triangle reflection group is not D-finite |
| `paper2b` | 94 | The growth series of the generic right-triangle reflection group: block assembly, analytic estimates and certificates |
| `paper4` | 34 | The shortest relations of planar triangle reflection groups |
| `paper_orthoscheme` | 32 | Universality for orthoscheme reflection groups: the right-angled Coxeter envelope and the collision depth |
| `merged_novel_paper` | 37 | Growth, collisions and lamplighter structure of generic triangle and orthoscheme reflection groups |
| `gamma` | 25 | A virtually Z wr Z group with a two-element generating set whose growth series is not D-finite |
| `gamma_weighted` | 26 | Weighted growth series of a lamplighter-type group and a turning-cost criterion |
| `lamplighter_q35` | 7 | Rational growth of Bodart's central extensions for eventually periodic I |

The set was consolidated from seven documents on 2026-08-10. The former
supplement `paper_extra` is now Appendices C to K of `paper1`; the former
`paper1b` and `paper3` are merged into `paper_orthoscheme`. Superseded drafts
are kept locally in `paper/old/`, which does not ship.


## What is proved, and what is conditional

Claims below are stated at the strength the papers state them at. Where two
papers state the same fact at different strengths, the weaker is used here.

### Universality and its refutation (paper 1)

- `u_d^T` is independent of the shape `T` through depth 32, and this is sharp:
  the `(1,2)` triangle deviates at depth 33.
- The natural conjecture that universality holds at all depths is **false**.
  For every algebraic shape an explicit element of `ker rho_T` is exhibited, a
  product of conjugated glide-reflection squares, so each such shape deviates
  at a finite first depth `n_T`.
- The word length of every translation of the generic group is an explicit
  profile functional `Psi` of its edge polynomial (proved by hand, a length
  formula of the known wreath-product / free-solvable type). Hence, for every
  shape whose rotation number `zeta_T` is algebraic and not a root of unity,
  `n_T = (1/2) min_{m != 0} Psi(mu_T m)`; for degree >= 4 this is only a
  variational formula.
- For `beta^2` rational (and `zeta_T` not a root of unity, i.e. `beta^2` not
  in `{1, 3, 1/3}`) the minimum is at `m = 1` or `m = 1 + t`, and
  `n_T = 6c + min(e, 3(c - e))` for `e < c`, `n_T = 3(c + e)` for `e > c`
  (**theorem**, all such shapes). For rational legs `6c_T < n_T < 9c_T`,
  `n_T = 33` only for `(1,2)`, `n_(1,3) = 39`, all others `>= 87`; the
  depth-32 universality follows without computation, the modular certificate
  remaining an independent check. Over all shapes with `zeta_T` not a root of
  unity, `n_T >= 11`, with equality for one similarity class
  (`beta^2 = (7 + 2 sqrt 13)/3`). Earlier versions had only the sandwich
  `max(33, c_T) <= n_T <= 24 c_T + 8` and a law checked on thirteen shapes.

### Structure of the generic group (paper 1)

- The common sequence is the orbit growth of the generic right triangle,
  realised by transcendental leg ratios.
- The generic group `W_gen` is a proper quotient of the Coxeter group
  `W = <R0,R1,R2 | Ri^2, (R0R1)^2>`. Its subgroup on which the linear part is a
  rotation is `Z wr Z` of index 4, so `W_gen` is virtually the lamplighter group. The
  translation lattice is computed exactly as `T = 2(t-1) Z[t^{+-1}]` by a
  Mayer-Vietoris/Crowell identification with a cyclic `Z[Q]`-ideal.
- The word metric: `l_T = l_R + 2c`, a relaxed length plus twice an explicit
  connectivity penalty. **Both bounds are proved**: with `l_R` and `c` the
  site-local closed forms, `wordLength = l_R + 2c` holds for every element
  (Lean theorem `metricAll`, via `PhiLipschitz.lean`). `conj:lowerbound` was
  verified with 0 exceptions on all 275,823 elements to depth 24 before it was
  proved; a previous version deduced it from a finite-state argument that was
  circular, retracted in `rem:lowerbound-open`. Still verified, not proved:
  that the closed form `l_R` is also the minimum over relaxed realisations.
- Growth rate `beta_2 = 1.4916177871...`, and `3/2` is excluded; `lim u_d^(1/d)`
  exists by Fekete's lemma. The lower bound counts pure-travel elements: their
  word length is the closed form `l_R` (Lean,
  `TravelInvCTrue.wordLength_eq_lRTrue_of_pureTravel`), and their count has
  limsup rate at least `1/sqrt(q*)` (`prop:beta2-tlower`, from paper 2's
  `prop:travelsum` at `k = 1` and the certified sign change at `q*`). The upper bound uses word length being at least the closed
  form `l_R` (Lean, `metricAll`) and the transfer model (M), whose assembly step is
  proved by hand and checked in Lean 4 for the definitions in `lean/M3Defs.lean`
  (formally linked to the Mathlib definitions by `M3Port.M3prime_exists_correctedSpan`), reviewed for faithfulness by an AI referee, not by a person. Because the relaxed series has non-negative
  coefficients, Pringsheim's theorem reduces the analytic part to the real segment,
  where paper 2's `lem:posseg` excludes zeros of the bulk and gate factors on
  `(0, 0.45]`; `code/beta2_gate` certifies this and the bracket for `q*` in exact
  rational arithmetic. Neither bound uses (R-J). The termwise inequality
  `u_n <= v_n` is not proved and is not used.

- With respect to `{R0, R1, R0R1, a, a^-1, b, b^-1}`, `a = R2R0`,
  `b = R0R1R2R1`, the same group has **rational** growth series
  `(1+3z)(1-z^2)^4(1+2z-z^2) / ((1-4z^2+z^4)^2 (1-2z-z^2))`, growth rate
  `1+sqrt(2)` (paper2a `prop:rationalgenset`; hand proof, counts checked to
  radius 14 by `code/genset_check`, not formalised).

### The rational triangle groups `W_T` (paper 1, Section 8)

- Structure (`prop:WT-structure`): the rotation subgroup is
  `Z[zeta_T^{+-1}] x| Z`, of index 4; `W_T` is dense in `Isom(R^2)`, solvable
  of derived length exactly 3, not finitely presented, and quasi-isometric to
  `R^2` times a horocyclic product of Bruhat-Tits trees (for `(1,2)`,
  `R^2 x DL(5,5)`).
- The stable norm on the translation lattice is round, `||v||_T = kappa_T |v|`
  (`prop:round-norm`), with explicit bounds on `kappa_T`
  (`kappa_(2,1) <= 12/5`); the exact value is open for every shape.
- Some translation has irrational stable norm, and its translation-length series
  has `|z| = 1` as a natural boundary (`thm:WT-R`, existential form). This says
  nothing about the growth series.
- The growth series `F_T` is not rational, algebraic or P-recursive in explicit
  low-complexity boxes, for every `T` at once (`thm:WT-lowcomplexity`,
  computer-assisted), and, given paper 2's `thm:nonDfinite`, only finitely many
  `T` admit such a relation of any fixed complexity (`thm:WT-blowup`). That
  `F_T` is not D-finite is **conjectural** (`conj:WT-nonDfinite`).
- New data (`rem:WT-numerics`): modular lower bounds for `u_d^(1,2)` to depth
  41 and for the `(1,3)` and `(2,7)` triangles, and exact spheres of two toy
  groups (`code/zeta_probe/wt_growth/`, `code/zeta_probe/zeta_toy_growth/`).

### Arithmetic of the growth series (paper 2)

`U` and `V` are the growth series of the universal group `W_univ`: `U` counts
by word length (`U = A396406`), and `V` counts by relaxed length. Three inputs
were carried as hypotheses by earlier versions. All three are now theorems:

- **(M)**, the strand-walk transfer model, is `thm:model`. The metric identity
  `wordLength = l_R + 2c` for every element (`metricAll`) and the faithfulness
  of the model to the affine group `W_gen` over `Z[t^{+-1}]` (`RJPhi.lean`) are
  formalised in Lean, as is the passage to `W_univ` (evaluation at a transcendental
  `zeta` with `|zeta| = 1`, `M3Port/EvalZeta.lean`). The assembly
  step (M3'), in corrected form, has a hand proof in Appendix `app:M3prime` and
  is checked in Lean 4 for the definitions in `lean/M3Defs.lean` (formally linked to the Mathlib definitions by `M3Port.M3prime_exists_correctedSpan`), reviewed for faithfulness by an AI referee, not by a person; the 29 Mathlib-free files `lean/M3*.lean` prove it (`M3prime` in
  `lean/M3Prime.lean`) for their own transcription of the definitions.
- **(T)**, invariance of the travel block, is `prop:travelinv`. The closed-form
  cycle count vanishes on pure-travel elements (Lean, `TravelInvCTrue.lean`);
  that the marker does not enter the travel operator rests on (M3'), proved by
  hand and checked in Lean 4 for the definitions in `lean/M3Defs.lean` (formally linked to the Mathlib definitions by `M3Port.M3prime_exists_correctedSpan`), reviewed for faithfulness by an AI referee, not by a person.
- **(R-J)**, the non-vanishing of the junction pairing, is now
  `thm:realpoles` (paper2a, `sec:sep`): at every travel pole `q_m`, after the
  bulk denominator `D_y = S_e - g P_12` is cleared, the pairing reduces to
  `a A - b B` with `a, b > 0`, where `A = cos(xZ; q^2)` and `B = cos(Z/x; q^2)`
  are the q-cosine half a q-step either side of its zero `Z`, and the
  separation of consecutive zeros of the q-cosine (a monotonicity argument,
  in the zero theory of Koelink-Swarttouw) gives `AB < 0`. So every `x_m` is a
  pole of `U` and of `V`, of order `pi + 2 s_y >= 1`. Given (M) this is a hand
  proof with no numerical input; it does not use the gate, `thm:star`,
  `app:Se`, `app:gate`, `prop:selower` or the interval certificates.
  `thm:RJ` (closed form in `t_1` and positivity of `<lambda,R>`, from the gate
  for `tau_m <= 5e-3` and an MPFR interval certificate at `q_1, ..., q_12`,
  `code/zeta_probe/rj_certificates/`) is kept as an additional result. It is
  used for the exact pole order, the poles at `-x_m`, the case `Q = -1` and
  the accumulation off the real axis, not for the main theorem.

The results:

- **`thm:blocks` splits.** For each catalytic block `Sigma_0, Sigma_1, S_0, S_1`
  the Polya-Carlson dichotomy is **unconditional**: each is rational with poles
  at roots of unity, or has `|q| = 1` as a natural boundary and is
  transcendental over `Q(q)`. The exclusion of the rational alternative is
  unconditional for the two denominators `Sigma_1, S_1`, by a pole-path
  argument (`cor:polepath`). For the two numerators `Sigma_0, S_0` it rests on
  a coefficient-growth hypothesis that is verified by exact integer arithmetic
  out to degree 1156 and **not proved**; what the pole route reaches for them is
  only the joint statement that they are not both rational.
- **`thm:travelres` is unconditional.** The travel resolvent
  `Sigma_0/(1 - Sigma_1)` is transcendental over `Q(x)`. It uses no growth
  hypothesis, no asymptotic theorem and no statement about the model. Its one
  numerical input is `lem:T2abs`, of which it consumes only `|T_2(m pi)| < 1`
  against a computed worst value of 0.027; that bound is a verified enclosure
  over the parameter region, not a sampled one.
- **`thm:V` and `thm:U` rest on `thm:model` alone.** `V` and `U` have a pole
  at every `x_m` (`thm:realpoles`) and are transcendental over `Q(x)`. The
  chain uses no floating-point or interval computation; its computer-checked
  items are Lean proofs only. (M3') is proved by hand and checked in Lean 4 for the definitions in `lean/M3Defs.lean` (formally linked to the Mathlib definitions by `M3Port.M3prime_exists_correctedSpan`), reviewed for faithfulness by an AI referee, not by a person.
- **`thm:nonDfinite` and `thm:natboundary`.** `U` and `V` are not D-finite,
  even allowing coefficients holomorphic near the closed unit disc, so `u_n` and
  `v_n` are not P-recursive, and `|x| = 1` is a natural boundary of both
  (standing input `thm:model`, through `thm:realpoles`). For the travel
  resolvent both statements are unconditional. The mechanism is the infinite
  pole set in the disc (`lem:mero`, `lem:odeposes`) and the Polya-Bertrandias
  theorem. The bivariate series `W(x,y)` is not D-finite either, and `U`, `V`
  satisfy no q-difference equation with `Q` not a root of unity and no Mahler
  equation (`sec:beyond`; the Mahler part also uses the window statement of
  `lem:infpoles`, which rests on a verified interval bound).
- **`thm:fredholm`.** The travel pole equation is a Fredholm determinant:
  `det(I - lambda T)` is the q-cosine `cos(sqrt(lambda) Z; q^2)`, a multiple of
  the Hahn-Exton function `J^(3)_{-1/2}`, so the travel poles are its zeros; the
  eigenvalues are simple, and infinitely many poles follow without the `T_2`
  input (`sec:fredholmdet`).
- The gate (used only for `thm:RJ` and what depends on it): the amplitude
  estimate `(star)` and the denominator bound
  `|S_e| >= 0.63 sqrt(tau)` are proved for every travel pole with
  `tau <= 5e-3` (`thm:star`, `app:Se`); at the six poles above that threshold
  the gate quantities are checked by high-precision evaluation without
  interval arithmetic. `thm:L` gives the bulk dictionary and the finiteness of
  `B_0 = 1/(1 - g t_1)` at every travel pole, with the same caveat at
  `q_2, ..., q_6`. The false positivity claim that
  earlier versions attached to `thm:L`, and the identity `eq:liftident`, are
  removed.
- **Evidence for the assembly.** Earlier versions cited agreement "to `v_14`".
  That check was a sweep of the bridge `l_T = l_R + 2c`, not of the assembled
  blocks, and it is withdrawn. It is replaced by a breadth-first enumeration of
  `W_univ`: exact series agreement to `x^26` at `y = q` in all three sectors, and
  to `x^22` at `y = q^2`. At symbolic `y` all 816 coefficients with `l_T <= 31`
  agree (`5.03e6` elements), and a deliberately corrupted model is detected.
  `v_0 .. v_19` are certified.
- The site-cost law of the model is a theorem inside the crossing optimisation
  (`lem:transport`, `cor:localcost`), and its marker clause is corrected: the
  junction cost is `max(|d_L - 1|, |d_R|)`, not the `max(|d_L| - 1, |d_R|)`
  carried by earlier versions, which is false on every cell with `d_L <= -2`
  and `|d_R| <= |d_L|`. The shield law is half proved: `c >= |Z|` (`prop:cut`).
  The reverse inequality `c <= |Z|` is verified and not proved
  (`rem:shieldowes`). `thm:model` no longer needs it, because `metricAll`
  proves the metric identity directly. That the closed form `l_R` is also the
  minimum over relaxed realisations is paper 1's metric formula. It bears only
  on reading `V` as a relaxed count.
- Open: whether the **number** `beta_2` is transcendental.
- An orthogonal route via Christol's theorem, independent of all the above,
  would give a second proof for `U`. The `p`-kernel of `(u_n mod p)` is computed to be maximally
  non-automatic at `p = 3, 5` and machine-checked at `p = 3`; a proof for
  dense-support series is open.

### Shortest relations (paper 4)

- There are exactly 33 shortest relations common to all Euclidean triangles,
  each equating two reduced words of length 11, and for all shapes outside a proper
  Zariski-closed set they are the only coincidences in the ball of radius 11.
  For such a generic (non-special, in particular non-right) triangle the growth
  sequence begins `1,3,6,12,24,48,96,192,384,768,1536,3039,6012`. This is not the
  right-triangle sequence: right triangles have the length-4 relation from the
  right angle, and their sequence is A396406 (`1,3,5,8,13,...`). The group is not
  a free product `C_2*C_2*C_2`; the first relations have length 22.
- The translation subgroup is identified with the finitely supported integer
  flows on the honeycomb Cayley graph of the point group `Z^2 x| C_2`, and outside countably many
  proper subvarieties the word length equals the `l^1` norm of the flow plus
  twice the least number of edges joining its support to the base vertex. **That
  length formula is not new**: it goes back to Droms, Lewin and Servatius
  (PAMS 1993, Theorem 2, stated there with a minimal spanning tree on the
  components of the support) and is, in this minimal-forest form, Theorem 2.10
  of Myasnikov, Roman'kov, Ushakov and Vershik, for the groups `F/N'`. What
  is established here is the identification placing `G_tau` in their setting,
  plus the difference caused by the generators being involutions.
- On the strata where one angle is `pi/m`, each divisor `d` of `m` with
  `2 <= d <= m/2` contributes `d^2 - 1` relations at depth `m + m/d`, which for
  even `m` gives `(m/2)^2 - 1` relations at depth `m + 2`.

### Orthoscheme reflection groups (paper_orthoscheme)

Four statements are proved unconditionally: a dimension-free quotient
dichotomy; rationality of the right-angled Coxeter envelope with growth rate
`r_n = 1 + 2 cos(2 pi/(n+3))`; that for `n >= 3` every kernel element of word
length 6 is `(R_i R_{i+1})^{+-3}` at a `pi/3` pair (`thm:len6`); and a complete
classification, for rational leg tuples, of the rank-two relations, whose Diophantine input is that three
quartics have only trivial rational points, their Jacobians being the rank-zero
curves `24a1`, `72a2` and `y^2 = x^3 - x`.

Together these give, for rational leg tuples, the collision depth from two positional statistics of the
leg sequence: `cd_n = 3` when three consecutive legs are equal and `cd_n = 4`
when only an endpoint pair is equal, both **unconditional**. On the remaining
stratum `cd_n = infinity` exactly when the affine representation is injective.
The envelope `W_n` itself embeds in `O(n)`, hence in `Isom(R^n)`, for every
`n >= 3` (`thm:alln` in `merged_novel_paper.tex`), and `n = 2` is the proved
exception. Injectivity of the affine representation at a given shape is a
separate question. Its arithmetic form ("Class C faithfulness") is **false**
(`thm:masterCfalse`). Its generic form is **true for every `n >= 3`**
(`thm:generic` in `merged_novel_paper.tex`, via `lem:Kplus`, the orthoscheme
Gram matrices being exactly the positive continuant locus): the affine
representation is injective on a co-null, comeagre set of leg tuples containing
every tuple with algebraically independent ratios, so the generic
`n`-orthoscheme group is the Coxeter group `W_n`, finitely presented, with
rational growth series `W_n(t)`. In the plane the representation is not
injective, and the generic series `U` is not D-finite; so the plane is the only
dimension in which the generic growth series is not rational
(`cor:dimcontrast`). Still open: rationality at non-generic shapes, and
faithfulness at a given Class C tuple for `n >= 4`.

`thm:barrier` shows the planar amenability argument cannot be run in any
dimension `n >= 3`: `O(n)` contains a free subgroup of rank two for `n >= 3`, so
`Isom(R^n)` is not amenable as an abstract group.

**Retraction.** An earlier version of this material argued unconditional
faithfulness for `n >= 3` from `det Q_n = -prod a_i^2 != 0`. That is a non
sequitur and is withdrawn; see `rem:detQ-nonsequitur` in
`paper_orthoscheme.tex`. Earlier releases of this README repeated the withdrawn
claim.

### Hahn-Exton q-cosine (retired: paper/retired/hahn_exton_qcosine)

For every `0 < q < 1` the difference Galois group over `C(z)` of the
second-order q-difference equation satisfied by the Hahn-Exton q-cosine
contains `SL_2`, and the equation admits no sigma-delta integrability relation.
Via Hardouin-Singer and Dreyfus-Hardouin-Roques these give a second route to
differential transcendence over `C(z)`. **That transcendence is already known**,
and in stronger form, from Adamczewski-Dreyfus-Hardouin and Nishioka; what is
offered here is the explicit Galois-theoretic computation, valid also at
algebraic `q`. The paper also records the regularized product of the positive
zeros and proves an unconditional effective non-rationality bound for `beta_2`.
Transcendence of the number `beta_2` is open.


## Formalisation in Lean 4

Two projects. No default target contains a `sorry`. The superseded `GraphCoprime.lean` in the second project, which is not a default target, has four.

| | Toolchain | Targets | Contents |
|---|---|---|---|
| `lean/` | `v4.13.0` | 101 | Mathlib-free. For the note `lamplighter_q35` (`BodartQ35`): the exact word length in Bodart's groups and the finite automaton for the rigidity condition (not the rationality of the series). The word-length formula of the paper `gamma` for the two-generator group (`GammaMetric`: both bounds, for every element, with the identification with composition of the affine maps `a`, `nu`; the series and analytic results of that paper are not formalised). The eight length-10 affine relations on `(3,4,5)`, the Coxeter relations, a first-principles BFS of A396406 to depth 17, the Fibonacci coincidence, the Schur-complement determinant identity on concrete leg sequences, Euler's theorem for finite directed multigraphs, the combinatorial core of the metric bounds, the rotation-relation classification, and the finite content of paper 1's appendices; the translation-metric lower bound in graph-and-walk form without a connectivity hypothesis (`TriangleConnectors`; the identification of word length and translations with walk flows is not formalised). Added in v12.6.0 to v12.8.0, all standard axioms only: `Bodart*` (the presented group of `lamplighter_q35`, rationality of the series for eventually periodic `I`, Johnson's theorem for the lamplighter, the decomposition of `R_I`, the sparse-set irrationality results; analytic results and most of the two-variable statement not formalised); `Dev*` (translation length theorem and arithmetic lemma of paper 1 in full; the quadratic deviation law as sphere counts in a concrete model of `W_T`, whose identification with the reflection group needs complex numbers and is not formalised; the general-shape theorem under a named hypothesis); `Gam*` (rationality of the growth series of `gamma` for the generating set `{a, b, nu}` in the affine model, not the growth rate and not the non-D-finite side); `M3*` (paper 2b's theorem `M3prime`, the identity behind the transfer model (M), for the definitions of `lean/M3Defs.lean`, formally linked to `lean/with_mathlib/` by `M3Port`, see below; the passage from it to the asymptotic is not formalised). Added in v12.9.0: `T2SiteCost`, `T2Convex` (integer cost arithmetic of the free chain of `gamma_weighted`: site-cost minimum, marker identity, convexity increment, `0 < rho_B < 1` at rational points; nothing analytic). Added in v12.10.0: `Q1Bracket` (rational inequalities behind the hand location of q_1; the bracketing and monotonicity arguments are on paper). Added in v12.10.1: `PossegBracket` (rational bounds of paper 2b's `lem:posseg`). |
| `lean/with_mathlib/` | `v4.30.0` | 174 default (178 libraries) | Requires Mathlib. Symbolic universality over `Q(a,b)` through `u_22`; the site-cost chain of paper 2's model; Mobius/Riccati factorisation at `l^1`; the Polya-Carlson coefficient bound; the mod-3 kernel censuses; the orthoscheme normals, rank-two exclusion and length-6 triple; the orthoscheme Gram continuant locus (`OrthoschemeGram`); the Fredholm minors of the travel kernel (`FredholmMinor`); the pole lemma for linear ODEs and the non-D-finiteness argument (`ODEPoles`, `NonDFinite`); the round stable norm (`RoundNorm`); the gap-run count of `cTrue` (`GapRuns`); `prop:travelinv`'s cycle count, `cTrue = 0` and word length `= lRTrue` on every pure-travel element (`TravelInvCTrue`); the honeycomb distance and its graph realisation; the census identities and stratum censuses of paper 4; the Hahn-Exton exponent, ledger, exclusion and zero-series files; the corrected metric identity (`CorrectedSpan`, `PhiLipschitz`); and paper 2's junction pairing and model (`RJ*`, `Tstar*`, `RoomB34`, see below). `M3Port/` (library `M3Core` compiles `M3Defs.lean` unchanged under v4.30.0, plus 17 M3 files ported with proof-only changes): `Agree`, `Values` prove every M3Defs definition equal to its `CorrectedSpan`/`Realisation` counterpart, and `M3Port.M3prime_exists_correctedSpan` states the assembly identity (M3') for `CorrectedSpan.lRTrue`/`cTrue` on `EltBridge.Elt`; axioms `propext`, `Classical.choice`, `Quot.sound` only. `PowerSeries`, `PowerSeriesU`: `M3Port.elementSeries_eq_m3Series` (in `PowerSeries (Polynomial ℤ)`, class count by `lRTrue`/`cTrue` = series from `W₊+W₋+W₀`) and `M3Port.uSeries_eq` (in `PowerSeries ℤ`, via `metricAll`: word-length series = substitution y ↦ x², i.e. U = W(x,x²) for the model's word length), same axioms. Not linked: the old forced-edge-0 span `PathData.A/B/lR`. |

Four libraries of the second project are not default targets (`GraphCoprime`,
`P1eArcDensity`, `P3NoQRelation`, `Paper4TierA`), so a bare `lake build` does not
check them. Not every file carries `#print axioms` lines. Certification is by exit status of a cold elaboration, then by
`#print axioms`; an empty axiom line is not evidence of success, because it also
appears for a failed constant.

In `lean/with_mathlib/`, twelve files use `native_decide` (`BFSDataImport`,
`CensusUniversal`, `CensusWitness`, `ComputableUniversality`, `CylCensus`,
`Paper1TierACensus`, `Paper1TierB1`, `PolyaCarlson`, `QZeroSeries`,
`SigmaKernel`, `SymbolicUniversality`, `UKernel`), as does
`lean/RightTriangleReflection.lean`. The declarations proved that way trust the
Lean compiler in addition to the kernel. `CylCensus.lean` is the slowest target at about 21
minutes; `SymbolicVerification.lean` needs about 9.6 GB to elaborate and is
cited by paper 1 as a tier-(i) result. The remaining files use only Lean's standard axioms.

**What is not formalised.** Paper 2's combinatorial layer is formalised and its
analytic layer is not. The paper lists, per analytic statement, the missing
Mathlib object that blocks it (`sec:leanboundary`). For `thm:V` and `thm:U` the
inputs not formalised are the analytic
steps below; the assembly (M3') has a hand proof and is checked in Lean 4 for the definitions in `lean/M3Defs.lean` (formally linked to the Mathlib definitions by `M3Port.M3prime_exists_correctedSpan`), reviewed for faithfulness by an AI referee, not by a person. The missing analytic
steps are those of `thm:realpoles` (the local form, the shift identities and the
separation of the zeros of the q-cosine), all hand proofs; the gate `thm:star`
and the interval certificates are no longer inputs. The analytic atoms are blocked
by Mathlib's current contents, which has no q-Pochhammer, no Jacobi triple
product, no Hahn-Exton q-Bessel, no q-difference equations and no steepest
descent. Each remaining star carries a recorded blocker in the paper. Absence of
a statement from a paper's Lean index table means there is no certificate for it.

Build:

```bash
# Mathlib-free project, about 20 seconds
(cd lean && lake build)

# Mathlib project; the first run downloads the prebuilt Mathlib cache
(cd lean/with_mathlib && lake update && lake exe cache get && lake build)
```


## Reproducing the computations

`code/reproduce.sh` runs the exact-rational certificates for the growth rate
(about 20 seconds); with `--lean` it also builds `TriangleConnectors` and
`GraphCoprimeNarrow`. It does not regenerate every number in the papers; the other
computations are listed below.

Python 3.10+ and Rust 1.70+.

```bash
# Word-metric solver self-check against BFS.  The cost roughly doubles per
# radius: measured 45 s, 87 s and 160 s at radii 9, 10 and 11, so the full
# radius-14 check quoted in the paper is on the order of tens of minutes.
python3 code/zeta_probe/lamp_profile.py 11

# Regenerate A396406 from the normal form and the metric formula, no BFS
cd code/zeta_probe/fire_rust && cargo run --release -- fire 16

# Uniform universality certificate through depth 30 (a few minutes)
python3 code/zeta_probe/certify.py 30

# Depth-38 certificate (Rust)
cd code/zeta_probe/certify38_rust && cargo run --release

# Checks of the exact deviation depth (not used in the proofs)
cd code/zeta_probe/tools/devlaw && cargo run --release -- min 400

# Orbit BFS (Rust, disk-streaming frontier; see its README for depth budgets)
cd code/rust_bfs && cargo build --release && ./target/release/bonfioli_bfs 32 4 1
```

Selected certificates for paper 2:

```bash
# Verified enclosure of the rectangle bound of lem:T2abs (branch and bound, MPFR,
# outward directed rounding on every operation)
cd code/zeta_probe/tools/t2abs_iv && cargo run --release -- scan <wmax>

# Exact site-cost law and gap-run cycle count of the transfer model (M)
cd code/zeta_probe/tools/sitecost && cargo run --release

# Block coefficient growth, exact integer arithmetic, two independent routes
python3 code/zeta_probe/blocks_growth.py

# Length-6 kernel exclusion for orthoschemes, exact integer matrices,
# over primitive integer leg tuples in dimension n with legs bounded by L
cd code/zeta_probe/tools/ortho_len6 && cargo run --release -- 3 200

# (R-J) positivity at q_1..q_12, MPFR interval arithmetic (thm:RJ)
cd code/zeta_probe/rj_certificates/r35rust && cargo build --release && \
  ./target/release/r54b ../models/poles_40.json 8,200 1 2 3 4 5 6 7 8 9 10 11 12

# Certified zero count of 1 - Sigma_1: 13 zeros on [0, 0.9988]
cd code/zeta_probe/rj_certificates/r39pole && cargo build --release && \
  ./target/release/r39pole 0.985 0.9988 256 40 8
```

`code/zeta_probe/rj_certificates/README.md` lists every certificate there, with
its arguments and trust base (MPFR plus hand-written interval code).

`code/zeta_probe/README.md` indexes that directory. `code/reproduce/` holds
standalone scripts that do not depend on it.


## OEIS

| Sequence | What it counts | Status |
|---|---|---|
| [A396406](https://oeis.org/A396406) | 2D right triangle, unequal legs | Published |
| [A397439](https://oeis.org/A397439) | 3D orthoscheme, generic legs (see paper1b.pdf) | Published |
| [A397437](https://oeis.org/A397437) | 4D orthoscheme, generic legs (see paper1b.pdf) | Published |
| [A396927](https://oeis.org/A396927) | 5D orthoscheme, generic legs (see paper1b.pdf) | Published |
| [A397438](https://oeis.org/A397438) | 6D orthoscheme, generic legs (see paper1b.pdf) | Published |
| [A396953](https://oeis.org/A396953) | 7D orthoscheme, generic legs (see paper1b.pdf) | Published |

Each of the orthoscheme entries is the
coefficient sequence of the rational function `W_n(t)` with dominant pole
`1/r_n`; A396406 is of a different nature, agreeing with `W_2(t)` only to
degree 9. See `rem:oeis` in `paper_orthoscheme.tex`.


## Citing

Concept DOI [10.5281/zenodo.20370090](https://doi.org/10.5281/zenodo.20370090),
which always resolves to the latest archived release. Metadata in
`CITATION.cff`.


## Status of the formalisation

The Lean development is in `lean/with_mathlib/` (Mathlib project) and `lean/`
(Mathlib-free). No default target contains a `sorry`. Files using
`native_decide` are listed above. Claims below are machine-checked unless marked
otherwise.

**Graph-polynomial coprimality files.** Eleven files in `lean/with_mathlib/` formalise the corrected coprimality statements of `merged_novel_paper.tex`. They form the library `GraphCoprimeNarrow`, which is in `defaultTargets` and builds with `lake build GraphCoprimeNarrow` (observed: 1611 jobs, exit 0, no `sorry`, every `#print axioms` line lists only `propext`, `Classical.choice`, `Quot.sound`). The files import only individual Mathlib modules, not `Mathlib.Tactic`, so that the build stays within about 2.8 GB. The older `GraphCoprime.lean` keeps four `sorry` declarations superseded by these files; it remains a library but is no longer a default target.

| Paper label | Statement (corrected) | Lean name | File |
|---|---|---|---|
| `lem:setcoprime` | If every edge of `H` lies in a component meeting `S`, and `d` divides `f_H` and every `f_{H-s}`, `s` in `S`, then `d` is a unit. | `GraphCoprime.lemS` | `GraphCoprimeS3.lean` (uses `GraphCoprimeCore`, `GraphCoprimeS1`, `GraphCoprimePendant`, `GraphCoprimeS2`) |
| `lem:coprime` | `gcd(f_H, f_{H-u}) = 1` when `u` is non-isolated and every edge of `H` lies in the component of `u`. | `lem_coprime'` | `GraphCoprimeS4.lean` |
| `lem:coprime2` | For connected `G` and an edge `uv` with both degrees at least 2: `gcd(f_{G-u}, f_{G-v}) = 1` and `gcd(f_{G-e}, f_{G-u-v}) = 1`. | `lem_coprime2a'`, `lem_coprime2b'` | `GraphCoprimeS4.lean` |
| `thm:irred` | `f_G` is irreducible for connected `G` with at least 2 edges. | `thm_irred'` | `GraphCoprimeI5.lean` (via `GraphCoprimeI1` to `I4`) |

The earlier statements of `lem:coprime` and `lem:coprime2` lacked the
connectivity or component hypothesis and were not correct as stated. The old
`lean/with_mathlib/GraphCoprime.lean` still carries those statements and four
declarations closed by `sorry`; they are superseded by the files above, and it is
not a default target. Irreducibility is proved over integer coefficients; the
passage to rational coefficients is Gauss's lemma and is not part of the Lean
statement.

**Travel-block invariance (`TravelInvCTrue.lean`).** A default target, importing `GapRuns` and `RJMetricAll`. It defines `PureTravel` (deposit support inside the travel interval) and proves `noGap_of_pureTravel` and `cTrue_eq_zero_of_noGap` (for `k* != 0`), `cTrue_eq_zero_of_pureTravel` (all `k*`) and `wordLength_eq_lRTrue_of_pureTravel` (via `metricAll`). No `sorry` or `native_decide`; the `#print axioms` lines of all four list only `propext`, `Classical.choice`, `Quot.sound`. This is the combinatorial part of `prop:travelinv` (paper2, paper2a) and of `prop:beta2-euler` (paper1), and the lower bound for `beta_2` uses its last theorem. That the marker does not enter the travel operator rests on (M3'), a hand proof checked in Lean 4 for the definitions in `lean/M3Defs.lean` (formally linked to the Mathlib definitions by `M3Port.M3prime_exists_correctedSpan`), reviewed for faithfulness by an AI referee, not by a person.

**New in v10.5.0.** Six files in `lean/with_mathlib/`, all in `defaultTargets`
(130 targets from 129 source files at that version). None uses `sorry` or `native_decide`; the recorded axiom output
lists only the standard axioms.

| File | Theorems | Contents |
|---|---|---|
| `OrthoschemeGram.lean` | 18 | `lem:Kplus` of `merged_novel_paper.tex`: the continuants of the orthoscheme Gram data in product form and positive, `D_{n+1} = 0`, the explicit inverse map, and injectivity up to scale. |
| `FredholmMinor.lean` | 18 | Paper 2's `thm:fredholm`(iii): `det[y_max(i,j)]` for every `k`, the principal minors of the travel kernel, the gap sums, and the closed form `(2(1-q))^k q^{k^2}/(q;q)_{2k}` as a `HasSum`. |
| `ODEPoles.lean` | 9 | `lem:odeposes`: a meromorphic solution of a linear ODE has no pole where the leading coefficient is nonzero. |
| `NonDFinite.lean` | 22 | `thm:nonDfinite` in abstract and disc form: a meromorphic function on the unit disc with infinitely many poles satisfies no linear ODE (homogeneous or inhomogeneous) with coefficients holomorphic near the closed disc, in particular none with polynomial coefficients, and no contracting linear q-difference equation. Pole existence enters as a hypothesis. |
| `RoundNorm.lean` | 13 | Abstract part of paper 1's `prop:round-norm`: a homogeneous function on C that is invariant under an irrational rotation and bounded on the unit circle equals `s(1)|v|`. |
| `GapRuns.lean` | 22 | For `k* != 0`, `cTrue` is the sum over maximal gap runs of `(L - shield)`, with the shield matched to the junction cuts of Lemma J (the combinatorial core of paper 2's (M3'), outside the `k* = 0` sector). |

**New in v10.4.0 (paper 2's (M) and (R-J)).** Ten files in `lean/with_mathlib/`,
all in `defaultTargets`. None uses `sorry` or `native_decide`, and the recorded
`#print axioms` output lists only the standard axioms. Counts are `#print axioms`
lines per file, 104 in all:

| File | `#print axioms` | Contents |
|---|---|---|
| `RJMain.lean` | 24 | The `X`, `Y` shift identities and their solutions (`X_shift`, `Y_shift`, `X_closed`, `Y_closed`), including the double-sum interchange (`summable_swap`). |
| `RJShift.lean` | 7 | Shift-identity support for `RJMain`. |
| `RJClosedForm.lean` | 11 | The closed forms of `Pi_1`, `Pi_q` (`closed_form`, `closed_form_yq`) and the positivity step from the gate bound (`gate_bound`, `bracket_pos`, `bracket_yq_pos`). |
| `RJIdentities.lean` | 15 | Auxiliary finite identities for the travel recursion (Casoratian telescoping). |
| `RJLemmaJ.lean` | 10 | The junction cut criterion used in `app:M3prime`, against `SiteCost.PathData.cut`. |
| `RJPhi.lean` | 15 | Faithfulness of the model to `W_gen` over `Z[t^{+-1}]`: the affine realisation intertwines the three generators and is injective. |
| `RJMetricAll.lean` | 1 | `metricAll`: `wordLength = lRTrue + 2 cTrue` for every element. |
| `TstarCore.lean` | 2 | The leapfrog drift identity behind the gate amplitude. |
| `TstarAmplitude.lean` | 8 | Amplitude bounds for the leapfrog invariant `G_s` (AM-GM step, per-step ratio, telescoped max/min bound). |
| `RoomB34.lean` | 11 | A parallel development of the same leapfrog amplitude bounds. |

In these files the gate, the analytic estimates and the eigen-relations of `R`
enter as hypotheses.

**Closed.**

- The free-product block-reduction step of paper4's `cor:onset`: for `W_m =
  D_m * C_2`, any list of blocks that are each nontrivial in `D_m` and
  individually geodesic concatenates geodesically across all three
  generators, unconditionally (`BlockAdditivity.block_additivity`,
  `BlockAdditivityGeneral.lean`), combined with the per-block dihedral
  geodesic bound (`ev_ne_rotation_of_short`, `DihedralGeodesic.lean`) and the
  general `D_m` word-length function (`DmLength.lean`). Together these give
  the full geometric-translation argument `rem:onset-lean` cites.
- `RunStrandsConnected` (the Eulerian-existence input to the shield law), at
  arbitrary even, non-constant widths, by explicit construction — `EltBridge`
  (`zzTurn`/`zzData`) and `VZigzag` for the widths a real group element has.
  This had been recorded for several releases as "confirmed hard, needs
  new-to-Mathlib graph theory"; that verdict is **withdrawn**.
- Hypothesis `(T)` (travel-block invariance) is a theorem and is no longer a
  standing hypothesis.
- `Elt.c = ConfigLoop.defect` for every group element.
- `prop:transtrick` unconditionally for Euclidean isometries; `prop:reduce`
  modulo `lem:noab` alone.
- The three-regime deviation law as a computable, verified shape lookup
  (`DeviationLaw`): `c_T`, `e_T` are closed forms in `(a,b)`, regime selection
  is two integer comparisons, and `n_(1,2) = 33` verifies by `decide`.
- `cut s ↔ siteCost s = 0` (`PhiLipschitz`): a cut site is exactly a zero-cost
  site, so the `Φ = 0` conjunct in `PathData.cut` is redundant.
- **The full corrected metric identity, unconditionally, for every reachable
  `g`**: `wordLength g = lRTrue g + 2 * cTrue g` (`PhiLipschitz.wordLength_eq_lRTrue_add_two_cTrue`).
  v10.3.0 closed both directions left open at v10.0.0. The lower bound
  (`wordLength_ge_lRTrue_add_two_cTrue`) follows from the 1-Lipschitz property
  of `Φ = lRTrue + 2·cTrue` over all three generators. The upper bound
  (`wordLength_le_lRTrue_add_two_cTrue`) follows from a fully unconditional
  descent lemma (`exists_descent_unconditional`: for any `g` not the identity,
  at least one of the three generators strictly decreases `Φ`, with no
  restriction on the cursor position `kstar`) and a strong induction on `Φ`
  that builds an explicit reaching word of length `Φ(g)` (`reaches_of_phiZ`),
  using that all three generators are involutions to run the chain backward
  from `g` to the identity.

**Retracted or corrected in v10.3.0** — anyone citing v9.x should re-check.

- The metric identity `l_T = l_R + 2c` is **false as formalised**, for the Lean
  development's own `c`; it fails at the identity element. Two definitional
  causes (the formal span forces edge 0 into every configuration; the formal cut
  set omits the boundary-shield site). Repaired additively in `CorrectedSpan`;
  the repaired identity is now proved, both directions, unconditionally, for
  every reachable `g` (`PhiLipschitz.wordLength_eq_lRTrue_add_two_cTrue`, see
  above).
- `(M3)`/`eq:assembly` is **vacuous as stated**: satisfiable for arbitrary `W`,
  and de-truncating does not help. A proof in that form would establish nothing.
  Named, non-vacuous replacement with a uniqueness theorem in
  `AssemblyContract`.
- The single-chain zigzag described in `EltBridge`'s own docstring is **false**
  at even multiplicities; the correct construction is spine+zigzag. The counting
  core is kernel-checked in `ZigzagParity`.

**Open.** `(M2)`'s reverse shield inequality, which `thm:model` no longer needs;
for the assembly (M3'), now formally linked to `CorrectedSpan` by `M3Port.M3prime_exists_correctedSpan`
(hand proof in paper 2's Appendix `app:M3prime`), the coefficient series are now Mathlib power series identities (`M3Port.elementSeries_eq_m3Series`, and `M3Port.uSeries_eq`: U = W(x,x²) for the model's word length); the old forced-edge-0 span of `Realisation`
(`PathData.A/B/lR`) is not linked; the link to plane isometries is in `M3Port/EvalZetaIsom.lean`; and `lem:noab`. (The formalised metric identity's own
lower bound, listed as open in v10.0.0, was closed in v10.3.0.)

## On the use of AI

This work was produced through extended human-AI collaboration. The
mathematical development was AI-led under human direction: the principal model
was Anthropic's Claude, cross-checked against other large language models in an
adversarial review process. The AI derived and wrote the proofs and the paper
text, wrote the exact-rational BFS and the Rust tools, produced the SymPy and
SageMath symbolic and rank-0 descent verifications, and carried out the Lean 4
formalisation. The author, an independent researcher and not a professional
mathematician, directed the investigation, ran the cross-checking, verified that
the computational artifacts run and reproduce, and is responsible for the final
text and any remaining errors. The Lean 4 certificates are provided so that the
machine-verifiable claims need not rest on trust in either the human or the AI
contributors; the papers state, per statement, which claims those are.


## License

- Text and papers: CC-BY-4.0.
- Code: MIT.
