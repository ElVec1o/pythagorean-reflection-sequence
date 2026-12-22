import HTPairPlace
import HTParity
import HTUV

/-!
# From `q` to `x`: `H(x^k)`, `H(-x^k)`, `k` odd

`pair_transfer`: if the series `2H_0(q^k)`, `2q^k H_1(q^k)` are differentially independent in `q`, then so are
`H(x^k)`, `H(-x^k)` in `x`.  Both families of derivatives of order at most `n`, for the `k ≤ m`, have the same number
of members and the members of the first are algebraic over the second.
-/

namespace HT

open Polynomial

noncomputable section

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [CharZero K]

local notation "𝔸" => PowerSeries K

lemma diffIndep_iff {ι : Type*} (f : ι → 𝔸) :
    DiffIndep f ↔ AlgebraicIndependent K[X] fun p : ι × ℕ => HT.dq^[p.2] (f p.1) := by
  have e : ∀ P : MvPolynomial (ι × ℕ) K[X],
      MvPolynomial.aeval (fun p : ι × ℕ => HT.dq^[p.2] (f p.1)) P = evalADEs f P := by
    intro P
    rw [MvPolynomial.aeval_def, evalADEs]
    congr 1
  rw [algebraicIndependent_iff]
  constructor
  · intro h P hP
    by_contra h0
    exact h P h0 (by rw [← e, hP])
  · intro h P h0 hP
    exact h0 (h P (by rw [e, hP]))

/-- `x` is algebraic over `x²`, in the form needed here. -/
lemma dbl_indep {σ : Type*} {g : σ → 𝔸} (h : AlgebraicIndependent K[X] g) :
    AlgebraicIndependent K[X] fun i => dbl (g i) := by
  classical
  rw [algebraicIndependent_iff] at h ⊢
  intro P hP
  have hsplit : ∀ F : K[X] → K[X],
      MvPolynomial.aeval g (∑ u ∈ P.support, MvPolynomial.monomial u (F (P.coeff u))) =
        ∑ u ∈ P.support, (F (P.coeff u) : 𝔸) * ∏ i ∈ u.support, g i ^ u i := by
    intro F
    rw [map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [MvPolynomial.aeval_monomial, PowerSeries.algebraMap_apply', Algebra.algebraMap_self, PowerSeries.map_id]
    rfl
  have hev := congrArg evod hP
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, map_sum, map_zero] at hev
  have hterm : ∀ u : σ →₀ ℕ, evod (algebraMap K[X] 𝔸 (P.coeff u) * ∏ i ∈ u.support, dbl (g i) ^ u i) =
      ⟨(contract 2 (P.coeff u) : K[X]) * ∏ i ∈ u.support, g i ^ u i,
        (contract 2 (P.coeff u).divX : K[X]) * ∏ i ∈ u.support, g i ^ u i⟩ := by
    intro u
    have h2 : ∀ f : 𝔸, evod (dbl f) = algebraMap 𝔸 (Xser K) f := fun f => evod_dbl f
    rw [map_mul, map_prod]
    simp only [map_pow, h2]
    simp only [← map_pow, ← map_prod]
    rw [PowerSeries.algebraMap_apply', Algebra.algebraMap_self, PowerSeries.map_id, id_eq,
      evod_poly, mul_comm, ← Algebra.smul_def]
    ext1
    · rw [QuadraticAlgebra.re_smul, smul_eq_mul, mul_comm]
    · rw [QuadraticAlgebra.im_smul, smul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl fun u _ => hterm u] at hev
  let fr : Xser K →+ 𝔸 := ⟨⟨QuadraticAlgebra.re, rfl⟩, fun _ _ => rfl⟩
  let fi : Xser K →+ 𝔸 := ⟨⟨QuadraticAlgebra.im, rfl⟩, fun _ _ => rfl⟩
  have hre := congrArg fr hev
  have him := congrArg fi hev
  rw [map_sum, map_zero] at hre him
  have hz : ∀ F : K[X] → K[X], F 0 = 0 →
      ∑ u ∈ P.support, (F (P.coeff u) : 𝔸) * ∏ i ∈ u.support, g i ^ u i = 0 →
      ∀ u, F (P.coeff u) = 0 := by
    intro F hF hsum u
    have h3 := h _ ((hsplit F).trans hsum)
    have h4 := congrArg (MvPolynomial.coeff u) h3
    rw [MvPolynomial.coeff_sum] at h4
    simp only [MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero, Finset.sum_ite_eq'] at h4
    split_ifs at h4 with h5
    · exact h4
    · rw [MvPolynomial.notMem_support_iff.1 h5, hF]
  have hE := hz (contract 2) (by ext n; simp [coeff_contract]) hre
  have hO := hz (fun p => contract 2 p.divX) (by ext n; simp [coeff_contract]) him
  ext u n
  rw [MvPolynomial.coeff_zero, Polynomial.coeff_zero]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have := congrArg (Polynomial.coeff · m) (hE u)
    simpa [coeff_contract, mul_comm] using this
  · have := congrArg (Polynomial.coeff · m) (hO u)
    simpa [coeff_contract, mul_comm] using this

/-- Counting: as many series, over which an independent family is algebraic, are independent. -/
lemma indep_of_card {σ : Type*} [Finite σ] {g h : σ → 𝔸} (hh : AlgebraicIndependent K[X] h)
    (hc : ∀ i, Cl (Set.range g) (h i)) : AlgebraicIndependent K[X] g := by
  have : Fintype σ := Fintype.ofFinite σ
  have hf : FaithfulSMul K[X] 𝔸 := (faithfulSMul_iff_algebraMap_injective _ _).2 fun p q hpq => by
    rw [PowerSeries.algebraMap_apply', PowerSeries.algebraMap_apply', Algebra.algebraMap_self,
      PowerSeries.map_id] at hpq
    exact Polynomial.coe_injective K hpq
  let M := AlgebraicIndependent.matroid K[X] 𝔸
  have h1 : M.Indep (Set.range h) := AlgebraicIndependent.matroid_indep_iff.2 hh.to_subtype_range
  have h2 : Set.range h ⊆ M.closure (Set.range g) := by
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨j, rfl⟩
    exact hc j
  have h3 := h1.encard_le_eRk_of_subset h2
  rw [Matroid.eRk_closure_eq] at h3
  have hcard : (Set.range h).encard = ENat.card σ := by
    rw [← Set.image_univ, hh.injective.injOn.encard_image, Set.encard_univ]
  have h5 : (Set.range g).encard ≤ ENat.card σ := by
    rw [← Set.image_univ, ← Set.encard_univ]
    exact Set.encard_image_le _ _
  have hfin : (Set.range g).Finite := Set.finite_range g
  have h6 : M.Indep (Set.range g) :=
    (Matroid.indep_iff_eRk_eq_encard_of_finite hfin).2
      (le_antisymm (M.eRk_le_encard _) (h5.trans (hcard ▸ h3)))
  have h7 : (Set.range g).encard = ENat.card σ :=
    le_antisymm h5 (hcard ▸ h3.trans (M.eRk_le_encard _))
  have hinj : Function.Injective g := by
    rw [← Set.injOn_univ]
    refine (Set.finite_univ).injOn_of_encard_image_eq ?_
    rw [Set.image_univ, h7, Set.encard_univ]
  exact (algebraicIndependent_subtype_range hinj).1 (AlgebraicIndependent.matroid_indep_iff.1 h6)

/-- Derivatives of a product with a polynomial. -/
lemma Cl.dq_iter_mul {s : Set 𝔸} (i : ℕ) : ∀ (p : K[X]) (h : 𝔸), (∀ j ≤ i, Cl s (HT.dq^[j] h)) →
    Cl s (HT.dq^[i] ((p : 𝔸) * h)) := by
  induction i with
  | zero => exact fun p h H => (Cl.poly s p).mul (H 0 le_rfl)
  | succ i ih =>
    intro p h H
    have e : HT.dq ((p : 𝔸) * h) = ((derivative p : K[X]) : 𝔸) * h + (p : 𝔸) * HT.dq h := by
      rw [HT.dq, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      rw [show PowerSeries.derivative K (p : 𝔸) = ((derivative p : K[X]) : 𝔸) from PowerSeries.derivative_coe _]
      ring
    rw [Function.iterate_succ_apply, e, iterate_map_add]
    refine (ih _ h fun j hj => H j (by omega)).add (ih _ _ fun j hj => ?_)
    rw [← Function.iterate_succ_apply]
    exact H _ (by omega)

/-- `(2x)^i g^{(i)}(x²)` is the `i`-th derivative of `g(x²)` up to lower terms. -/
lemma dq_iter_dbl (g : 𝔸) (i : ℕ) : HT.dq^[i] (dbl g) - (((C 2 * X) ^ i : K[X]) : 𝔸) * dbl (HT.dq^[i] g) ∈
    Submodule.span K[X] ((fun l => dbl (HT.dq^[l] g)) '' Set.Iio i) := by
  have hsm : ∀ (p : K[X]) (f : 𝔸), p • f = (p : 𝔸) * f := fun p f => by
    rw [Algebra.smul_def, PowerSeries.algebraMap_apply', Algebra.algebraMap_self, PowerSeries.map_id]; rfl
  have hmono : ∀ i, Submodule.span K[X] ((fun l => dbl (HT.dq^[l] g)) '' Set.Iio i) ≤
      Submodule.span K[X] ((fun l => dbl (HT.dq^[l] g)) '' Set.Iio (i + 1)) := fun i =>
    Submodule.span_mono (Set.image_mono fun l hl => Nat.lt_succ_of_lt hl)
  have hmem : ∀ i l, l < i → dbl (HT.dq^[l] g) ∈
      Submodule.span K[X] ((fun l => dbl (HT.dq^[l] g)) '' Set.Iio i) := fun i l hl =>
    Submodule.subset_span ⟨l, hl, rfl⟩
  have hdp : ∀ (p : K[X]) (f : 𝔸), HT.dq ((p : 𝔸) * f) = (derivative p) • f + p • HT.dq f := by
    intro p f
    rw [hsm, hsm, HT.dq, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [show PowerSeries.derivative K (p : 𝔸) = ((derivative p : K[X]) : 𝔸) from PowerSeries.derivative_coe _]
    ring
  have hdd : ∀ l, HT.dq (dbl (HT.dq^[l] g)) = (C 2 * X : K[X]) • dbl (HT.dq^[l + 1] g) := by
    intro l
    rw [dq_dbl, hsm, Function.iterate_succ_apply', Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
  induction i with
  | zero => simp
  | succ i ih =>
    have hD : ∀ y ∈ Submodule.span K[X] ((fun l => dbl (HT.dq^[l] g)) '' Set.Iio i),
        HT.dq y ∈ Submodule.span K[X] ((fun l => dbl (HT.dq^[l] g)) '' Set.Iio (i + 1)) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨l, hl, rfl⟩ := hx
        beta_reduce
        rw [hdd]
        exact Submodule.smul_mem _ _ (hmem _ _ (Nat.succ_lt_succ hl))
      | zero => rw [HT.dq, map_zero]; exact Submodule.zero_mem _
      | add x y _ _ h h' => rw [HT.dq, map_add]; exact Submodule.add_mem _ h h'
      | smul p x hx h =>
        rw [hsm, hdp]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hmono i hx)) (Submodule.smul_mem _ _ h)
    have h1 := hD _ ih
    rw [HT.dq, map_sub] at h1
    change HT.dq _ - HT.dq _ ∈ _ at h1
    rw [hdp, hdd, ← Function.iterate_succ_apply' HT.dq] at h1
    have h2 := Submodule.add_mem _ h1 (Submodule.smul_mem _ (derivative ((C 2 * X) ^ i : K[X]))
      (hmem (i + 1) i (Nat.lt_succ_self i)))
    convert h2 using 1
    rw [smul_smul, ← pow_succ, hsm (((C 2 * X) ^ (i + 1) : K[X]))]
    abel

lemma Cl.dbl_iter {s : Set 𝔸} {g : 𝔸} (n : ℕ) (h : ∀ i ≤ n, Cl s (HT.dq^[i] (dbl g))) :
    ∀ i ≤ n, Cl s (dbl (HT.dq^[i] g)) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have h1 := dq_iter_dbl g i
    have h2 : ∀ y ∈ Submodule.span K[X] ((fun l => dbl (HT.dq^[l] g)) '' Set.Iio i), Cl s y := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨l, hl, rfl⟩ := hx
        have hl' : l < i := hl
        exact ih l hl' (by omega)
      | zero => simpa using Cl.poly s 0
      | add x y _ _ h h' => exact h.add h'
      | smul p x _ h =>
        rw [Algebra.smul_def, PowerSeries.algebraMap_apply', Algebra.algebraMap_self, PowerSeries.map_id]
        exact (Cl.poly s p).mul h
    have h3 := (h i hi).add ((Cl.poly s (-1)).mul (h2 _ h1))
    have hne : (((C 2 * X) ^ i : K[X]) : 𝔸) ≠ 0 := by
      intro h0
      have h4 : ((C 2 * X) ^ i : K[X]) = 0 := Polynomial.coe_injective K (by rw [h0, Polynomial.coe_zero])
      exact pow_ne_zero i (mul_ne_zero (C_ne_zero.2 two_ne_zero) X_ne_zero) h4
    refine IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hne) (Cl.poly s _) ?_
    convert h3 using 1
    rw [Polynomial.coe_neg, Polynomial.coe_one]
    ring

/-- `H(x)` and `H(-x)`. -/
def sgn (H : 𝔸) : Bool → 𝔸
  | false => H
  | true => PowerSeries.rescale (-1 : K) H

lemma dbl_xpow (k : Od) (f : 𝔸) : dbl (xpow k f) = xpow k (dbl f) := by
  have h : ∀ f : 𝔸, dbl f = PowerSeries.expand 2 two_ne_zero f := by
    intro f
    ext n
    rw [PowerSeries.coeff_expand, dbl, PowerSeries.coeff_mk]
    simp only [Nat.dvd_iff_mod_eq_zero]
  rw [h, h, xpow, xpow, ← PowerSeries.expand_mul, ← PowerSeries.expand_mul]
  congr 2
  exact mul_comm _ _

/-- **From `q` to `x`.** -/
theorem pair_transfer {H : 𝔸} {G : Bool → 𝔸} (h0 : G false = 2 * evenPart H)
    (h1 : G true = 2 * PowerSeries.X * oddPart H)
    (h : ∀ m, DiffIndep fun p : Bool × {d : Od // d.1 ≤ m} => xpow p.2.1 (G p.1)) :
    DiffIndep fun p : Bool × Od => xpow p.2 (sgn H p.1) := by
  classical
  have hC2 : (2 : 𝔸) = PowerSeries.C 2 := (map_ofNat _ 2).symm
  have e0 : dbl (G false) = H + sgn H true := by
    ext n
    rw [h0, hC2, map_add, sgn, PowerSeries.coeff_rescale, dbl, PowerSeries.coeff_mk]
    by_cases hn : n % 2 = 0
    · rw [if_pos hn, PowerSeries.coeff_C_mul, evenPart, PowerSeries.coeff_mk, show 2 * (n / 2) = n by omega,
        (Nat.even_iff.2 hn).neg_one_pow]; ring
    · rw [if_neg hn, (Nat.odd_iff.2 (by omega)).neg_one_pow]; ring
  have e1 : dbl (G true) = PowerSeries.X * H + -1 * (PowerSeries.X * sgn H true) := by
    ext n
    rw [h1, hC2, neg_one_mul, map_add, map_neg, dbl, PowerSeries.coeff_mk, mul_assoc]
    rcases n with _ | n
    · simp
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, sgn, PowerSeries.coeff_rescale]
      by_cases hn : (n + 1) % 2 = 0
      · rw [if_pos hn, PowerSeries.coeff_C_mul, show (n + 1) / 2 = n / 2 + 1 by omega,
          PowerSeries.coeff_succ_X_mul, oddPart, PowerSeries.coeff_mk, show 2 * (n / 2) + 1 = n by omega,
          (Nat.odd_iff.2 (by omega)).neg_one_pow]; ring
      · rw [if_neg hn, (Nat.even_iff.2 (by omega)).neg_one_pow]; ring
  rw [diffIndep_iff]
  refine algebraicIndependent_of_finite_type fun t ht => ?_
  -- a bound for the exponents and the orders
  obtain ⟨m, hm⟩ : ∃ m, ∀ p ∈ t, p.1.2.1 ≤ m ∧ p.2 ≤ m := by
    obtain ⟨a, ha⟩ := (ht.image fun p : (Bool × Od) × ℕ => p.1.2.1 + p.2).bddAbove
    exact ⟨a, fun p hp => by
      have : p.1.2.1 + p.2 ≤ a := ha ⟨p, hp, rfl⟩
      omega⟩
  let σ : Set ((Bool × Od) × ℕ) := {p | p.1.2.1 ≤ m ∧ p.2 ≤ m}
  have hσ : σ.Finite := by
    have hfin : {k : Od | k.1 ≤ m}.Finite :=
      Set.Finite.preimage (f := Subtype.val) Subtype.val_injective.injOn (Set.finite_Iic m)
    refine (((Set.finite_univ (α := Bool)).prod hfin).prod (Set.finite_Iic m)).subset ?_
    rintro ⟨⟨b, k⟩, j⟩ ⟨h2, h3⟩
    exact ⟨⟨Set.mem_univ _, h2⟩, h3⟩
  suffices hs : AlgebraicIndepOn K[X] (fun p : (Bool × Od) × ℕ => HT.dq^[p.2] (xpow p.1.2 (sgn H p.1.1))) σ from
    hs.mono hm
  have : Finite σ := hσ
  have hI := dbl_indep ((diffIndep_iff _).1 (h m))
  have hI2 := hI.comp (fun p : σ => (((p.1.1.1, ⟨p.1.1.2, p.2.1⟩), p.1.2) :
    (Bool × {d : Od // d.1 ≤ m}) × ℕ)) (by
      rintro ⟨⟨⟨b, k⟩, j⟩, h2⟩ ⟨⟨⟨b', k'⟩, j'⟩, h2'⟩ h3
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at h3
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h3
      rfl)
  refine indep_of_card hI2 ?_
  rintro ⟨⟨⟨b, k⟩, j⟩, hk, hj⟩
  simp only [Function.comp_apply]
  set s : Set 𝔸 := Set.range fun p : σ => HT.dq^[p.1.2] (xpow p.1.1.2 (sgn H p.1.1.1)) with hsdef
  have hmem : ∀ b, ∀ i ≤ m, Cl s (HT.dq^[i] (xpow k (sgn H b))) := fun b i hi =>
    Cl.of_mem ⟨⟨((b, k), i), hk, hi⟩, rfl⟩
  refine Cl.dbl_iter m (fun i hi => ?_) j hj
  rw [dbl_xpow]
  have hX : xpow k (PowerSeries.X : 𝔸) = ((X ^ k.1 : K[X]) : 𝔸) := by
    rw [xpow, PowerSeries.expand_X, Polynomial.coe_pow, Polynomial.coe_X]
  cases b
  · rw [e0, xpow, map_add, iterate_map_add]
    exact (hmem false i hi).add (hmem true i hi)
  · have e2 : xpow k (dbl (G true)) = ((X ^ k.1 : K[X]) : 𝔸) * xpow k (sgn H false) +
        ((-X ^ k.1 : K[X]) : 𝔸) * xpow k (sgn H true) := by
      rw [e1, Polynomial.coe_neg, ← hX]
      simp only [xpow, map_add, map_mul, map_neg, map_one]
      rw [show sgn H false = H from rfl]
      ring
    rw [e2, iterate_map_add]
    exact (Cl.dq_iter_mul i _ _ fun j hj => hmem false j (by omega)).add
      (Cl.dq_iter_mul i _ _ fun j hj => hmem true j (by omega))

/-! ### The closed forms -/

/-- The odd part of `H` from the closed form. -/
lemma odd_of_closed {c g n0 n1 : 𝔸} {H : 𝔸}
    (h : (⟨0, 1⟩ : Xser K) * algebraMap _ (Xser K) c * algebraMap _ (Xser K) g ^ 2 * evod H =
      (1 + ⟨0, 1⟩) ^ 2 * (algebraMap _ (Xser K) n0 + ⟨0, 1⟩ * algebraMap _ (Xser K) n1)) :
    c * g ^ 2 * (PowerSeries.X * oddPart H) = (1 + PowerSeries.X) * n0 + 2 * PowerSeries.X * n1 := by
  have e1 : (⟨0, 1⟩ : Xser K) * algebraMap _ (Xser K) c * algebraMap _ (Xser K) g ^ 2 * evod H =
      (c * g ^ 2) • (⟨0, 1⟩ * evod H) := by
    rw [Algebra.smul_def, map_mul, map_pow]; ring
  have e2 : (1 + ⟨0, 1⟩ : Xser K) ^ 2 * (algebraMap _ (Xser K) n0 + ⟨0, 1⟩ * algebraMap _ (Xser K) n1) =
      algebraMap _ (Xser K) ((1 + PowerSeries.X) * n0 + 2 * PowerSeries.X * n1) +
      (2 * n0 + (1 + PowerSeries.X) * n1) • ⟨0, 1⟩ := by
    rw [Algebra.smul_def]
    simp only [map_add, map_mul, map_one, map_ofNat]
    linear_combination (algebraMap _ (Xser K) n0 + ⟨0, 1⟩ * algebraMap _ (Xser K) n1 +
      2 * algebraMap _ (Xser K) n1) * om_sq (L := K)
  rw [e1, e2] at h
  have h3 := congrArg QuadraticAlgebra.re h
  rw [QuadraticAlgebra.re_smul, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.re_smul,
    show ∀ r : 𝔸, (algebraMap 𝔸 (Xser K) r).re = r from fun _ => rfl] at h3
  simpa using h3

lemma indep_of_sections (𝓕 : Forms) (𝓖 : OddForms) (hκ : 𝓖.κ = 𝓕.κ) {H : 𝔸}
    (h : (1 + 2 * FP K 1) * (2 * 𝓕.G PowerSeries.X (FP K 2) (FP K 0)) ^ 2 * evenPart H =
      2 * 𝓕.X PowerSeries.X (FP K 2) (FP K 0) (FP K 1) (FP K 3))
    (h' : (1 + 2 * FP K 1) * (2 * 𝓕.G PowerSeries.X (FP K 2) (FP K 0)) ^ 2 * (PowerSeries.X * oddPart H) =
      2 * 𝓖.X PowerSeries.X (FP K 2) (FP K 0) (FP K 1) (FP K 3)) :
    DiffIndep fun p : Bool × Od => xpow p.2 (sgn H p.1) := by
  have hd : denS 𝓕 K ≠ 0 := fun h0 => by
    have := denS_const 𝓕 (R := K)
    rw [h0, map_zero] at this
    exact zero_ne_one this
  have h2 : (2 : 𝔸) ≠ 0 := by
    intro h0
    have := congrArg PowerSeries.constantCoeff h0
    rw [map_ofNat, map_zero] at this
    exact two_ne_zero this
  refine pair_transfer (G := sec 𝓕 𝓖 K) ?_ ?_ (sec_indep 𝓕 𝓖 hκ)
  · apply mul_right_cancel₀ hd
    rw [show sec 𝓕 𝓖 K false = PhiS 𝓕 K from rfl, PhiS_spec]
    apply mul_left_cancel₀ h2
    unfold numS denS
    linear_combination -h
  · apply mul_right_cancel₀ hd
    rw [show sec 𝓕 𝓖 K true = PsiS 𝓕 𝓖 K from rfl, PsiS_spec]
    apply mul_left_cancel₀ h2
    unfold numO denS
    linear_combination -h'

/-- **Theorem M2 for `V`** (in closed form): `V(x^k)`, `V(-x^k)`, `k` odd, are differentially independent. -/
theorem V_pow_indep {V : 𝔸} (h : IsClosedV V) : DiffIndep fun p : Bool × Od => xpow p.2 (sgn V p.1) := by
  obtain ⟨hA, hB, hC, hE⟩ := evod_letters (L := K)
  have h1 := congrArg evod h
  rw [map_LV, map_RV, hA, hB, hC, hE, evod_X, LV_split _ _ _ _ _ om_sq, RV_split _ _ _ _ _ _ om_sq] at h1
  have h2 := even_of_closed h1
  have h3 := odd_of_closed h1
  rw [XV_eq, ← GV_eq] at h2
  rw [XVo_eq, ← GV_eq] at h3
  exact indep_of_sections formsV oddV rfl h2 h3

/-- **Theorem M2 for `U`** (in closed form): `U(x^k)`, `U(-x^k)`, `k` odd, are differentially independent. -/
theorem U_pow_indep {U : 𝔸} (h : IsClosedU U) : DiffIndep fun p : Bool × Od => xpow p.2 (sgn U p.1) := by
  obtain ⟨hA, hB, hC, hE⟩ := evod_letters (L := K)
  have h1 := congrArg evod h
  rw [map_LU, map_RU, hA, hB, hC, hE, evod_X, LU_split _ _ _ _ _ om_sq, RU_split _ _ _ _ _ _ om_sq] at h1
  have h2 := even_of_closed h1
  have h3 := odd_of_closed h1
  rw [XU_eq, ← GU_eq] at h2
  rw [XUo_eq, ← GU_eq] at h3
  exact indep_of_sections formsU oddU rfl h2 h3

end

end HT
#print axioms HT.V_pow_indep
#print axioms HT.U_pow_indep
