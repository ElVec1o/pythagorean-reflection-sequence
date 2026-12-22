import HTUN5
import HTIndep

/-!
# HTUN11: closure calculus for the independence part

* `Cl.trans`: transitivity of algebraic closure over `K[X]` (matroid closure).
* `Cl.dq2`: two-set form of `Cl.dq`: if `s ⊆ t`, `dq` maps `s` into `Cl t`, then `y ∈ Cl s` gives `dq y ∈ Cl t`.
* `not_indep_card`: exchange bound.
* `diffIndep_iff`: `DiffIndep f` is algebraic independence of all `dq^[n] (f i)` over `K[X]`.
* `indep_of_prefix`: a sequence none of whose members is in the closure of the earlier ones is independent.
-/

namespace HT.UN

open Polynomial

noncomputable section

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [CharZero K]

local notation "𝔸" => PowerSeries K

theorem Cl.trans {s t : Set 𝔸} (h : ∀ x ∈ s, HT.Cl t x) {y : 𝔸} (hy : HT.Cl s y) : HT.Cl t y := by
  have hf : FaithfulSMul K[X] 𝔸 := (faithfulSMul_iff_algebraMap_injective _ _).2 fun p q hpq => by
    rw [PowerSeries.algebraMap_apply', PowerSeries.algebraMap_apply', Algebra.algebraMap_self,
      PowerSeries.map_id] at hpq
    exact Polynomial.coe_injective K hpq
  have e : ∀ u : Set 𝔸, ∀ z, z ∈ (AlgebraicIndependent.matroid K[X] 𝔸).closure u ↔ HT.Cl u z := by
    intro u z
    rw [AlgebraicIndependent.matroid_closure_eq]
    exact Iff.rfl
  have hsub : s ⊆ (AlgebraicIndependent.matroid K[X] 𝔸).closure t := fun x hx => (e t x).2 (h x hx)
  have h2 := Matroid.closure_subset_closure_of_subset_closure hsub
  exact (e t y).1 (h2 ((e s y).2 hy))

lemma Cl.dq_adjoin2 {s t : Set 𝔸} (hst : s ⊆ t) (hs : ∀ x ∈ s, HT.Cl t (HT.dq x)) {y : 𝔸}
    (hy : y ∈ Algebra.adjoin K[X] s) : HT.Cl t (HT.dq y) := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap p =>
    have : HT.dq (algebraMap K[X] 𝔸 p) = ((derivative p : K[X]) : 𝔸) := by
      rw [PowerSeries.algebraMap_apply', Algebra.algebraMap_self, PowerSeries.map_id]
      exact PowerSeries.derivative_coe _
    rw [this]; exact HT.Cl.poly t _
  | add x y _ _ h h' => rw [HT.dq, map_add]; exact h.add h'
  | mul x y hx hy h h' =>
    rw [HT.dq, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact ((HT.Cl.mono hst (HT.Cl.of_adjoin hx)).mul h').add
      ((HT.Cl.mono hst (HT.Cl.of_adjoin hy)).mul h)

/-- Two-set form of `HT.Cl.dq`. -/
lemma Cl.dq2 {s t : Set 𝔸} (hst : s ⊆ t) (hs : ∀ x ∈ s, HT.Cl t (HT.dq x)) {y : 𝔸}
    (hy : HT.Cl s y) : HT.Cl t (HT.dq y) := by
  classical
  have hex : ∃ n, ∃ p : (Algebra.adjoin K[X] s)[X], p ≠ 0 ∧ aeval y p = 0 ∧ p.natDegree = n := by
    obtain ⟨p, h1, h2⟩ := hy
    exact ⟨_, p, h1, h2, rfl⟩
  obtain ⟨p, h1, h2, h3⟩ := Nat.find_spec hex
  have hmin : ∀ q : (Algebra.adjoin K[X] s)[X], q ≠ 0 → aeval y q = 0 → p.natDegree ≤ q.natDegree :=
    fun q hq hq' => h3 ▸ Nat.find_min' hex ⟨q, hq, hq', rfl⟩
  have hdeg : p.natDegree ≠ 0 := by
    intro h0
    rw [eq_C_of_natDegree_eq_zero h0] at h1 h2
    rw [aeval_C] at h2
    apply h1
    rw [show p.coeff 0 = 0 from Subtype.ext h2, C_0]
  have hc : CharZero (Algebra.adjoin K[X] s) := by
    refine ⟨fun a b h => ?_⟩
    have h' := congrArg (algebraMap (Algebra.adjoin K[X] s) (PowerSeries K)) h
    rw [map_natCast, map_natCast] at h'
    have h2 := congrArg PowerSeries.constantCoeff h'
    rw [map_natCast, map_natCast] at h2
    exact Nat.cast_injective h2
  have hz : aeval y (derivative p) ≠ 0 := by
    intro h
    have hne : derivative p ≠ 0 := fun h0 => hdeg (natDegree_eq_zero_of_derivative_eq_zero h0)
    have := hmin _ hne h
    have := natDegree_derivative_lt hdeg
    omega
  have hyt : HT.Cl t y := HT.Cl.mono hst hy
  have key : ∀ q : (Algebra.adjoin K[X] s)[X], ∃ w, HT.Cl t w ∧
      HT.dq (aeval y q) = w + aeval y (derivative q) * HT.dq y := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q r hq hr =>
      obtain ⟨w, hw, h⟩ := hq
      obtain ⟨w', hw', h'⟩ := hr
      refine ⟨w + w', hw.add hw', ?_⟩
      rw [map_add, HT.dq, map_add]
      change HT.dq _ + HT.dq _ = _
      rw [h, h', map_add, map_add]; ring
    | monomial n a =>
      refine ⟨HT.dq (a : PowerSeries K) * y ^ n, (Cl.dq_adjoin2 hst hs a.2).mul (hyt.pow n), ?_⟩
      rw [aeval_monomial, derivative_monomial, aeval_monomial, map_mul, map_natCast]
      change HT.dq ((a : PowerSeries K) * y ^ n) = _ + (a : PowerSeries K) * n * _ * _
      rw [HT.dq, Derivation.leibniz, Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul]
      ring
  obtain ⟨w, hw, h⟩ := key p
  rw [h2, HT.dq, map_zero] at h
  have hq : HT.Cl t (aeval y (derivative p)) := by
    rw [aeval_eq_sum_range]
    exact HT.Cl.sum _ _ fun i _ =>
      (HT.Cl.mono hst (HT.Cl.of_adjoin (derivative p |>.coeff i).2)).mul (hyt.pow i)
  refine IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hz) hq ?_
  have h4 : aeval y (derivative p) * HT.dq y = ((-1 : K[X]) : PowerSeries K) * w := by
    push_cast
    linear_combination -h
  rw [h4]
  exact (HT.Cl.poly t _).mul hw

/-- Exchange bound: more independent elements than the size of a spanning family is impossible. -/
theorem not_indep_card {J : Type} [Fintype J] (φ : J → 𝔸) {ι : Type*} [Fintype ι] {g : ι → 𝔸}
    (hg : ∀ i, HT.Cl (Set.range φ) (g i)) (hc : Fintype.card J < Fintype.card ι) :
    ¬ AlgebraicIndependent K[X] g := by
  intro h
  have hf : FaithfulSMul K[X] 𝔸 := (faithfulSMul_iff_algebraMap_injective _ _).2 fun p q hpq => by
    rw [PowerSeries.algebraMap_apply', PowerSeries.algebraMap_apply', Algebra.algebraMap_self,
      PowerSeries.map_id] at hpq
    exact Polynomial.coe_injective K hpq
  let M := AlgebraicIndependent.matroid K[X] 𝔸
  have h1 : M.Indep (Set.range g) := AlgebraicIndependent.matroid_indep_iff.2 h.to_subtype_range
  have h2 : Set.range g ⊆ M.closure (Set.range φ) := by
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨j, rfl⟩
    exact hg j
  have h3 := h1.encard_le_eRk_of_subset h2
  rw [Matroid.eRk_closure_eq] at h3
  have h4 := h3.trans (M.eRk_le_encard (Set.range φ))
  have h5 : (Set.range g).encard = Fintype.card ι := by
    rw [← Set.image_univ, h.injective.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card]
  have h6 : (Set.range φ).encard ≤ Fintype.card J := by
    rw [← Set.image_univ]
    refine (Set.encard_image_le _ _).trans ?_
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]
  have := h5 ▸ h4.trans h6
  exact absurd (by exact_mod_cast this) (not_le.2 hc)

theorem diffIndep_iff {ι : Type*} (f : ι → 𝔸) :
    HT.DiffIndep f ↔ AlgebraicIndependent K[X] (fun p : ι × ℕ => HT.dq^[p.2] (f p.1)) := by
  have e : ∀ P : MvPolynomial (ι × ℕ) K[X],
      MvPolynomial.aeval (fun p : ι × ℕ => HT.dq^[p.2] (f p.1)) P = HT.evalADEs f P := by
    intro P
    rw [MvPolynomial.aeval_def, HT.evalADEs]
    congr 1
  rw [algebraicIndependent_iff]
  unfold HT.DiffIndep
  constructor
  · intro h P hP
    by_contra h0
    exact h P h0 (by rw [← e, hP])
  · intro h P h0 hP
    exact h0 (h P (by rw [e, hP]))

/-- A sequence none of whose members is algebraic over the earlier ones is independent. -/
theorem indep_of_prefix (x : ℕ → 𝔸) (h : ∀ k, ¬ HT.Cl (x '' Set.Iio k) (x k)) :
    AlgebraicIndependent K[X] x := by
  have h1 : ∀ n, AlgebraicIndepOn K[X] x (Set.Iio n) := by
    intro n
    induction n with
    | zero =>
      have : IsEmpty (Set.Iio (0 : ℕ)) := ⟨fun x => by have := x.2; simp at this⟩
      refine algebraicIndependent_empty_type_iff.mpr fun p q hpq => ?_
      rw [PowerSeries.algebraMap_apply', PowerSeries.algebraMap_apply', Algebra.algebraMap_self,
        PowerSeries.map_id] at hpq
      exact Polynomial.coe_injective K hpq
    | succ n ih =>
      have h2 := ih.insert (i := n) (h n)
      convert h2 using 2
      all_goals (ext m; simp)
  refine algebraicIndependent_of_finite_type fun t ht => ?_
  obtain ⟨N, hN⟩ := ht.bddAbove
  exact (h1 (N + 1)).mono fun m hm => Nat.lt_succ_of_le (hN hm)

end

end HT.UN

#print axioms HT.UN.Cl.trans
#print axioms HT.UN.Cl.dq2
#print axioms HT.UN.not_indep_card
#print axioms HT.UN.diffIndep_iff
#print axioms HT.UN.indep_of_prefix
