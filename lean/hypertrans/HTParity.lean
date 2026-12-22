import HTNil
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Lemma 2.1(b): if the even part of `H(x)` (as a series in `q = x²`) is hypertranscendental, so is `H`

The proof is the usual one: the set of series algebraic over a finitely generated `K[x]`-algebra closed under
derivation up to algebraicity is closed under derivation; it has finite transcendence degree.
-/

namespace HT

open Polynomial

noncomputable section

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [CharZero K]

local notation "𝔸" => PowerSeries K

/-- The series algebraic over `K[x][s]`. -/
def Cl (s : Set 𝔸) (y : 𝔸) : Prop := IsAlgebraic (Algebra.adjoin K[X] s) y

lemma Cl.add {s : Set 𝔸} {y z : 𝔸} (h : Cl s y) (h' : Cl s z) : Cl s (y + z) := IsAlgebraic.add h h'
lemma Cl.mul {s : Set 𝔸} {y z : 𝔸} (h : Cl s y) (h' : Cl s z) : Cl s (y * z) := IsAlgebraic.mul h h'

lemma Cl.of_adjoin {s : Set 𝔸} {y : 𝔸} (h : y ∈ Algebra.adjoin K[X] s) : Cl s y :=
  isAlgebraic_algebraMap (A := PowerSeries K) (⟨y, h⟩ : Algebra.adjoin K[X] s)

lemma Cl.of_mem {s : Set 𝔸} {y : 𝔸} (h : y ∈ s) : Cl s y := .of_adjoin (Algebra.subset_adjoin h)

lemma Cl.poly (s : Set 𝔸) (p : K[X]) : Cl s (p : 𝔸) := .of_adjoin (Subalgebra.algebraMap_mem _ p)

lemma Cl.mono {s t : Set 𝔸} (h : s ⊆ t) {y : 𝔸} (hy : Cl s y) : Cl t y :=
  IsAlgebraic.ringHom_of_comp_eq (Subalgebra.inclusion (Algebra.adjoin_mono h)).toRingHom (RingHom.id 𝔸)
    hy (Subalgebra.inclusion_injective _) rfl

lemma Cl.sum {s : Set 𝔸} {ι : Type*} (t : Finset ι) (f : ι → 𝔸) (h : ∀ i ∈ t, Cl s (f i)) :
    Cl s (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Cl.poly s 0
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma Cl.pow {s : Set 𝔸} {y : 𝔸} (h : Cl s y) (n : ℕ) : Cl s (y ^ n) := IsAlgebraic.pow h n

/-- Closure under derivation on the algebra itself. -/
lemma Cl.dq_adjoin {s : Set 𝔸} (hs : ∀ x ∈ s, Cl s (dq x)) {y : 𝔸} (hy : y ∈ Algebra.adjoin K[X] s) :
    Cl s (dq y) := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap p =>
    have : dq (algebraMap K[X] 𝔸 p) = ((derivative p : K[X]) : 𝔸) := by
      rw [PowerSeries.algebraMap_apply', Algebra.algebraMap_self, PowerSeries.map_id]
      exact PowerSeries.derivative_coe _
    rw [this]; exact Cl.poly s _
  | add x y _ _ h h' => rw [dq, map_add]; exact h.add h'
  | mul x y hx hy h h' =>
    rw [dq, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact ((Cl.of_adjoin hx).mul h').add ((Cl.of_adjoin hy).mul h)

/-- Closure under derivation. -/
lemma Cl.dq {s : Set 𝔸} (hs : ∀ x ∈ s, Cl s (dq x)) {y : 𝔸} (hy : Cl s y) : Cl s (HT.dq y) := by
  classical
  -- a relation of minimal degree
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
  have key : ∀ q : (Algebra.adjoin K[X] s)[X], ∃ w, Cl s w ∧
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
      refine ⟨HT.dq (a : PowerSeries K) * y ^ n, (Cl.dq_adjoin hs a.2).mul (hy.pow n), ?_⟩
      rw [aeval_monomial, derivative_monomial, aeval_monomial, map_mul, map_natCast]
      change HT.dq ((a : PowerSeries K) * y ^ n) = _ + (a : PowerSeries K) * n * _ * _
      rw [HT.dq, Derivation.leibniz, Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul]
      ring
  obtain ⟨w, hw, h⟩ := key p
  rw [h2, HT.dq, map_zero] at h
  have hq : Cl s (aeval y (derivative p)) := by
    rw [aeval_eq_sum_range]
    exact Cl.sum _ _ fun i _ => (Cl.of_adjoin (derivative p |>.coeff i).2).mul (hy.pow i)
  refine IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hz) hq ?_
  have h4 : aeval y (derivative p) * HT.dq y = ((-1 : K[X]) : PowerSeries K) * w := by
    push_cast
    linear_combination -h
  rw [h4]
  exact (Cl.poly s _).mul hw

lemma Cl.dq_iter {s : Set 𝔸} (hs : ∀ x ∈ s, Cl s (HT.dq x)) {y : 𝔸} (hy : Cl s y) (j : ℕ) :
    Cl s (HT.dq^[j] y) := by
  induction j with
  | zero => exact hy
  | succ j ih => rw [Function.iterate_succ_apply']; exact Cl.dq hs ih

lemma ht_iff (f : 𝔸) : Hypertranscendental f ↔ AlgebraicIndependent K[X] (fun j => HT.dq^[j] f) := by
  have e : ∀ P : MvPolynomial ℕ K[X], MvPolynomial.aeval (fun j => HT.dq^[j] f) P = evalADE f P := by
    intro P
    rw [MvPolynomial.aeval_def, evalADE]
    congr 1
  rw [algebraicIndependent_iff]
  constructor
  · intro h P hP
    by_contra h0
    exact h P h0 (by rw [← e, hP])
  · intro h P h0 hP
    exact h0 (h P (by rw [e, hP]))

/-- 𝔸 finite differentially stable set generating `f`, when `f` satisfies an equation. -/
lemma exists_finite_closed {f : 𝔸} (h : ¬ Hypertranscendental f) :
    ∃ s : Set 𝔸, s.Finite ∧ (∀ x ∈ s, Cl s (HT.dq x)) ∧ Cl s f := by
  classical
  have hex : ∃ n, Cl ((fun j => HT.dq^[j] f) '' Set.Iio n) (HT.dq^[n] f) := by
    by_contra hcon
    push Not at hcon
    rw [ht_iff] at h
    apply h
    have h1 : ∀ n, AlgebraicIndepOn K[X] (fun j => HT.dq^[j] f) (Set.Iio n) := by
      intro n
      induction n with
      | zero =>
        have : IsEmpty (Set.Iio (0 : ℕ)) := ⟨fun x => by have := x.2; simp at this⟩
        refine algebraicIndependent_empty_type_iff.mpr fun p q hpq => ?_
        rw [PowerSeries.algebraMap_apply', PowerSeries.algebraMap_apply', Algebra.algebraMap_self,
          PowerSeries.map_id] at hpq
        exact Polynomial.coe_injective K hpq
      | succ n ih =>
        have h2 := ih.insert (i := n) (hcon n)
        convert h2 using 2
        all_goals (ext m; simp)
    refine algebraicIndependent_of_finite_type fun t ht => ?_
    obtain ⟨N, hN⟩ := ht.bddAbove
    exact (h1 (N + 1)).mono fun m hm => Nat.lt_succ_of_le (hN hm)
  have hn := Nat.find_spec hex
  set n := Nat.find hex
  refine ⟨(fun j => HT.dq^[j] f) '' Set.Iio n, (Set.finite_Iio n).image _, ?_, ?_⟩
  · rintro _ ⟨j, hj, rfl⟩
    beta_reduce
    rw [← Function.iterate_succ_apply' HT.dq j f]
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hj) with h1 | h1
    · exact Cl.of_mem ⟨_, h1, rfl⟩
    · rw [h1]; exact hn
  · rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0] at hn ⊢; exact hn
    · exact Cl.of_mem ⟨0, h0, rfl⟩

/-- Finite transcendence degree. -/
lemma not_indep {s : Set 𝔸} (hs : s.Finite) {g : ℕ → 𝔸} (hg : ∀ j, Cl s (g j)) :
    ¬ AlgebraicIndependent K[X] g := by
  intro h
  have hf : FaithfulSMul K[X] 𝔸 := (faithfulSMul_iff_algebraMap_injective _ _).2 fun p q hpq => by
    rw [PowerSeries.algebraMap_apply', PowerSeries.algebraMap_apply', Algebra.algebraMap_self,
      PowerSeries.map_id] at hpq
    exact Polynomial.coe_injective K hpq
  let M := AlgebraicIndependent.matroid K[X] 𝔸
  have h1 : M.Indep (Set.range g) := AlgebraicIndependent.matroid_indep_iff.2 h.to_subtype_range
  have h2 : Set.range g ⊆ M.closure s := by
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨j, rfl⟩
    exact hg j
  have h3 := h1.encard_le_eRk_of_subset h2
  rw [Matroid.eRk_closure_eq] at h3
  have h4 := h3.trans (M.eRk_le_encard s)
  exact Set.infinite_range_of_injective h.injective
    (Set.finite_of_encard_le_coe (k := hs.toFinset.card) (by
      rw [← Set.encard_coe_eq_coe_finsetCard, hs.coe_toFinset]; exact h4))

/-- `H(-x)`. -/
def neg (f : 𝔸) : 𝔸 := PowerSeries.rescale (-1 : K) f

lemma coeff_neg' (f : 𝔸) (n : ℕ) : PowerSeries.coeff n (neg f) = (-1) ^ n * PowerSeries.coeff n f :=
  PowerSeries.coeff_rescale _ _ _

lemma dq_neg (f : 𝔸) : HT.dq (neg f) = -neg (HT.dq f) := by
  ext n
  rw [map_neg, coeff_neg', PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, coeff_neg']
  ring

lemma neg_adjoin {s : Set 𝔸} {y : 𝔸} (hy : y ∈ Algebra.adjoin K[X] s) :
    neg y ∈ Algebra.adjoin K[X] (neg '' s) := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
  | algebraMap p =>
    have : neg (algebraMap K[X] 𝔸 p) = algebraMap K[X] 𝔸 (p.comp (C (-1) * X)) := by
      ext n
      rw [coeff_neg', PowerSeries.algebraMap_apply', PowerSeries.algebraMap_apply', Algebra.algebraMap_self,
        PowerSeries.map_id, id_eq, id_eq, Polynomial.coeff_coe, Polynomial.coeff_coe,
        comp_C_mul_X_coeff, mul_comm]
    rw [this]; exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ h h' => rw [neg, map_add]; exact add_mem h h'
  | mul x y _ _ h h' => rw [neg, map_mul]; exact mul_mem h h'

lemma Cl.neg' {s : Set 𝔸} {y : 𝔸} (h : Cl s y) : Cl (neg '' s) (neg y) := by
  let φ : Algebra.adjoin K[X] s →+* Algebra.adjoin K[X] (neg '' s) :=
    ((PowerSeries.rescale (-1 : K)).comp (algebraMap (Algebra.adjoin K[X] s) 𝔸)).codRestrict
      (Algebra.adjoin K[X] (neg '' s)) fun x => neg_adjoin x.2
  refine IsAlgebraic.ringHom_of_comp_eq φ (PowerSeries.rescale (-1 : K)) h ?_ rfl
  intro a b hab
  have h1 : neg (a : 𝔸) = neg (b : 𝔸) := congrArg Subtype.val hab
  apply Subtype.ext
  ext n
  have h2 := congrArg (PowerSeries.coeff n) h1
  rw [coeff_neg', coeff_neg'] at h2
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) h2

lemma dq_dbl (f : 𝔸) : HT.dq (dbl f) = PowerSeries.C 2 * PowerSeries.X * dbl (HT.dq f) := by
  ext n
  rw [PowerSeries.coeff_derivative, mul_assoc, PowerSeries.coeff_C_mul]
  rcases n with _ | n
  · simp [dbl]
  · rw [PowerSeries.coeff_succ_X_mul]
    simp only [dbl, PowerSeries.coeff_mk]
    by_cases h : n % 2 = 0
    · rw [if_pos (by omega), if_pos h, PowerSeries.coeff_derivative,
        show (n + 1 + 1) / 2 = n / 2 + 1 by omega]
      have : ((n + 1 : ℕ) : K) + 1 = 2 * (((n / 2 : ℕ) : K) + 1) := by
        have h2 : n + 1 + 1 = 2 * (n / 2 + 1) := by omega
        exact_mod_cast congrArg (Nat.cast (R := K)) h2
      rw [this]; ring
    · rw [if_neg (by omega), if_neg h]; simp

lemma evod_poly (p : K[X]) : evod (p : 𝔸) = ⟨(contract 2 p : K[X]), (contract 2 p.divX : K[X])⟩ := by
  ext n
  · rw [evod_re, evenPart, PowerSeries.coeff_mk, Polynomial.coeff_coe, Polynomial.coeff_coe,
      coeff_contract two_ne_zero, mul_comm]
  · rw [evod_im, oddPart, PowerSeries.coeff_mk, Polynomial.coeff_coe, Polynomial.coeff_coe,
      coeff_contract two_ne_zero, coeff_divX, mul_comm]

/-- **Lemma 2.1(b).** -/
theorem Hypertranscendental.of_evenPart {H : PowerSeries K} (h : Hypertranscendental (evenPart H)) :
    Hypertranscendental H := by
  classical
  by_contra hcon
  obtain ⟨s, hs, hsd, hsH⟩ := exists_finite_closed hcon
  set t := s ∪ neg '' s with ht
  have htf : t.Finite := hs.union (hs.image _)
  have hm1 : ∀ {y : 𝔸}, Cl t y → Cl t (-y) := fun {y} hy => by
    have := (Cl.poly t (-1 : K[X])).mul hy
    rwa [Polynomial.coe_neg, Polynomial.coe_one, neg_one_mul] at this
  have htd : ∀ x ∈ t, Cl t (HT.dq x) := by
    rintro x (hx | ⟨x, hx, rfl⟩)
    · exact (hsd x hx).mono Set.subset_union_left
    · rw [dq_neg]
      exact hm1 ((hsd x hx).neg'.mono Set.subset_union_right)
  set e := evenPart H with he
  have h0 : Cl t (dbl e) := by
    have h1 := (hsH.mono (t := t) Set.subset_union_left).add (hsH.neg'.mono (t := t) Set.subset_union_right)
    have h2 := (Cl.poly t (C (2⁻¹ : K))).mul h1
    convert h2 using 1
    ext n
    rw [Polynomial.coe_C, PowerSeries.coeff_C_mul, map_add, coeff_neg', dbl, PowerSeries.coeff_mk, he,
      evenPart, PowerSeries.coeff_mk]
    by_cases hn : n % 2 = 0
    · rw [if_pos hn, show 2 * (n / 2) = n by omega, (Nat.even_iff.2 hn).neg_one_pow]
      field_simp; ring
    · rw [if_neg hn, (Nat.odd_iff.2 (by omega)).neg_one_pow]; ring
  have hg : ∀ j, Cl t (dbl (HT.dq^[j] e)) := by
    intro j
    induction j with
    | zero => exact h0
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have h1 := Cl.dq htd ih
      rw [dq_dbl] at h1
      have h2 : Cl t (PowerSeries.C 2 * PowerSeries.X) := by
        have := Cl.poly t (C (2 : K) * X)
        rwa [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X] at this
      refine IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero ?_ PowerSeries.X_ne_zero)) h2 h1
      intro h3
      have := congrArg PowerSeries.constantCoeff h3
      rw [PowerSeries.constantCoeff_C, map_zero] at this
      exact two_ne_zero this
  have h1 := not_indep htf hg
  rw [algebraicIndependent_iff] at h1
  push Not at h1
  obtain ⟨P, hP, hP0⟩ := h1
  -- the even and the odd part of the relation
  have hsplit : ∀ F : K[X] → K[X], F 0 = 0 →
      evalADE e (∑ u ∈ P.support, MvPolynomial.monomial u (F (P.coeff u))) =
        ∑ u ∈ P.support, (F (P.coeff u) : 𝔸) * ∏ i ∈ u.support, (HT.dq^[i] e) ^ u i := by
    intro F _
    rw [evalADE, MvPolynomial.eval₂_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [MvPolynomial.eval₂_monomial]; rfl
  have hev := congrArg evod hP
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, map_sum, map_zero] at hev
  have hterm : ∀ u, evod (algebraMap K[X] 𝔸 (P.coeff u) * ∏ i ∈ u.support, dbl (HT.dq^[i] e) ^ u i) =
      ⟨(contract 2 (P.coeff u) : K[X]) * ∏ i ∈ u.support, (HT.dq^[i] e) ^ u i,
        (contract 2 (P.coeff u).divX : K[X]) * ∏ i ∈ u.support, (HT.dq^[i] e) ^ u i⟩ := by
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
      ∑ u ∈ P.support, (F (P.coeff u) : 𝔸) * ∏ i ∈ u.support, (HT.dq^[i] e) ^ u i = 0 →
      ∀ u, F (P.coeff u) = 0 := by
    intro F hF hsum u
    by_contra hne
    refine h _ ?_ ((hsplit F hF).trans hsum)
    intro h3
    have h4 := congrArg (MvPolynomial.coeff u) h3
    rw [MvPolynomial.coeff_sum] at h4
    simp only [MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero, Finset.sum_ite_eq'] at h4
    split_ifs at h4 with h5
    · exact hne h4
    · rw [MvPolynomial.notMem_support_iff.1 h5, hF] at hne
      exact hne rfl
  have hE := hz (contract 2) (by ext n; simp [coeff_contract]) hre
  have hO := hz (fun p => contract 2 p.divX) (by ext n; simp [coeff_contract]) him
  apply hP0
  ext u n
  rw [MvPolynomial.coeff_zero, Polynomial.coeff_zero]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have := congrArg (Polynomial.coeff · m) (hE u)
    simpa [coeff_contract, mul_comm] using this
  · have := congrArg (Polynomial.coeff · m) (hO u)
    simpa [coeff_contract, mul_comm] using this

end

end HT

#print axioms HT.Hypertranscendental.of_evenPart
