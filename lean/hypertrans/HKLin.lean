import HTCriterion
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Finsupp.Weight

/-!
# Parity lemma, part 1: the coefficient function of a differential polynomial

For a series `∑ x_j s^j` with indeterminate coefficients, `s^i (d/ds)^i` sends it to `∑ (j)_i x_j s^j`, with
`(j)_i = j (j-1) ... (j-i+1)`. So an integer polynomial `p` in these derivatives becomes the polynomial `G p S`
below in the variables `x_j`, `j ∈ S`. Its coefficients `q p ν` are the numbers `q_c(ν)` of the hand proof.
-/

namespace HK

open Finset

noncomputable section

/-- The linear form `∑_{j ∈ S} (j)_i x_j`. -/
def Lam (S : Finset ℕ) (i : ℕ) : MvPolynomial ℕ ℤ :=
  ∑ j ∈ S, MvPolynomial.C ((j.descFactorial i : ℕ) : ℤ) * MvPolynomial.X j

def G (p : MvPolynomial ℕ ℤ) (S : Finset ℕ) : MvPolynomial ℕ ℤ := MvPolynomial.aeval (Lam S) p

def q (p : MvPolynomial ℕ ℤ) (ν : ℕ →₀ ℕ) : ℤ := (G p ν.support).coeff ν

/-- Divisibility of differences passes through polynomials. -/
lemma dvd_eval₂_sub {A B σ : Type*} [CommRing A] [CommRing B] (φ : A →+* B) {f g : σ → B} {b : B}
    (h : ∀ i, b ∣ f i - g i) (P : MvPolynomial σ A) :
    b ∣ MvPolynomial.eval₂ φ f P - MvPolynomial.eval₂ φ g P := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left]
  congr 1
  funext i
  exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (h i))

/-- Set the variables outside `S` to zero. -/
def kill (S : Finset ℕ) : MvPolynomial ℕ ℤ →ₐ[ℤ] MvPolynomial ℕ ℤ :=
  MvPolynomial.aeval fun j => if j ∈ S then MvPolynomial.X j else 0

lemma coeff_kill (S : Finset ℕ) (p : MvPolynomial ℕ ℤ) (ν : ℕ →₀ ℕ) :
    (kill S p).coeff ν = if ν.support ⊆ S then p.coeff ν else 0 := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p r hp hr =>
    rw [map_add, MvPolynomial.coeff_add, hp, hr, MvPolynomial.coeff_add]
    split_ifs <;> simp
  | monomial u a =>
    have h1 : kill S (MvPolynomial.monomial u a) =
        if u.support ⊆ S then MvPolynomial.monomial u a else 0 := by
      rw [kill, MvPolynomial.aeval_monomial]
      split_ifs with h
      · rw [MvPolynomial.monomial_eq]
        congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        simp only [if_pos (h hj)]
      · obtain ⟨j, hj, hjS⟩ := Finset.not_subset.1 h
        rw [Finsupp.prod, Finset.prod_eq_zero hj, mul_zero]
        rw [if_neg hjS, zero_pow (Finsupp.mem_support_iff.1 hj)]
    rw [h1]
    by_cases hu : u = ν
    · subst hu; split_ifs <;> simp
    · split_ifs <;> simp [MvPolynomial.coeff_monomial, hu]

lemma kill_G {S T : Finset ℕ} (h : S ⊆ T) (p : MvPolynomial ℕ ℤ) : kill S (G p T) = G p S := by
  have : (kill S).comp (MvPolynomial.aeval (Lam T)) = MvPolynomial.aeval (Lam S) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X, Lam, Lam, map_sum,
      ← Finset.sum_subset h]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [map_mul, kill, MvPolynomial.aeval_X, if_pos hj, MvPolynomial.aeval_C]; rfl
    · intro j _ hj
      rw [map_mul, kill, MvPolynomial.aeval_X, if_neg hj, mul_zero]
  exact DFunLike.congr_fun this p

lemma coeff_G (p : MvPolynomial ℕ ℤ) (S : Finset ℕ) (ν : ℕ →₀ ℕ) :
    (G p S).coeff ν = if ν.support ⊆ S then q p ν else 0 := by
  split_ifs with h
  · rw [q, ← kill_G h, coeff_kill, if_pos (Finset.Subset.refl _)]
  · rw [← kill_G (Finset.Subset.refl S), coeff_kill, if_neg h]

/-- Changing the indices inside their classes modulo `M` changes `q` by multiples of `M`. -/
lemma descFactorial_modEq {M : ℤ} {a b : ℕ} (h : M ∣ (a : ℤ) - b) (i : ℕ) :
    M ∣ ((a.descFactorial i : ℕ) : ℤ) - (b.descFactorial i : ℕ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e : ∀ c : ℕ, ((c.descFactorial (i + 1) : ℕ) : ℤ) = ((c : ℤ) - i) * (c.descFactorial i : ℕ) := by
      intro c
      rw [Nat.descFactorial_succ]
      rcases le_or_gt i c with hc | hc
      · push_cast [Nat.cast_sub hc]; ring
      · rw [Nat.descFactorial_of_lt hc]; simp
    rw [e, e]
    have : ((a : ℤ) - i) * (a.descFactorial i : ℕ) - ((b : ℤ) - i) * (b.descFactorial i : ℕ) =
      ((a : ℤ) - b) * (a.descFactorial i : ℕ) +
        ((b : ℤ) - i) * (((a.descFactorial i : ℕ) : ℤ) - (b.descFactorial i : ℕ)) := by ring
    rw [this]
    exact dvd_add (h.mul_right _) (ih.mul_left _)

lemma q_mapDomain {M : ℤ} {σ : ℕ → ℕ} (hσ : Function.Injective σ) (h : ∀ j, M ∣ (σ j : ℤ) - j)
    (p : MvPolynomial ℕ ℤ) (ν : ℕ →₀ ℕ) : M ∣ q p (ν.mapDomain σ) - q p ν := by
  classical
  rw [q, q, Finsupp.mapDomain_support_of_injective hσ,
    ← MvPolynomial.coeff_rename_mapDomain σ hσ (G p ν.support), ← MvPolynomial.coeff_sub]
  revert ν
  intro ν
  refine (MvPolynomial.C_dvd_iff_dvd_coeff M _).1 ?_ _
  have e : MvPolynomial.rename σ (G p ν.support) =
      MvPolynomial.aeval (fun i => MvPolynomial.rename σ (Lam ν.support i)) p := by
    rw [G]
    exact DFunLike.congr_fun (MvPolynomial.comp_aeval (Lam ν.support) (MvPolynomial.rename σ)) p
  rw [e, G, MvPolynomial.aeval_def, MvPolynomial.aeval_def]
  refine dvd_eval₂_sub _ (fun i => ?_) p
  rw [Lam, Lam, Finset.sum_image fun a _ b _ hab => hσ hab, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun j _ => ?_
  rw [map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X, ← sub_mul, ← MvPolynomial.C_sub]
  exact (map_dvd MvPolynomial.C (descFactorial_modEq (h j) i)).mul_right _

lemma totalDegree_Lam (S : Finset ℕ) (i : ℕ) : (Lam S i).totalDegree ≤ 1 := by
  refine MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]

lemma totalDegree_G (p : MvPolynomial ℕ ℤ) (S : Finset ℕ) : (G p S).totalDegree ≤ p.totalDegree := by
  rw [G, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine MvPolynomial.totalDegree_finsetSum_le fun u hu => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : (algebraMap ℤ (MvPolynomial ℕ ℤ) (p.coeff u)).totalDegree = 0 := MvPolynomial.totalDegree_C _
  rw [h1, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (MvPolynomial.le_totalDegree hu)
  refine Finset.sum_le_sum fun i _ => (MvPolynomial.totalDegree_pow _ _).trans ?_
  exact (Nat.mul_le_mul_left _ (totalDegree_Lam S i)).trans (by simp)

lemma degree_le_of_q {p : MvPolynomial ℕ ℤ} {ν : ℕ →₀ ℕ} (h : q p ν ≠ 0) : ν.degree ≤ p.totalDegree :=
  (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 h)).trans (totalDegree_G _ _)

/-- The linear forms are independent: if all `q p ν`, `ν ≠ 0`, vanish then `p` is constant. -/
lemma eq_C_of_q {p : MvPolynomial ℕ ℤ} (h : ∀ ν, ν ≠ 0 → q p ν = 0) : ∃ e : ℤ, p = MvPolynomial.C e := by
  classical
  obtain ⟨K, hK⟩ : ∃ K, ∀ i ∈ p.vars, i < K :=
    ⟨p.vars.sup id + 1, fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)⟩
  have hG : G p (range K) = MvPolynomial.C ((G p (range K)).coeff 0) := by
    ext ν
    rw [MvPolynomial.coeff_C]
    split_ifs with h0
    · rw [← h0]
    · rw [coeff_G]; split_ifs
      · exact h ν (Ne.symm h0)
      · rfl
  let A : Matrix (Fin K) (Fin K) ℚ := fun i j => ((j : ℕ).descFactorial i : ℕ)
  have hdet : IsUnit A.det := by
    rw [Matrix.det_of_upperTriangular]
    · refine isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
      simp only [A, Nat.descFactorial_self]
      exact_mod_cast Nat.factorial_ne_zero _
    · intro i j hij
      simp only [A]
      rw [Nat.descFactorial_of_lt (by exact_mod_cast hij)]; simp
  let x : ℕ → MvPolynomial ℕ ℚ := fun j => if hj : j < K then
    ∑ k : Fin K, MvPolynomial.C (A⁻¹ ⟨j, hj⟩ k) * MvPolynomial.X (k : ℕ) else 0
  have hx : ∀ i < K, MvPolynomial.aeval x (Lam (range K) i) = (MvPolynomial.X i : MvPolynomial ℕ ℚ) := by
    intro i hi
    rw [Lam, map_sum, Finset.sum_range]
    have h2 : ∀ j : Fin K, MvPolynomial.aeval x (MvPolynomial.C (((j : ℕ).descFactorial i : ℕ) : ℤ) *
        MvPolynomial.X (j : ℕ)) = ∑ k : Fin K, MvPolynomial.C (A ⟨i, hi⟩ j * A⁻¹ j k) * MvPolynomial.X (k : ℕ) := by
      intro j
      rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
      simp only [x, j.2, dif_pos, Finset.mul_sum, A, map_mul, ← mul_assoc]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 2
    rw [Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_comm]
    have h3 : ∀ k : Fin K, ∑ j, MvPolynomial.C (A ⟨i, hi⟩ j * A⁻¹ j k) * (MvPolynomial.X (k : ℕ) : MvPolynomial ℕ ℚ)
        = MvPolynomial.C ((1 : Matrix (Fin K) (Fin K) ℚ) ⟨i, hi⟩ k) * MvPolynomial.X (k : ℕ) := by
      intro k
      rw [← Finset.sum_mul, ← map_sum, ← Matrix.mul_nonsing_inv A hdet, Matrix.mul_apply]
    rw [Finset.sum_congr rfl fun k _ => h3 k, Finset.sum_eq_single ⟨i, hi⟩]
    · simp
    · intro k _ hk
      rw [Matrix.one_apply_ne (Ne.symm hk)]; simp
    · intro hk; exact absurd (Finset.mem_univ _) hk
  have key : MvPolynomial.aeval x (G p (range K)) = MvPolynomial.map (Int.castRingHom ℚ) p := by
    rw [G, ← AlgHom.comp_apply, MvPolynomial.comp_aeval, MvPolynomial.aeval_def]
    have : MvPolynomial.map (Int.castRingHom ℚ) p =
        MvPolynomial.eval₂ (algebraMap ℤ (MvPolynomial ℕ ℚ)) MvPolynomial.X p := by
      rw [← MvPolynomial.eval₂_eta (MvPolynomial.map (Int.castRingHom ℚ) p), MvPolynomial.eval₂_map]
      congr 1
    rw [this]
    refine MvPolynomial.eval₂_congr _ _ _ ?_
    intro i u hi hu
    exact hx i (hK i ((MvPolynomial.mem_vars_iff_mem_support i).2 ⟨u, MvPolynomial.mem_support_iff.2 hu, hi⟩))
  refine ⟨(G p (range K)).coeff 0, ?_⟩
  apply MvPolynomial.map_injective _ (RingHom.injective_int (Int.castRingHom ℚ))
  rw [← key, MvPolynomial.map_C]
  conv_lhs => rw [hG, MvPolynomial.aeval_C]
  rfl

/-! ### Sparse index sets -/

/-- `∑ j ν_j`. -/
def wt : (ℕ →₀ ℕ) →+ ℕ := Finsupp.weight (fun j : ℕ => j)

lemma wt_apply (ν : ℕ →₀ ℕ) : wt ν = ∑ j ∈ ν.support, ν j * j := by
  rw [wt, Finsupp.weight_apply]; rfl

lemma wt_single (j e : ℕ) : wt (Finsupp.single j e) = e * j := by
  rw [wt, Finsupp.weight_single]; rfl

lemma wt_mono {μ ν : ℕ →₀ ℕ} (h : μ ≤ ν) : wt μ ≤ wt ν := by
  rw [← tsub_add_cancel_of_le h, map_add]; omega

lemma gap_step {μ ν : ℕ →₀ ℕ} {m B D : ℕ} (hgt : ∀ j, m < j → μ j = ν j) (hm : μ m < ν m)
    (hB : ∀ j ∈ μ.support, j < m → j ≤ B) (hD : μ.degree ≤ D) : wt μ + m ≤ wt ν + D * B := by
  classical
  have h1 : μ.filter (fun j => ¬ j < m) + Finsupp.single m 1 ≤ ν := by
    intro j
    rw [Finsupp.add_apply, Finsupp.filter_apply, Finsupp.single_apply]
    rcases lt_trichotomy j m with h | h | h
    · rw [if_neg (not_not.2 h), if_neg (by omega)]; omega
    · subst h; simp; omega
    · rw [if_pos (by omega), if_neg (by omega), hgt j h]; omega
  have h2 := wt_mono h1
  rw [map_add, wt_single, one_mul] at h2
  have h3 : wt (μ.filter (fun j => j < m)) ≤ D * B := by
    rw [wt_apply]
    calc _ ≤ ∑ j ∈ (μ.filter (fun j => j < m)).support, (μ.filter (fun j => j < m)) j * B := by
          refine Finset.sum_le_sum fun j hj => Nat.mul_le_mul_left _ ?_
          rw [Finsupp.support_filter, Finset.mem_filter] at hj
          exact hB j hj.1 hj.2
      _ = (μ.filter (fun j => j < m)).degree * B := by rw [← Finset.sum_mul]; rfl
      _ ≤ D * B := by
          refine Nat.mul_le_mul_right _ (le_trans (Finsupp.degree_mono ?_) hD)
          intro j; rw [Finsupp.filter_apply]; split_ifs <;> omega
  have h4 := congrArg wt (Finsupp.filter_add_filter_not μ (fun j => j < m))
  rw [map_add] at h4
  omega

/-- Two multisets of size at most `D` in a sparse set, with nearly equal sums, one of them made of large
elements: they are equal or the other one is larger. -/
lemma sparse_unique {O : Set ℕ} {C D R : ℕ} (hCR : C ≤ R)
    (hR : ∀ n ∈ O, R < n → ∀ m ∈ O, m < n → (D + C + 1) * (m + 1) < n)
    {μ ν : ℕ →₀ ℕ} (hμ : ∀ j ∈ μ.support, j ∈ O ∧ R < j) (hν : ∀ j ∈ ν.support, j ∈ O)
    (hμD : μ.degree ≤ D) (hνD : ν.degree ≤ D) {c c' : ℕ} (hc : c ≤ C) (hc' : c' ≤ C)
    (h : c + wt ν = c' + wt μ) (hne : ν ≠ μ) : μ.degree < ν.degree := by
  classical
  set W := (ν.support ∪ μ.support).filter fun j => ν j ≠ μ j with hW
  have hWn : W.Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    refine hne (Finsupp.ext fun j => ?_)
    by_contra hj
    have : j ∈ W := by
      rw [hW, Finset.mem_filter, Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
      exact ⟨by omega, hj⟩
    rw [hcon] at this; simp at this
  obtain ⟨m, hmW, hmax⟩ := W.exists_max_image id hWn
  have hgt : ∀ j, m < j → ν j = μ j := by
    intro j hj
    by_contra hcon
    have : j ∈ W := by
      rw [hW, Finset.mem_filter, Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
      exact ⟨by omega, hcon⟩
    have := hmax j this
    simp only [id] at this; omega
  rw [hW, Finset.mem_filter, Finset.mem_union] at hmW
  obtain ⟨hmU, hmne⟩ := hmW
  have hmO : m ∈ O := hmU.elim (hν m) fun h => (hμ m h).1
  rcases le_or_gt m R with hmR | hmR
  · have h0 : ∀ j ≤ R, μ j = 0 := fun j hj => by
      by_contra hcon
      have := (hμ j (Finsupp.mem_support_iff.2 hcon)).2; omega
    have hle : μ ≤ ν := by
      intro j
      rcases le_or_gt j m with hj | hj
      · rw [h0 j (hj.trans hmR)]; exact Nat.zero_le _
      · rw [hgt j hj]
    rw [← tsub_add_cancel_of_le hle, map_add]
    have : (ν - μ).degree ≠ 0 := by
      rw [Ne, Finsupp.degree_eq_zero_iff]
      intro h0
      exact hne (le_antisymm (tsub_eq_zero_iff_le.1 h0) hle)
    omega
  · exfalso
    have hB : ∀ ρ : ℕ →₀ ℕ, (∀ j ∈ ρ.support, j ∈ O) → ∀ j ∈ ρ.support, j < m → j ≤ (m - 1) / (D + C + 1) - 1 := by
      intro ρ hρ j hj hjm
      have h1 := hR m hmO hmR j (hρ j hj) hjm
      have : j + 1 ≤ (m - 1) / (D + C + 1) := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        have : (j + 1) * (D + C + 1) = (D + C + 1) * (j + 1) := mul_comm _ _
        omega
      omega
    have hfin : D * ((m - 1) / (D + C + 1) - 1) + C < m := by
      set b := (m - 1) / (D + C + 1) with hb
      have hb1 : b * (D + C + 1) ≤ m - 1 := Nat.div_mul_le_self _ _
      rcases Nat.eq_zero_or_pos b with h0 | h0
      · rw [h0]; simp; omega
      · obtain ⟨b', hb'⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        rw [hb'] at hb1 ⊢
        rw [Nat.add_sub_cancel]
        have : (b' + 1) * (D + C + 1) = D * b' + D + C * b' + C + b' + 1 := by ring
        omega
    rcases lt_or_gt_of_ne hmne with hlt | hlt
    · have := gap_step hgt hlt (hB ν hν) hνD
      omega
    · have := gap_step (fun j hj => (hgt j hj).symm) hlt (hB μ fun j hj => (hμ j hj).1) hμD
      omega

end

end HK
