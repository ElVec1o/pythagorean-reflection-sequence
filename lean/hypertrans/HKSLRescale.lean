import HTParity

/-!
# Rescaling the variable keeps hypertranscendence
-/

namespace HS

open HT Polynomial

noncomputable section

variable {K : Type} [Field K] [CharZero K]

local notation "𝔸" => PowerSeries K

/-- `f (c z)`. -/
def rs (c : K) (f : 𝔸) : 𝔸 := PowerSeries.rescale c f

lemma coeff_rs (c : K) (f : 𝔸) (n : ℕ) : PowerSeries.coeff n (rs c f) = c ^ n * PowerSeries.coeff n f :=
  PowerSeries.coeff_rescale _ _ _

lemma dq_rs (c : K) (f : 𝔸) : HT.dq (rs c f) = ((C c : K[X]) : 𝔸) * rs c (HT.dq f) := by
  ext n
  rw [Polynomial.coe_C, PowerSeries.coeff_C_mul, coeff_rs, HT.dq, HT.dq, PowerSeries.coeff_derivative,
    PowerSeries.coeff_derivative, coeff_rs]
  ring

lemma rs_adjoin (c : K) {s : Set 𝔸} {y : 𝔸} (hy : y ∈ Algebra.adjoin K[X] s) :
    rs c y ∈ Algebra.adjoin K[X] (rs c '' s) := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
  | algebraMap p =>
    have : rs c (algebraMap K[X] 𝔸 p) = algebraMap K[X] 𝔸 (p.comp (C c * X)) := by
      ext n
      rw [coeff_rs, PowerSeries.algebraMap_apply', PowerSeries.algebraMap_apply', Algebra.algebraMap_self,
        PowerSeries.map_id]
      change _ * PowerSeries.coeff n (p : 𝔸) = PowerSeries.coeff n ((p.comp (C c * X) : K[X]) : 𝔸)
      rw [Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.comp_C_mul_X_coeff, mul_comm]
    rw [this]; exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ h h' => rw [rs, map_add]; exact add_mem h h'
  | mul x y _ _ h h' => rw [rs, map_mul]; exact mul_mem h h'

lemma Cl_rs {c : K} (hc : c ≠ 0) {s : Set 𝔸} {y : 𝔸} (h : Cl s y) : Cl (rs c '' s) (rs c y) := by
  let φ : Algebra.adjoin K[X] s →+* Algebra.adjoin K[X] (rs c '' s) :=
    ((PowerSeries.rescale c).comp (algebraMap (Algebra.adjoin K[X] s) 𝔸)).codRestrict
      (Algebra.adjoin K[X] (rs c '' s)) fun x => rs_adjoin c x.2
  refine IsAlgebraic.ringHom_of_comp_eq φ (PowerSeries.rescale c) h ?_ rfl
  intro a b hab
  have h1 : rs c (a : 𝔸) = rs c (b : 𝔸) := congrArg Subtype.val hab
  apply Subtype.ext
  ext n
  have h2 := congrArg (PowerSeries.coeff n) h1
  rw [coeff_rs, coeff_rs] at h2
  exact mul_left_cancel₀ (pow_ne_zero _ hc) h2

/-- `f (c z)` is hypertranscendental if `f` is and `c ≠ 0`. -/
theorem ht_rescale {c : K} (hc : c ≠ 0) {f : 𝔸} (hf : Hypertranscendental f) : Hypertranscendental (rs c f) := by
  by_contra hcon
  obtain ⟨t, ht, htd, hg⟩ := exists_finite_closed hcon
  have hc' : c⁻¹ ≠ 0 := inv_ne_zero hc
  have h1 : rs c⁻¹ (rs c f) = f := by
    ext n
    rw [coeff_rs, coeff_rs, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc, one_pow, one_mul]
  have h2 : Cl (rs c⁻¹ '' t) f := h1 ▸ Cl_rs hc' hg
  refine not_indep (ht.image _) (fun j => Cl.dq_iter ?_ h2 j) ((ht_iff f).1 hf)
  rintro _ ⟨x, hx, rfl⟩
  rw [dq_rs]
  exact (Cl.poly _ _).mul (Cl_rs hc' (htd x hx))

end

end HS

#print axioms HS.ht_rescale
