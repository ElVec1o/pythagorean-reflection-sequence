import HTPL1
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# HTPL2: the valuation ring of a normed field, a real valuation on it, and `p`-adic facts

* `NV τ` : the valuation subring `{x | ‖τ x‖ ≤ 1}` of `F` for a ring hom `τ : F → E` into an ultrametric
  normed field; `isUnit_NV` : its units are the elements of norm `1`.
* `logv s` : the valuation `-log ‖x‖ / s` with values in `WithTop ℝ`, as an `AddValuation` on `NV id`.
-/

namespace HT.PL

open Polynomial

noncomputable section

section Gen
variable {F E : Type*} [Field F] [NormedField E] [IsUltrametricDist E]

/-- The valuation subring `{x | ‖τ x‖ ≤ 1}`. -/
def NV (τ : F →+* E) : ValuationSubring F where
  carrier := {x | ‖τ x‖ ≤ 1}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, map_mul, norm_mul] at *
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, map_add] at *
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' := by intro a ha; simpa using ha
  mem_or_inv_mem' := by
    intro x
    by_cases h : ‖τ x‖ ≤ 1
    · exact Or.inl h
    · right
      have hx : x ≠ 0 := by rintro rfl; simp at h
      simp only [Set.mem_setOf_eq, map_inv₀, norm_inv]
      exact inv_le_one_of_one_le₀ (not_le.1 h).le

theorem mem_NV (τ : F →+* E) (x : F) : x ∈ NV τ ↔ ‖τ x‖ ≤ 1 := Iff.rfl

theorem isUnit_NV {τ : F →+* E} (x : NV τ) : IsUnit x ↔ ‖τ (x : F)‖ = 1 := by
  constructor
  · rintro ⟨u, hu⟩
    have hxy : x * ((u⁻¹ : (NV τ)ˣ) : NV τ) = 1 := by rw [← hu]; exact u.mul_inv
    have h1 : ‖τ (x : F)‖ * ‖τ ((u⁻¹ : (NV τ)ˣ) : NV τ)‖ = 1 := by
      have := congrArg (fun z : NV τ => ‖τ (z : F)‖) hxy
      simpa [map_mul, norm_mul] using this
    have h2 := ((u⁻¹ : (NV τ)ˣ) : NV τ).2
    have h3 := x.2
    simp only [mem_NV] at h2 h3
    refine le_antisymm h3 ?_
    by_contra hlt
    push Not at hlt
    have := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hlt h2
    linarith
  · intro h
    have hx : (x : F) ≠ 0 := by intro h0; rw [h0] at h; simp at h
    refine ⟨⟨x, ⟨(x : F)⁻¹, ?_⟩, ?_, ?_⟩, rfl⟩
    · simp only [mem_NV, map_inv₀, norm_inv, h]; simp
    · exact Subtype.ext (mul_inv_cancel₀ hx)
    · exact Subtype.ext (inv_mul_cancel₀ hx)

/-- The ring map `NV τ → NV id` induced by `τ`. -/
def NVhom (τ : F →+* E) : NV τ →+* NV (RingHom.id E) where
  toFun x := ⟨τ x, x.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

open Classical in
/-- `-log ‖x‖ / s` with value `⊤` at `0`. -/
def logv (s : ℝ) (x : E) : WithTop ℝ := if x = 0 then ⊤ else ((-Real.log ‖x‖ / s : ℝ) : WithTop ℝ)

theorem logv_zero (s : ℝ) : logv s (0 : E) = ⊤ := by simp [logv]

theorem logv_add {s : ℝ} (hs : 0 < s) (x y : E) :
    min (logv s x) (logv s y) ≤ logv s (x + y) := by
  by_cases hx : x = 0
  · subst hx; rw [zero_add, logv_zero]; exact min_le_right _ _
  by_cases hy : y = 0
  · subst hy; rw [add_zero, logv_zero]; exact min_le_left _ _
  by_cases hxy : x + y = 0
  · simp [logv, hxy]
  simp only [logv, hx, hy, hxy, if_false]
  have hxp : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hyp : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hxyp : 0 < ‖x + y‖ := norm_pos_iff.2 hxy
  have hm := IsUltrametricDist.norm_add_le_max x y
  rw [← WithTop.coe_min, WithTop.coe_le_coe]
  rcases le_max_iff.1 hm with h | h
  · refine min_le_of_left_le ?_
    exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log hxyp h)) hs.le
  · refine min_le_of_right_le ?_
    exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log hxyp h)) hs.le

theorem logv_mul {s : ℝ} (x y : E) : logv s (x * y) = logv s x + logv s y := by
  by_cases hx : x = 0
  · simp [logv, hx]
  by_cases hy : y = 0
  · simp [logv, hy]
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  simp only [logv, hx, hy, hxy, if_false]
  rw [← WithTop.coe_add, WithTop.coe_inj, norm_mul, Real.log_mul (norm_ne_zero_iff.2 hx)
    (norm_ne_zero_iff.2 hy)]
  ring

/-- The `AddValuation` on the integers `NV id`. -/
def addVal (s : ℝ) (hs : 0 < s) : AddValuation (NV (RingHom.id E)) (WithTop ℝ) :=
  AddValuation.of (fun x => logv s ((x : NV (RingHom.id E)) : E)) (by simp [logv]) (by simp [logv])
    (fun x y => logv_add hs _ _) (fun x y => logv_mul _ _)

theorem addVal_apply (s : ℝ) (hs : 0 < s) (x : NV (RingHom.id E)) :
    addVal s hs x = logv s (x : E) := rfl

theorem addVal_nonneg (s : ℝ) (hs : 0 < s) (x : NV (RingHom.id E)) : 0 ≤ addVal s hs x := by
  have h := x.2
  simp only [mem_NV, RingHom.id_apply] at h
  rw [addVal_apply]
  by_cases hx : (x : E) = 0
  · simp [logv, hx]
  · simp only [logv, hx, if_false]
    rw [← WithTop.coe_zero, WithTop.coe_le_coe]
    have : Real.log ‖(x : E)‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) h
    exact div_nonneg (by linarith) hs.le

theorem addVal_eq_zero_iff (s : ℝ) (hs : 0 < s) (x : NV (RingHom.id E)) :
    addVal s hs x = 0 ↔ ‖(x : E)‖ = 1 := by
  rw [addVal_apply]
  by_cases hx : (x : E) = 0
  · simp [logv, hx]
  · simp only [logv, hx, if_false]
    rw [← WithTop.coe_zero, WithTop.coe_inj]
    have hp : 0 < ‖(x : E)‖ := norm_pos_iff.2 hx
    constructor
    · intro h
      have h1 := neg_eq_zero.1 ((div_eq_zero_iff.1 h).resolve_right hs.ne')
      exact Real.eq_one_of_pos_of_log_eq_zero hp h1
    · intro h
      rw [h, Real.log_one]; simp

end Gen
