import HTUN7
import HTField

/-!
# HTUN8: capstones for every rational `a ∉ {0, 1, -1}`

`GoodParam' a`: `a` is a rational different from `0, 1, -1`, or `a` is transcendental over `ℚ`.
Then `∏(1 - a q^n)`, its inverse and the Lambert series `∑ a^k q^k/(1-q^k)` are hypertranscendental,
and so are the three class-number products of Corollary `cor:classes` (i).
-/

namespace HT.UN

open PowerSeries

noncomputable section

section

variable {L : Type} [Field L] [CharZero L]

def GoodParam' (a : L) : Prop :=
  (∃ r : ℚ, a = r ∧ r ≠ 0 ∧ r ≠ 1 ∧ r ≠ -1) ∨ Transcendental ℚ a

theorem GoodParam.toGoodParam' {a : L} (h : HT.GoodParam a) : GoodParam' a := by
  rcases h with ⟨r, hr, h0, h1, h2⟩ | h
  · refine Or.inl ⟨r, hr, h0, ?_, ?_⟩
    · intro h; exact h1 (by rw [h]; rfl)
    · intro h; exact h2 (by rw [h]; rfl)
  · exact Or.inr h

theorem good_or_inv {a : L} (h : GoodParam' a) :
    a ≠ 0 ∧ a ≠ 1 ∧ (HT.GoodParam a ∨ HT.GoodParam a⁻¹) := by
  rcases h with ⟨r, rfl, h0, h1, h2⟩ | h
  · refine ⟨by exact_mod_cast h0, by exact_mod_cast h1, ?_⟩
    by_cases hn : r.num = 1 ∨ r.num = -1
    · right
      have hden : r.den ≠ 1 := by
        intro hd
        have := Rat.num_div_den r
        rw [hd] at this
        rcases hn with hn | hn
        · rw [hn] at this; apply h1; rw [← this]; norm_num
        · rw [hn] at this; apply h2; rw [← this]; norm_num
      have hpos := r.den_pos
      have hm : ((r.num * r.den : ℤ) : ℚ) = r⁻¹ := by
        have h3 := Rat.mul_den_eq_num r
        have hn' : (r.num : ℚ) * r.num = 1 := by
          rcases hn with hn | hn <;> (rw [hn]; norm_num)
        have : r * ((r.num * r.den : ℤ) : ℚ) = 1 := by
          push_cast
          calc r * ((r.num : ℚ) * r.den) = (r.num : ℚ) * (r * r.den) := by ring
            _ = 1 := by rw [h3]; exact hn'
        exact eq_inv_of_mul_eq_one_right this
      have : ((r : ℚ) : L)⁻¹ = ((r.num * r.den : ℤ) : L) := by
        rw [← Rat.cast_inv, ← hm]; simp
      rw [this]
      refine HT.goodParam_int _ ?_ ?_ ?_
      · rcases hn with hn | hn <;> rw [hn] <;> omega
      · rcases hn with hn | hn <;> rw [hn] <;> omega
      · rcases hn with hn | hn <;> rw [hn] <;> omega
    · left
      simp only [not_or] at hn
      exact Or.inl ⟨r, rfl, h0, hn.1, hn.2⟩
  · refine ⟨?_, ?_, Or.inl (Or.inr h)⟩
    · intro h0; apply h; rw [h0]; exact isAlgebraic_zero
    · intro h0; apply h; rw [h0]; exact isAlgebraic_one

/-! ### capstones -/

theorem prodS_ne_zero (a : L) : HT.prodS a ≠ 0 := by
  intro h
  have := congrArg constantCoeff h
  rw [const_prodS] at this
  simp at this

/-- `∏_{n≥1} (1 - a q^n)` satisfies no algebraic differential equation, for every rational
`a ∉ {0, 1, -1}` and every transcendental `a`. -/
theorem prodS_ht' (a : L) (h : GoodParam' a) : HT.Hypertranscendental (HT.prodS a) := by
  obtain ⟨h0, h1, hg | hg⟩ := good_or_inv h
  · exact HT.prodS_hypertranscendental a hg
  · by_contra h2
    have h3 : DA (HT.prodS a⁻¹) := DA.of_mul_left h2 (prodS_ne_zero a) (DA_prodS_pair a h0 h1)
    exact h3 (HT.prodS_hypertranscendental a⁻¹ hg)

theorem inv_ht_of_ht {f : PowerSeries L} (h : HT.Hypertranscendental f)
    (h0 : constantCoeff f ≠ 0) : HT.Hypertranscendental f⁻¹ := by
  by_contra h2
  have h3 : f⁻¹ ≠ 0 := by
    intro h'
    have := PowerSeries.mul_inv_cancel f h0
    rw [h', mul_zero] at this
    exact zero_ne_one this
  have := DA.of_mul_left h2 h3 (by rw [PowerSeries.inv_mul_cancel f h0]; exact DA.one)
  exact this h

theorem prodS_inv_ht' (a : L) (h : GoodParam' a) : HT.Hypertranscendental (HT.prodS a)⁻¹ :=
  inv_ht_of_ht (prodS_ht' a h) (by rw [const_prodS]; exact one_ne_zero)

theorem lambert_ht' (a : L) (h : GoodParam' a) : HT.Hypertranscendental (HT.lambert a) := by
  obtain ⟨h0, h1, hg | hg⟩ := good_or_inv h
  · exact HT.lambert_hypertranscendental' a hg
  · by_contra h2
    have h3 := DA.sub h2 (DA_lambert_sub a h0 h1)
    have h4 : HT.lambert a - (HT.lambert a - HT.lambert a⁻¹) = HT.lambert a⁻¹ := by ring
    rw [h4] at h3
    exact h3 (HT.lambert_hypertranscendental' a⁻¹ hg)

/-- The three class-number products of Corollary `cor:classes` (i), for any integer `Q ≥ 2`:
`∏(1-u^i)/(1-Q u^i)`, `∏(1+u^i)/(1-Q u^i)` and `∏ 1/(1-Q u^i)`. -/
theorem class_products_ht (Q : ℤ) (hQ : 2 ≤ Q) :
    HT.Hypertranscendental (HT.prodS (1 : L) * (HT.prodS (Q : L))⁻¹) ∧
    HT.Hypertranscendental (HT.prodS (-1 : L) * (HT.prodS (Q : L))⁻¹) ∧
    HT.Hypertranscendental (HT.prodS (Q : L))⁻¹ := by
  have hg : HT.GoodParam (Q : L) := HT.goodParam_int Q (by omega) (by omega) (by omega)
  have hinv := HT.prodS_inv_hypertranscendental (Q : L) hg
  refine ⟨?_, ?_, hinv⟩
  · by_contra h
    exact (DA.of_mul_left DA_prodS_one (prodS_ne_zero _) h) hinv
  · by_contra h
    exact (DA.of_mul_left DA_prodS_neg_one (prodS_ne_zero _) h) hinv

/-- Example: `∏(1 - q^n/2)` over `ℂ`. -/
theorem prod_half_complex : HT.Hypertranscendental (HT.prodS ((1 / 2 : ℂ))) :=
  prodS_ht' _ (Or.inl ⟨1 / 2, by push_cast; rfl, by norm_num, by norm_num, by norm_num⟩)

end

end

end HT.UN

#print axioms HT.UN.prodS_ht'
#print axioms HT.UN.prodS_inv_ht'
#print axioms HT.UN.lambert_ht'
#print axioms HT.UN.class_products_ht
#print axioms HT.UN.prod_half_complex
