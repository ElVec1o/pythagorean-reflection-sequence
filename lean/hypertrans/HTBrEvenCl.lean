import HTUV

/-!
# HTBrEvenCl: the even part of a series with the closed form of `U` is hypertranscendental

`ht_of_even` and `U_hypertranscendental` (HTUV) prove this on the way to `U`, but do not state it; the proofs are repeated here
without the last step `Hypertranscendental.of_evenPart`.
-/

namespace HT

noncomputable section

variable {L : Type} [Field L] [CharZero L]

lemma evenPart_ht_of_even (𝓕 : Forms) {H : PowerSeries L}
    (h : (1 + 2 * FP L 1) * (2 * 𝓕.G PowerSeries.X (FP L 2) (FP L 0)) ^ 2 * evenPart H =
      2 * 𝓕.X PowerSeries.X (FP L 2) (FP L 0) (FP L 1) (FP L 3)) : Hypertranscendental (evenPart H) := by
  refine (PhiS_hypertranscendental 𝓕).of_smul (r := 2) two_ne_zero ?_
  have hd : denS 𝓕 L ≠ 0 := fun h0 => by
    have := denS_const 𝓕 (R := L)
    rw [h0, map_zero] at this
    exact zero_ne_one this
  apply mul_right_cancel₀ hd
  rw [PhiS_spec, map_ofNat]
  have h2 : (2 : PowerSeries L) ≠ 0 := by
    intro h0
    have := congrArg PowerSeries.constantCoeff h0
    rw [map_ofNat, map_zero] at this
    exact two_ne_zero this
  apply mul_left_cancel₀ h2
  unfold numS denS
  linear_combination h

/-- **The even part** `∑ u_{2n} q^n` of `U`, in closed form, satisfies no algebraic differential equation. -/
theorem evenPart_ht_of_closedU {U : PowerSeries L} (h : IsClosedU U) : Hypertranscendental (evenPart U) := by
  refine evenPart_ht_of_even formsU ?_
  obtain ⟨hA, hB, hC, hE⟩ := evod_letters (L := L)
  have h1 := congrArg evod h
  rw [map_LU, map_RU, hA, hB, hC, hE, evod_X, LU_split _ _ _ _ _ om_sq, RU_split _ _ _ _ _ _ om_sq] at h1
  have h2 := even_of_closed h1
  rw [XU_eq, ← GU_eq] at h2
  exact h2

/-- The form used in HTBrU. -/
theorem ht_even_of_coeff {U : PowerSeries L} (h : IsClosedU U) {u v : PowerSeries ℤ}
    (hu : PowerSeries.map (Int.castRingHom L) u = U)
    (hv : ∀ n, PowerSeries.coeff n v = PowerSeries.coeff (2 * n) u) :
    Hypertranscendental (PowerSeries.map (Int.castRingHom L) v) := by
  have : PowerSeries.map (Int.castRingHom L) v = evenPart U := by
    ext n
    rw [PowerSeries.coeff_map, hv, evenPart, PowerSeries.coeff_mk, ← hu, PowerSeries.coeff_map]
  rw [this]
  exact evenPart_ht_of_closedU h

end

end HT
#print axioms HT.evenPart_ht_of_closedU
