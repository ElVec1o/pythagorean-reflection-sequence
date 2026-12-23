import HTLL14
import HTTransfer

/-!
# HTLL15: capstone.

For every finite group `F ≠ 1`, the cogrowth series `∑ cogrowth(S F, n) xⁿ` of `F ≀ ℤ` with respect to
`S F = {(δ_f, 1)^{±1} : f ∈ F}` (`cogrowth` = the number of words of length `n` over `S F` that
are `1` in the wreath product) is hypertranscendental over `ℂ`: it satisfies no algebraic differential equation.
-/

namespace LL

open PowerSeries

noncomputable section

local notation "𝔸" => PowerSeries ℚ

theorem lamS_ht (m : ℚ) (h2 : 2 ≤ m) : HT.Hypertranscendental (dbl2 (lamS m⁻¹)) := by
  have hm : m ≠ 0 := by positivity
  have hgood : HT.UN.GoodParam' m⁻¹ := by
    refine Or.inl ⟨m⁻¹, rfl, inv_ne_zero hm, ?_, ?_⟩
    · intro h
      have := (inv_eq_one.1 h); linarith
    · intro h
      have : (0 : ℚ) < m⁻¹ := by positivity
      linarith
  have hL : HT.Hypertranscendental (lamS m⁻¹) := by
    have := HT.UN.lambertJ_ht' 1 m⁻¹ hgood
    convert this using 1
    ext n
    simp [lamS, HT.UN.lambertJ]
  refine HT.Hypertranscendental.of_evenPart ?_
  have e : HT.evenPart (dbl2 (lamS m⁻¹)) = lamS m⁻¹ := by
    have := HT.evod_dbl (lamS m⁻¹)
    rw [← HT.evod_re]
    exact congrArg (fun z => z.re) this
  rw [e]; exact hL

theorem cogrowth_ht_rat {F : Type*} [Group F] [Fintype F] [DecidableEq F] [DecidableEq (Wr F)]
    [Nontrivial F] : HT.Hypertranscendental (PowerSeries.mk fun n => (cogrowth (S F) n : ℚ)) := by
  by_contra hcon0
  have hcon : HT.UN.DA (PowerSeries.mk fun n => (cogrowth (S F) n : ℚ)) := hcon0
  rw [cog_series] at hcon
  have h2 := mQ_ge_two (F := F)
  have hm : mQ F ≠ 0 := by positivity
  have hm1 : mQ F ≠ 1 := by intro h; linarith
  have := DA_Psi_of_cog hm hm1 hcon
  exact this (lamS_ht (mQ F) h2)

theorem cogrowth_ht {F : Type*} [Group F] [Fintype F] [DecidableEq F] [DecidableEq (Wr F)]
    [Nontrivial F] :
    HT.Hypertranscendental (PowerSeries.mk fun n => ((cogrowth (S F) n : ℕ) : ℂ)) := by
  have := (cogrowth_ht_rat (F := F)).extend (L := ℂ)
  convert this using 1

/-- the lamplighter group `ℤ/2 ≀ ℤ` with the Grigorchuk–Żuk generators `t^{±1}`, `(a t)^{±1}` -/
theorem lamplighter_ht [DecidableEq (Wr (Multiplicative (ZMod 2)))] :
    HT.Hypertranscendental
      (PowerSeries.mk fun n => ((cogrowth (S (Multiplicative (ZMod 2))) n : ℕ) : ℂ)) :=
  cogrowth_ht

end

end LL

#print axioms LL.cogrowth_ht
#print axioms LL.lamplighter_ht
