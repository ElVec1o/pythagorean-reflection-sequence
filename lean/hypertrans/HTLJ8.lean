import HTLJ7

/-!
# HTLJ8: from the local inequalities to a bound on the coefficients of `Pn`
-/

namespace HT.LJ

open Polynomial HT

noncomputable section

section Arith
variable {W : Type*} [CommRing W] [IsDomain W]

lemma exists_val (pl : Pl W) {D : W} (hD : D ≠ 0) : ∃ δ : ℕ, ∃ D'' : W, IsUnit D'' ∧ D = pl.π ^ δ * D'' := by
  classical
  have hex : ∃ n, ¬ pl.π ^ n ∣ D := by
    by_contra h
    push Not at h
    exact hD (pl.hsep D h)
  obtain ⟨n0, hn0⟩ : ∃ n0, n0 = Nat.find hex := ⟨_, rfl⟩
  have hs := Nat.find_spec hex
  have hmin := fun m (hm : m < n0) => Nat.find_min hex (hn0 ▸ hm)
  rw [← hn0] at hs
  refine ⟨n0 - 1, ?_⟩
  have hpos : 0 < n0 := by
    by_contra h0
    have : n0 = 0 := by omega
    rw [this] at hs
    exact hs (by simp)
  have hm : pl.π ^ (n0 - 1) ∣ D := by
    by_contra h
    exact hmin (n0 - 1) (by omega) h
  obtain ⟨D'', hD''⟩ := hm
  refine ⟨D'', pl.hred _ fun hd => hs ?_, hD''⟩
  obtain ⟨c, hc⟩ := hd
  refine ⟨c, ?_⟩
  rw [hD'', hc, ← mul_assoc, ← pow_succ]
  congr 2; omega

lemma dvd_of_dvd_mul_val (pl : Pl W) {δ M : ℕ} {D'' y : W} (hu : IsUnit D'') (hM : δ ≤ M)
    (h : pl.π ^ M ∣ pl.π ^ δ * D'' * y) : pl.π ^ (M - δ) ∣ y := by
  have h1 : pl.π ^ δ * pl.π ^ (M - δ) ∣ pl.π ^ δ * (D'' * y) := by
    rw [← pow_add, Nat.add_sub_cancel' hM, ← mul_assoc]; exact h
  have h2 := (mul_dvd_mul_iff_left (pow_ne_zero δ pl.hπ0)).1 h1
  exact (hu.dvd_mul_left).1 h2

lemma period_sub {pl : Pl W} {u : W} {T M s n : ℕ} (hT : pl.π ^ M ∣ u ^ T - 1) :
    pl.π ^ M ∣ u ^ (n + T * s) - u ^ n := by
  have h1 : u ^ (n + T * s) - u ^ n = u ^ n * ((u ^ T) ^ s - 1) := by
    rw [pow_add, pow_mul]; ring
  rw [h1]
  refine Dvd.dvd.mul_left (hT.trans ?_) _
  simpa using sub_dvd_pow_sub_pow (u ^ T) 1 s

end Arith

end

end HT.LJ
