import HTEisJ
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.NumberTheory.Bernoulli

/-!
# HTEisT: the parameter `a = e^t` over `ℚ⟦t⟧`

`et = e^t`, `ent = e^{-t}`.  The multipliers of HTEisJ are `x = t`,
`bt2 = t (e^t + 1)/(e^t - 1) = t coth(t/2)` and `kap = t² e^t/(e^t - 1)²`.  In terms of Mathlib's Bernoulli series
`β = t/(e^t - 1)`: `bt2 = β + β⁺` and `kap = β - t β'`, so `[t^n] bt2 = (B_n + B'_n)/n!`, `[t^n] kap = (1 - n) B_n/n!`.
-/

namespace HT.UN

open PowerSeries

noncomputable section

local notation "𝕋" => PowerSeries ℚ

def et : 𝕋 := PowerSeries.exp ℚ
def ent : 𝕋 := PowerSeries.evalNegHom (PowerSeries.exp ℚ)

theorem et_mul_ent : et * ent = 1 := PowerSeries.exp_mul_exp_neg_eq_one

theorem et_ne_one : et ≠ 1 := by
  intro h
  have := congrArg (coeff 1) h
  simp [et, coeff_exp, coeff_one] at this

theorem coeff_et_pow (k j : ℕ) : coeff j (et ^ k) = (k : ℚ) ^ j / j.factorial := by
  rw [et, exp_pow_eq_rescale_exp, coeff_rescale, coeff_exp]
  simp [div_eq_mul_inv]

theorem coeff_ent_pow (k j : ℕ) : coeff j (ent ^ k) = (-(k : ℚ)) ^ j / j.factorial := by
  rw [ent, ← map_pow, exp_pow_eq_rescale_exp]
  show coeff j (rescale (-1 : ℚ) (rescale (k : ℚ) (exp ℚ))) = _
  rw [coeff_rescale, coeff_rescale, coeff_exp, neg_pow]
  simp [div_eq_mul_inv]
  ring

/-- `t (e^t + 1)/(e^t - 1)` -/
def bt2 : 𝕋 := bernoulliPowerSeries ℚ + bernoulli'PowerSeries ℚ

/-- `t² e^t/(e^t - 1)²` -/
def kap : 𝕋 := bernoulliPowerSeries ℚ - Dq (bernoulliPowerSeries ℚ)

theorem bt2_spec : bt2 * (et - 1) = X * (1 + et) := by
  have h1 := bernoulliPowerSeries_mul_exp_sub_one ℚ
  have h2 := bernoulli'PowerSeries_mul_exp_sub_one ℚ
  unfold bt2 et
  linear_combination h1 + h2

theorem kap_spec : kap * (et - 1) ^ 2 = X ^ 2 * et := by
  have h1 := bernoulliPowerSeries_mul_exp_sub_one ℚ
  have h2 := congrArg (derivative ℚ) h1
  simp only [Derivation.leibniz, map_sub, derivative_exp, smul_eq_mul, Derivation.map_one_eq_zero,
    sub_zero, derivative_X] at h2
  unfold kap Dq et
  linear_combination (exp ℚ - 1) * h1 - X * (exp ℚ - 1) * h2 + X * exp ℚ * h1

theorem coeff_bt2 (n : ℕ) : coeff n bt2 = (bernoulli n + bernoulli' n) / n.factorial := by
  simp [bt2, bernoulliPowerSeries, bernoulli'PowerSeries]
  ring

theorem coeff_kap (n : ℕ) : coeff n kap = (1 - n) * bernoulli n / n.factorial := by
  simp [kap, coeff_Dq, bernoulliPowerSeries]
  ring

theorem bernoulli'_five : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)
theorem bernoulli'_seven : bernoulli' 7 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)

theorem bernoulli'_six : bernoulli' 6 = 1 / 42 := by
  have h2 : Nat.choose 6 2 = 15 := by decide
  have h3 : Nat.choose 6 3 = 20 := by decide
  have h4 : Nat.choose 6 4 = 15 := by decide
  have h5 : Nat.choose 6 5 = 6 := by decide
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, h2, h3, h4, h5, bernoulli'_one, bernoulli'_two,
    bernoulli'_three, bernoulli'_four, bernoulli'_five]

theorem bern_eq {n : ℕ} (hn : n ≠ 1) : bernoulli n = bernoulli' n := bernoulli_eq_bernoulli'_of_ne_one hn

theorem coeff_bt2_vals : coeff 0 bt2 = 2 ∧ coeff 1 bt2 = 0 ∧ coeff 2 bt2 = 1 / 6 ∧ coeff 3 bt2 = 0 ∧
    coeff 4 bt2 = -1 / 360 ∧ coeff 5 bt2 = 0 ∧ coeff 6 bt2 = 1 / 15120 ∧ coeff 7 bt2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [coeff_bt2, bern_eq (by norm_num), bernoulli'_zero]; norm_num [Nat.factorial]
  · rw [coeff_bt2, bernoulli_one, bernoulli'_one]; norm_num [Nat.factorial]
  · rw [coeff_bt2, bern_eq (by norm_num), bernoulli'_two]; norm_num [Nat.factorial]
  · rw [coeff_bt2, bern_eq (by norm_num), bernoulli'_three]; norm_num [Nat.factorial]
  · rw [coeff_bt2, bern_eq (by norm_num), bernoulli'_four]; norm_num [Nat.factorial]
  · rw [coeff_bt2, bern_eq (by norm_num), bernoulli'_five]; norm_num [Nat.factorial]
  · rw [coeff_bt2, bern_eq (by norm_num), bernoulli'_six]; norm_num [Nat.factorial]
  · rw [coeff_bt2, bern_eq (by norm_num), bernoulli'_seven]; norm_num [Nat.factorial]

theorem coeff_kap_vals : coeff 0 kap = 1 ∧ coeff 1 kap = 0 ∧ coeff 2 kap = -1 / 12 ∧ coeff 3 kap = 0 ∧
    coeff 4 kap = 1 / 240 ∧ coeff 5 kap = 0 ∧ coeff 6 kap = -1 / 6048 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [coeff_kap, bern_eq (by norm_num), bernoulli'_zero]; norm_num [Nat.factorial]
  · rw [coeff_kap, bernoulli_one]; norm_num [Nat.factorial]
  · rw [coeff_kap, bern_eq (by norm_num), bernoulli'_two]; norm_num [Nat.factorial]
  · rw [coeff_kap, bern_eq (by norm_num), bernoulli'_three]; norm_num [Nat.factorial]
  · rw [coeff_kap, bern_eq (by norm_num), bernoulli'_four]; norm_num [Nat.factorial]
  · rw [coeff_kap, bern_eq (by norm_num), bernoulli'_five]; norm_num [Nat.factorial]
  · rw [coeff_kap, bern_eq (by norm_num), bernoulli'_six]; norm_num [Nat.factorial]

instance charZero_T : CharZero 𝕋 := charZero_of_injective_algebraMap (algebraMap ℚ 𝕋).injective

/-- (J1) at `a = e^t`: an identity in `ℚ⟦t⟧⟦q⟧` -/
theorem J1t : C (X : 𝕋) * So et ent ^ 2 - C bt2 * So et ent
    = C (X : 𝕋) * (Ce et ent - 2 * Xe et ent - 2 * Gs 𝕋) :=
  J1 et_mul_ent et_ne_one bt2_spec

/-- (J2) at `a = e^t` -/
theorem J2t : 12 * C kap * Ce et ent + 6 * C ((X : 𝕋) ^ 2) * Ce et ent ^ 2
    = 12 * C ((X : 𝕋) ^ 2) * Hs 𝕋 + 24 * C kap * Gs 𝕋 + 24 * C ((X : 𝕋) ^ 2) * Gs 𝕋 * Ce et ent
      + C ((X : 𝕋) ^ 2) * Le et ent :=
  J2 et_mul_ent et_ne_one kap_spec

end

end HT.UN
#print axioms HT.UN.J1t
#print axioms HT.UN.J2t
#print axioms HT.UN.coeff_bt2_vals
#print axioms HT.UN.coeff_kap_vals
