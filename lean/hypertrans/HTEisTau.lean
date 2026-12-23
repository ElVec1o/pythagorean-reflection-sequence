import HTEisT
import HTEisDefs

/-!
# HTEisTau: the coefficient of `t^j` in a series of `ℚ⟦t⟧⟦q⟧`, and the `t`-expansion of (J1), (J2)

`tau j F` takes the coefficient of `t^j` in every `q`-coefficient.  It is additive and `tau m (F G)` is the Cauchy
product (`tau_mul`).  The series of HTEisT have
`tau j S = (1 - (-1)^j)/j! · F_j`, `tau j C = (1 + (-1)^j)/j! · F_{j+1}`, `tau j X = (1 + (-1)^j)/j! · D F_{j-1}`,
`tau j Λ = (1 + (-1)^j)/j! · (F_{j+3} - F_{j+1})`, where `F_r = ∑ σ_r(N) q^N`.
`tau_J1 m`, `tau_J2 m` are the coefficients of `t^{m+1}` in (J1) and of `t^{m+2}` in (J2).
-/

namespace HT.UN

open PowerSeries Finset

noncomputable section

local notation "𝕋" => PowerSeries ℚ

/-- coefficient of `t^j`, coefficientwise in `q` -/
def tau (j : ℕ) (F : 𝕋⟦X⟧) : ℚ⟦X⟧ := PowerSeries.mk fun N => coeff j (coeff N F)

theorem coeff_tau (j N : ℕ) (F : 𝕋⟦X⟧) : coeff N (tau j F) = coeff j (coeff N F) := coeff_mk _ _

theorem tau_add (j : ℕ) (F G : 𝕋⟦X⟧) : tau j (F + G) = tau j F + tau j G := by
  ext N; simp [coeff_tau]

theorem tau_sub (j : ℕ) (F G : 𝕋⟦X⟧) : tau j (F - G) = tau j F - tau j G := by
  ext N; simp [coeff_tau]

theorem tau_ofNat_mul (j : ℕ) (n : ℕ) [n.AtLeastTwo] (F : 𝕋⟦X⟧) :
    tau j ((OfNat.ofNat n : 𝕋⟦X⟧) * F) = (OfNat.ofNat n : ℚ⟦X⟧) * tau j F := by
  ext N
  rw [coeff_tau, coeff_ofNat_mul', coeff_ofNat_mul', coeff_ofNat_mul', coeff_tau]

theorem tau_mul (m : ℕ) (F G : 𝕋⟦X⟧) :
    tau m (F * G) = ∑ p ∈ antidiagonal m, tau p.1 F * tau p.2 G := by
  ext N
  rw [coeff_tau, coeff_mul, map_sum, map_sum]
  simp only [coeff_mul, coeff_tau]
  exact Finset.sum_comm

theorem tau_C_mul (m : ℕ) (c : 𝕋) (F : 𝕋⟦X⟧) :
    tau m (C c * F) = ∑ p ∈ antidiagonal m, C (coeff p.1 c) * tau p.2 F := by
  ext N
  rw [coeff_tau, coeff_C_mul, coeff_mul, map_sum]
  simp only [coeff_C_mul, coeff_tau]

theorem tau_CX_mul (m : ℕ) (F : 𝕋⟦X⟧) : tau (m + 1) (C (X : 𝕋) * F) = tau m F := by
  ext N
  rw [coeff_tau, coeff_C_mul, coeff_succ_X_mul, coeff_tau]

theorem tau_CXsq_mul (m : ℕ) (F : 𝕋⟦X⟧) : tau (m + 2) (C ((X : 𝕋) ^ 2) * F) = tau m F := by
  ext N
  rw [coeff_tau, coeff_C_mul, coeff_X_pow_mul, coeff_tau]

theorem tau_dsum (j : ℕ) (f : ℕ → ℕ → 𝕋) : tau j (dsum f) = dsum fun k n => coeff j (f k n) := by
  ext N; simp [coeff_tau, dsum, coeff_mk]

theorem coeff_natCast_mul (k j : ℕ) (g : 𝕋) : coeff j ((k : 𝕋) * g) = (k : ℚ) * coeff j g := by
  rw [← map_natCast (C (R := ℚ)) k, coeff_C_mul]

theorem tau_Dq (j : ℕ) (F : 𝕋⟦X⟧) : tau j (Dq F) = Dq (tau j F) := by
  ext N
  rw [coeff_tau, coeff_Dq, coeff_Dq, coeff_tau, coeff_natCast_mul]

/-! ### the four series -/

theorem coeff_eo (k j : ℕ) : coeff j (et ^ k - ent ^ k) = (1 - (-1) ^ j) / j.factorial * (k : ℚ) ^ j := by
  rw [map_sub, coeff_et_pow, coeff_ent_pow, neg_pow]; ring

theorem coeff_ee (k j : ℕ) : coeff j (et ^ k + ent ^ k) = (1 + (-1) ^ j) / j.factorial * (k : ℚ) ^ j := by
  rw [map_add, coeff_et_pow, coeff_ent_pow, neg_pow]; ring

theorem tau_So (j : ℕ) : tau j (So et ent) = C ((1 - (-1) ^ j) / (j.factorial : ℚ)) * Fs ℚ j := by
  rw [So, tau_dsum]
  ext N
  simp only [dsum, Fs, coeff_mk, coeff_C_mul, coeff_eo]
  rw [Finset.mul_sum]

theorem tau_Ce (j : ℕ) : tau j (Ce et ent) = C ((1 + (-1) ^ j) / (j.factorial : ℚ)) * Fs ℚ (j + 1) := by
  rw [Ce, tau_dsum]
  ext N
  simp only [dsum, Fs, coeff_mk, coeff_C_mul, coeff_natCast_mul, coeff_ee]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem tau_Le (j : ℕ) : tau j (Le et ent)
    = C ((1 + (-1) ^ j) / (j.factorial : ℚ)) * (Fs ℚ (j + 3) - Fs ℚ (j + 1)) := by
  rw [Le, tau_dsum]
  ext N
  have h3 : ∀ k : ℕ, ((k : 𝕋) ^ 3 - (k : 𝕋)) = ((k ^ 3 - k : ℤ) : 𝕋) := by intro k; push_cast; ring
  have hz : ∀ (z : ℤ) (g : 𝕋), coeff j ((z : 𝕋) * g) = (z : ℚ) * coeff j g := by
    intro z g
    rw [← map_intCast (C (R := ℚ)) z, coeff_C_mul]
  simp only [dsum, Fs, coeff_mk, coeff_C_mul, h3, hz, coeff_ee, map_sub]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  ring

theorem tau_Xe (j : ℕ) : tau (j + 1) (Xe et ent)
    = C ((1 + (-1) ^ (j + 1)) / ((j + 1).factorial : ℚ)) * Dq (Fs ℚ j) := by
  rw [Xe, tau_dsum]
  ext N
  simp only [dsum, Fs, coeff_mk, coeff_C_mul, coeff_natCast_mul, coeff_ee, coeff_Dq]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨c, hc⟩ := (Nat.mem_divisors.1 hk).1
  have hk0 : 0 < k := Nat.pos_of_mem_divisors hk
  have : N / k = c := by rw [hc]; exact Nat.mul_div_cancel_left c hk0
  rw [this, hc]
  push_cast
  ring

theorem coeff_succ_natCast (k j : ℕ) : coeff (j + 1) (k : 𝕋) = 0 := by
  rw [← map_natCast (C (R := ℚ)) k, coeff_C, if_neg (Nat.succ_ne_zero j)]

theorem tau_Gs_succ (j : ℕ) : tau (j + 1) (Gs 𝕋) = 0 := by
  rw [Gs, tau_dsum]
  ext N
  simp [dsum, coeff_mk, coeff_succ_natCast]

theorem tau_Gs_zero : tau 0 (Gs 𝕋) = Fs ℚ 1 := by
  rw [Gs, tau_dsum]
  ext N
  have : ∀ k : ℕ, coeff 0 (k : 𝕋) = (k : ℚ) := by
    intro k
    rw [← map_natCast (C (R := ℚ)) k, coeff_C, if_pos rfl]
  simp [dsum, Fs, coeff_mk, this]

theorem tau_Hs_succ (j : ℕ) : tau (j + 1) (Hs 𝕋) = 0 := by
  rw [Hs, tau_Dq, tau_Gs_succ]
  simp [Dq]

/-! ### the coefficients of (J1), (J2) -/

/-- the coefficient of `t^{m+1}` in (J1) -/
theorem tau_J1 (m : ℕ) :
    (∑ p ∈ antidiagonal m, tau p.1 (So et ent) * tau p.2 (So et ent))
      - ∑ p ∈ antidiagonal (m + 1), C (coeff p.1 bt2) * tau p.2 (So et ent)
    = tau m (Ce et ent) - 2 * tau m (Xe et ent) - 2 * tau m (Gs 𝕋) := by
  have h := congrArg (tau (m + 1)) J1t
  rw [tau_sub, tau_CX_mul, tau_CX_mul, tau_C_mul, pow_two, tau_mul, tau_sub, tau_sub, tau_ofNat_mul,
    tau_ofNat_mul] at h
  exact h

/-- the coefficient of `t^{m+2}` in (J2) -/
theorem tau_J2 (m : ℕ) :
    12 * (∑ p ∈ antidiagonal (m + 2), C (coeff p.1 kap) * tau p.2 (Ce et ent))
      + 6 * (∑ p ∈ antidiagonal m, tau p.1 (Ce et ent) * tau p.2 (Ce et ent))
    = 12 * tau m (Hs 𝕋) + 24 * (∑ p ∈ antidiagonal (m + 2), C (coeff p.1 kap) * tau p.2 (Gs 𝕋))
      + 24 * (∑ p ∈ antidiagonal m, tau p.1 (Gs 𝕋) * tau p.2 (Ce et ent)) + tau m (Le et ent) := by
  have h := congrArg (tau (m + 2)) J2t
  simp only [mul_assoc, pow_two (Ce et ent)] at h
  rw [tau_add, tau_add, tau_add, tau_add, tau_ofNat_mul, tau_ofNat_mul, tau_ofNat_mul, tau_ofNat_mul,
    tau_ofNat_mul, tau_CXsq_mul, tau_CXsq_mul, tau_CXsq_mul, tau_CXsq_mul, tau_C_mul, tau_C_mul,
    tau_mul, tau_mul] at h
  exact h

end

end HT.UN
#print axioms HT.UN.tau_J1
#print axioms HT.UN.tau_J2
