import HTLL13

/-!
# HTLL14: the cogrowth series of `F ≀ ℤ` is hypertranscendental over `ℚ`
-/

namespace LL

open PowerSeries

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

local notation "𝔸" => PowerSeries ℚ

section

variable {F : Type*} [Group F] [Fintype F] [DecidableEq F] [DecidableEq (Wr F)] [Nontrivial F]

lemma bN_cogrowth (n : ℕ) : (cogrowth (S F) n : ℚ) = (mQ F) ^ n * bN (mQ F) n := by
  have : Nonempty F := ⟨1⟩
  rw [cogrowth_eq]
  have h := cnt_formula (F := F) n (1 : Wr F)
  rw [h, Wr.one_pos (F := F)]
  unfold bN
  congr 1
  refine PS_congr n 0 fun E => ?_
  simp [wt]

lemma cog_series : (PowerSeries.mk fun n => (cogrowth (S F) n : ℚ)) = PowerSeries.rescale (mQ F) (Bs (mQ F)) := by
  ext n
  simp [Bs, bN_cogrowth, PowerSeries.coeff_rescale]

end

lemma mQ_ge_two {F : Type*} [Group F] [Fintype F] [Nontrivial F] : (2 : ℚ) ≤ mQ F := by
  unfold mQ
  have := Fintype.one_lt_card (α := F)
  exact_mod_cast this

lemma Ys_c0 : constantCoeff Ys = 0 := by simp [Ys]

lemma Ys_c1 : coeff 1 Ys = 1 := by
  have h := Ys_mul
  have := congrArg (coeff 1) h
  rw [mul_add, mul_one, mul_comm Ys, map_add, coeff_X_pow_mul'] at this
  simpa using this

theorem DA_Psi_of_cog {m : ℚ} (hm : m ≠ 0) (hm1 : m ≠ 1)
    (h : HT.UN.DA (PowerSeries.rescale m (Bs m))) : HT.UN.DA (dbl2 (lamS m⁻¹)) := by
  have hr : constantCoeff (C m⁻¹ * Ys) = 0 := by simp [Ys_c0]
  have hu : IsUnit (coeff 1 (C m⁻¹ * Ys)) := by
    rw [coeff_C_mul, Ys_c1]; simpa using hm
  have hrc : HT.Cl (∅ : Set 𝔸) (C m⁻¹ * Ys) := (HT.UN.Cl.C _ _).mul Ys_alg
  have hdr : HT.Cl (∅ : Set 𝔸) (HT.dq (C m⁻¹ * Ys)) := by
    have : HT.dq (C m⁻¹ * Ys) = C m⁻¹ * HT.dq Ys := by
      simp [HT.dq, Derivation.leibniz]
    rw [this]; exact (HT.UN.Cl.C _ _).mul dqYs_alg
  have h1 := DA_subst hr hu hrc hdr h
  rw [rescale_Bs m hm, sgB_eq m hm] at h1
  -- `Psi m = kap * W`
  have hW : HT.UN.DA (1 - 2 * (C m - 1) * psi + 2 * (C m - 1) ^ 2 * dbl2 (lamS m⁻¹)) :=
    HT.UN.DA.of_mul_left DA_kap kap_ne (by simpa [Psi] using h1)
  have h2 : HT.UN.DA (1 - 2 * (C m - 1) * psi) := by
    refine HT.UN.DA.sub HT.UN.DA.one (HT.UN.DA.mul ?_ DA_psi)
    refine HT.UN.DA.mul (DA_C 2) ?_
    exact HT.UN.DA.sub (DA_C m) HT.UN.DA.one
  have h3 := HT.UN.DA.sub h2 hW
  have h4 : (1 - 2 * (C m - 1) * psi) - (1 - 2 * (C m - 1) * psi + 2 * (C m - 1) ^ 2 * dbl2 (lamS m⁻¹))
      = C (-2 * (m - 1) ^ 2) * dbl2 (lamS m⁻¹) := by
    simp only [map_mul, map_pow, map_sub, map_neg, map_one]
    have : (C (2 : ℚ) : 𝔸) = 2 := C_two
    rw [this]; ring
  rw [h4] at h3
  refine HT.UN.DA.of_C_mul (c := -2 * (m - 1) ^ 2) ?_ h3
  have : m - 1 ≠ 0 := sub_ne_zero.2 hm1
  simp [this]

end

end LL
