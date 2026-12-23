import HTDAExpand
import HTRamanujan

/-!
# HTQuasimod: the ring `K[x][E2(x^m), E4(x^m), E6(x^m) : m ≥ 1]` (Theorem `thm:quasimod`, ring form)

* `SE_closed`: by Ramanujan's equations `{E2, E4, E6}` is a finite set closed under `d/dx` up to algebraicity, so
  `E2, E4, E6` are differentially algebraic (`DA_E2`, `DA_E4`, `DA_E6`).  This does not use the series of HTUN3-7.
* `SQ K`: the generators `E_i(x^m)`.  `DA_of_cl_SQ`: every power series algebraic over `K[x][SQ]` is differentially
  algebraic (claim 2, ring form).
* `SQ_stable`: `K[x][SQ]` is stable under `x d/dx` (claim 1, ring form; uses all three equations).
-/

namespace HT.UN

open PowerSeries

noncomputable section

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [CharZero K]

local notation "𝔸" => PowerSeries K

attribute [local irreducible] E2 E4 E6

theorem C_inv_ofNat_mul (n : ℕ) [n.AtLeastTwo] (f : 𝔸) :
    C ((OfNat.ofNat n : K)⁻¹) * ((OfNat.ofNat n : 𝔸) * f) = f := by
  rw [← mul_assoc, ← map_ofNat (C (R := K)) n, ← map_mul, inv_mul_cancel₀ (OfNat.ofNat_ne_zero n),
    map_one, one_mul]

variable (K) in
theorem Dq_E2 : Dq (E2 K) = C ((12 : K)⁻¹) * (E2 K ^ 2 - E4 K) := by
  rw [← ramanujan_E2 K, C_inv_ofNat_mul]

variable (K) in
theorem Dq_E4 : Dq (E4 K) = C ((3 : K)⁻¹) * (E2 K * E4 K - E6 K) := by
  rw [← ramanujan_E4 K, C_inv_ofNat_mul]

variable (K) in
theorem Dq_E6 : Dq (E6 K) = C ((2 : K)⁻¹) * (E2 K * E6 K - E4 K ^ 2) := by
  rw [← ramanujan_E6 K, C_inv_ofNat_mul]

variable (K) in
/-- the three Eisenstein series -/
def SE : Set 𝔸 := {E2 K, E4 K, E6 K}

theorem E2_mem_SE : E2 K ∈ SE K := by simp [SE]
theorem E4_mem_SE : E4 K ∈ SE K := by simp [SE]
theorem E6_mem_SE : E6 K ∈ SE K := by simp [SE]

/-- `{E2, E4, E6}` is closed under `d/dx` up to algebraicity over `K[x]` (Ramanujan) -/
theorem SE_closed : ∀ x ∈ SE K, HT.Cl (SE K) (HT.dq x) := by
  intro x hx
  simp only [SE, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  have h2 : HT.Cl (SE K) (E2 K) := HT.Cl.of_mem E2_mem_SE
  have h4 : HT.Cl (SE K) (E4 K) := HT.Cl.of_mem E4_mem_SE
  have h6 : HT.Cl (SE K) (E6 K) := HT.Cl.of_mem E6_mem_SE
  rcases hx with rfl | rfl | rfl
  · refine Cl.dq_of_Dq ?_
    rw [Dq_E2]
    exact HT.Cl.mul (Cl.C _ _) (Cl.sub (HT.Cl.pow h2 2) h4)
  · refine Cl.dq_of_Dq ?_
    rw [Dq_E4]
    exact HT.Cl.mul (Cl.C _ _) (Cl.sub (HT.Cl.mul h2 h4) h6)
  · refine Cl.dq_of_Dq ?_
    rw [Dq_E6]
    exact HT.Cl.mul (Cl.C _ _) (Cl.sub (HT.Cl.mul h2 h6) (HT.Cl.pow h4 2))

theorem SE_finite : (SE K).Finite := by
  unfold SE
  exact Set.toFinite _

/-- everything algebraic over `K[x][E2, E4, E6]` is differentially algebraic -/
theorem DA.of_SE {f : 𝔸} (h : HT.Cl (SE K) f) : DA f := DA.of_closed SE_finite SE_closed h

theorem DA_E2 : DA (E2 K) := DA.of_SE (HT.Cl.of_mem E2_mem_SE)
theorem DA_E4 : DA (E4 K) := DA.of_SE (HT.Cl.of_mem E4_mem_SE)
theorem DA_E6 : DA (E6 K) := DA.of_SE (HT.Cl.of_mem E6_mem_SE)

variable (K) in
/-- the generators of `𝔔`: the series `E2(x^m)`, `E4(x^m)`, `E6(x^m)`, `m ≥ 1` -/
def SQ : Set 𝔸 :=
  {f | ∃ (m : ℕ) (hm : m ≠ 0), f = PowerSeries.expand m hm (E2 K) ∨
        f = PowerSeries.expand m hm (E4 K) ∨ f = PowerSeries.expand m hm (E6 K)}

theorem E2m_mem (m : ℕ) (hm : m ≠ 0) : PowerSeries.expand m hm (E2 K) ∈ SQ K := ⟨m, hm, Or.inl rfl⟩
theorem E4m_mem (m : ℕ) (hm : m ≠ 0) : PowerSeries.expand m hm (E4 K) ∈ SQ K :=
  ⟨m, hm, Or.inr (Or.inl rfl)⟩
theorem E6m_mem (m : ℕ) (hm : m ≠ 0) : PowerSeries.expand m hm (E6 K) ∈ SQ K :=
  ⟨m, hm, Or.inr (Or.inr rfl)⟩

theorem DA_of_mem_SQ : ∀ f ∈ SQ K, DA f := by
  rintro f ⟨m, hm, rfl | rfl | rfl⟩
  · exact DA.expand m hm DA_E2
  · exact DA.expand m hm DA_E4
  · exact DA.expand m hm DA_E6

/-- **Claim 2 of `thm:quasimod`, ring form.**  A power series algebraic over `K[x][E_i(x^m)]` is differentially
algebraic over `K[x]`. -/
theorem DA_of_cl_SQ {y : 𝔸} (h : HT.Cl (SQ K) y) : DA y := DA.of_cl DA_of_mem_SQ h

/-- a hypertranscendental series is not algebraic over `K[x][E_i(x^m)]` -/
theorem not_cl_SQ {U : 𝔸} (hU : HT.Hypertranscendental U) : ¬ HT.Cl (SQ K) U := fun h => DA_of_cl_SQ h hU

theorem algMap_poly (p : Polynomial K) : algebraMap (Polynomial K) 𝔸 p = (p : 𝔸) := by
  rw [PowerSeries.algebraMap_apply', Algebra.algebraMap_self, PowerSeries.map_id]
  rfl

theorem const_mem_adjoin (s : Set 𝔸) (c : K) : C c ∈ Algebra.adjoin (Polynomial K) s := by
  have := Subalgebra.algebraMap_mem (Algebra.adjoin (Polynomial K) s) (Polynomial.C c)
  rwa [algMap_poly, Polynomial.coe_C] at this

/-- **Claim 1 of `thm:quasimod`, ring form.**  The ring `K[x][E_i(x^m)]` is stable under `x d/dx`. -/
theorem SQ_stable {y : 𝔸} (h : y ∈ Algebra.adjoin (Polynomial K) (SQ K)) :
    Dq y ∈ Algebra.adjoin (Polynomial K) (SQ K) := by
  induction h using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨m, hm, rfl | rfl | rfl⟩ := hx
    · rw [Dq_expand, Dq_E2, map_mul, expand_C, map_sub, map_pow]
      exact mul_mem (natCast_mem _ m) (mul_mem (const_mem_adjoin _ _)
        (sub_mem (pow_mem (Algebra.subset_adjoin (E2m_mem m hm)) 2)
          (Algebra.subset_adjoin (E4m_mem m hm))))
    · rw [Dq_expand, Dq_E4, map_mul, expand_C, map_sub, map_mul]
      exact mul_mem (natCast_mem _ m) (mul_mem (const_mem_adjoin _ _)
        (sub_mem (mul_mem (Algebra.subset_adjoin (E2m_mem m hm))
            (Algebra.subset_adjoin (E4m_mem m hm)))
          (Algebra.subset_adjoin (E6m_mem m hm))))
    · rw [Dq_expand, Dq_E6, map_mul, expand_C, map_sub, map_mul, map_pow]
      exact mul_mem (natCast_mem _ m) (mul_mem (const_mem_adjoin _ _)
        (sub_mem (mul_mem (Algebra.subset_adjoin (E2m_mem m hm))
            (Algebra.subset_adjoin (E6m_mem m hm)))
          (pow_mem (Algebra.subset_adjoin (E4m_mem m hm)) 2)))
  | algebraMap p =>
    have : Dq (algebraMap (Polynomial K) 𝔸 p)
        = algebraMap (Polynomial K) 𝔸 (Polynomial.X * Polynomial.derivative p) := by
      rw [algMap_poly, algMap_poly, Polynomial.coe_mul, Polynomial.coe_X]
      unfold Dq
      congr 1
      exact PowerSeries.derivative_coe _
    rw [this]; exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [Dq_add]; exact add_mem hx hy
  | mul x y hx hy hx' hy' => rw [Dq_mul]; exact add_mem (mul_mem hx' hy) (mul_mem hx hy')

end

end HT.UN
#print axioms HT.UN.DA_E2
#print axioms HT.UN.DA_E4
#print axioms HT.UN.DA_E6
#print axioms HT.UN.DA_of_cl_SQ
#print axioms HT.UN.SQ_stable
