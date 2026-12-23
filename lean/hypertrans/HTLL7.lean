import HTUN5
import HTLL5

/-!
# HTLL7: differential algebraicity is stable under substitution of an algebraic series

If `r` has `r(0)=0`, a unit linear coefficient, and `r`, `dq r` algebraic over `ℚ[x]`, then
`f` DA implies `f(r)` DA.
-/

namespace LL

open PowerSeries

noncomputable section

local notation "𝔸" => PowerSeries ℚ

lemma subst_inj {r : 𝔸} (hr : constantCoeff r = 0) (hu : IsUnit (coeff 1 r)) :
    Function.Injective (fun f : 𝔸 => PowerSeries.subst r f) := by
  have hS : HasSubst r := HasSubst.of_constantCoeff_zero' hr
  have hr' : constantCoeff (r.substInvOfIsUnit hu) = 0 := by simp
  have hS' : HasSubst (r.substInvOfIsUnit hu) := HasSubst.of_constantCoeff_zero' hr'
  have e : PowerSeries.subst (r.substInvOfIsUnit hu) r = X := PowerSeries.subst_substInvOfIsUnit_right r hr hu
  intro f g h
  have h2 := congrArg (fun t => PowerSeries.subst (r.substInvOfIsUnit hu) t) h
  simp only [PowerSeries.subst_comp_subst_apply hS hS', e, PowerSeries.subst_X hS'] at h2
  simpa [PowerSeries.subst_X hS'] using h2

theorem DA_subst {r : 𝔸} (hr : constantCoeff r = 0) (hu : IsUnit (coeff 1 r))
    (hrc : HT.Cl (∅ : Set 𝔸) r) (hdr : HT.Cl (∅ : Set 𝔸) (HT.dq r)) {f : 𝔸}
    (hf : HT.UN.DA f) : HT.UN.DA (PowerSeries.subst r f) := by
  have hS : HasSubst r := HasSubst.of_constantCoeff_zero' hr
  obtain ⟨s, hs, hd, hfs⟩ := hf.exists_closed
  set σ : 𝔸 →ₐ[ℚ] 𝔸 := PowerSeries.substAlgHom hS with hσ
  have hσe : ∀ g : 𝔸, σ g = PowerSeries.subst r g := fun g => by
    rw [hσ, PowerSeries.coe_substAlgHom]
  set s' : Set 𝔸 := insert r ((fun g => PowerSeries.subst r g) '' s) with hs'
  have hrs : r ∈ Algebra.adjoin (Polynomial ℚ) s' := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hmemp : ∀ p : Polynomial ℚ, σ (algebraMap (Polynomial ℚ) 𝔸 p) ∈ Algebra.adjoin (Polynomial ℚ) s' := by
    intro p
    have h1 : algebraMap (Polynomial ℚ) 𝔸 p = Polynomial.aeval (X : 𝔸) p := by
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add, hp, hq, map_add]
      | monomial n c =>
        simp only [PowerSeries.algebraMap_apply', Polynomial.coe_monomial, Polynomial.aeval_monomial,
          Algebra.algebraMap_self, PowerSeries.map_id, id_eq]
        ext m
        simp [PowerSeries.coeff_monomial, coeff_X_pow, coeff_C_mul]
    have h2 : σ (Polynomial.aeval (X : 𝔸) p) = Polynomial.aeval r p := by
      rw [← Polynomial.aeval_algHom_apply, hσe, PowerSeries.subst_X hS]
    rw [h1, h2]
    have h3 : Polynomial.aeval r p ∈ Algebra.adjoin ℚ ({r} : Set 𝔸) := Polynomial.aeval_mem_adjoin_singleton ℚ r
    have h4 : Algebra.adjoin ℚ ({r} : Set 𝔸) ≤ (Algebra.adjoin (Polynomial ℚ) s').restrictScalars ℚ :=
      Algebra.adjoin_le (by simpa using hrs)
    exact h4 h3
  have hmem : ∀ y ∈ Algebra.adjoin (Polynomial ℚ) s, σ y ∈ Algebra.adjoin (Polynomial ℚ) s' := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨x, hx, (hσe x).symm⟩)
    | algebraMap p => exact hmemp p
    | add x y _ _ h h' => rw [map_add]; exact add_mem h h'
    | mul x y _ _ h h' => rw [map_mul]; exact mul_mem h h'
  let φ : Algebra.adjoin (Polynomial ℚ) s →+* Algebra.adjoin (Polynomial ℚ) s' :=
    ((σ : 𝔸 →+* 𝔸).comp (algebraMap (Algebra.adjoin (Polynomial ℚ) s) 𝔸)).codRestrict
      (Algebra.adjoin (Polynomial ℚ) s') fun x => hmem _ x.2
  have hinj : Function.Injective φ := by
    intro x y hxy
    have h1 : σ (x : 𝔸) = σ (y : 𝔸) := congrArg Subtype.val hxy
    rw [hσe, hσe] at h1
    exact Subtype.ext (subst_inj hr hu h1)
  have transfer : ∀ {y : 𝔸}, HT.Cl s y → HT.Cl s' (σ y) := fun {y} h =>
    IsAlgebraic.ringHom_of_comp_eq φ σ h hinj rfl
  have hdq : ∀ g : 𝔸, HT.dq (σ g) = σ (HT.dq g) * HT.dq r := fun g => by
    rw [hσe, hσe]
    exact PowerSeries.derivative_subst ℚ hS
  refine HT.UN.DA.of_closed (s := s') (hs.image _ |>.insert r) ?_ ?_
  · intro x hx
    rcases hx with rfl | ⟨g, hg, rfl⟩
    · exact HT.Cl.mono (Set.empty_subset _) hdr
    · show HT.Cl s' (HT.dq (PowerSeries.subst r g))
      rw [← hσe, hdq]
      exact (transfer (hd g hg)).mul (HT.Cl.mono (Set.empty_subset _) hdr)
  · rw [← hσe]; exact transfer hfs

end

end LL
