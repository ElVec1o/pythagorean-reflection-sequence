import HTUN12

/-!
# HTUN13: multiplying by a differentially algebraic series keeps differential independence

Blueprint L22 (exchange bound, in HTUN11) and L24: if `f : Fin r → K⟦X⟧` is differentially independent and
`m ≠ 0` is differentially algebraic, then `i ↦ m * f i` is differentially independent.
-/

namespace HT.UN

open Polynomial

noncomputable section

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [CharZero K]

local notation "𝔸" => PowerSeries K

/-- the counting step -/
theorem final_count {r : ℕ} (f g : Fin r → 𝔸)
    (hf : AlgebraicIndependent K[X] (fun p : Fin r × ℕ => HT.dq^[p.2] (f p.1))) (i₀ : Fin r) (M : ℕ)
    (S : Set 𝔸) (hS : S.Finite)
    (hC : ∀ N i n, (i ≠ i₀ → n ≤ M + N) → (i = i₀ → n ≤ N) →
      HT.Cl (S ∪ Tset g i₀ M N) (HT.dq^[n] (f i))) : False := by
  classical
  set N : ℕ := hS.toFinset.card + M with hN
  let φ : ((Σ _ : {i : Fin r // i ≠ i₀}, Fin (M + N + 1)) ⊕ Fin (N + 1)) → Fin r × ℕ :=
    Sum.elim (fun a => (a.1.1, (a.2 : ℕ))) (fun n => (i₀, (n : ℕ)))
  have hinj : Function.Injective φ := by
    rintro (⟨⟨i, hi⟩, n⟩ | n) (⟨⟨j, hj⟩, m⟩ | m) h
    · simp only [φ, Sum.elim_inl, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      subst h1
      have := Fin.ext h2
      subst this
      rfl
    · simp only [φ, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h
      exact absurd h.1 hi
    · simp only [φ, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h
      exact absurd h.1.symm hj
    · simp only [φ, Sum.elim_inr, Prod.mk.injEq] at h
      rw [Fin.ext h.2]
  have hF := hf.comp φ hinj
  let ψ : (↥hS.toFinset ⊕ ((Σ _ : {i : Fin r // i ≠ i₀}, Fin (M + N + 1)) ⊕ Fin M)) → 𝔸 :=
    Sum.elim (fun x => (x : 𝔸)) (Sum.elim (fun a => HT.dq^[(a.2 : ℕ)] (g a.1.1))
      (fun k => HT.dq^[(k : ℕ)] (g i₀)))
  have hsub : S ∪ Tset g i₀ M N ⊆ Set.range ψ := by
    rintro y (hy | ⟨i, k, hi, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact ⟨Sum.inl ⟨y, hS.mem_toFinset.2 hy⟩, rfl⟩
    · exact ⟨Sum.inr (Sum.inl ⟨⟨i, hi⟩, ⟨k, by omega⟩⟩), rfl⟩
    · exact ⟨Sum.inr (Sum.inr ⟨k, hk⟩), rfl⟩
  refine not_indep_card ψ (g := (fun p : Fin r × ℕ => HT.dq^[p.2] (f p.1)) ∘ φ) ?_ ?_ hF
  · intro j
    refine HT.Cl.mono hsub (hC N _ _ ?_ ?_)
    · rcases j with ⟨⟨i, hi⟩, n⟩ | n
      · intro _
        have := n.2
        simp only [φ, Sum.elim_inl]
        omega
      · intro h; exact absurd rfl h
    · rcases j with ⟨⟨i, hi⟩, n⟩ | n
      · intro h; exact absurd h hi
      · intro _
        have := n.2
        simp only [φ, Sum.elim_inr]
        omega
  · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    omega

end

end HT.UN

#print axioms HT.UN.final_count
