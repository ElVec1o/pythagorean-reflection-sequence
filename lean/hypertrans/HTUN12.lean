import HTUN11

/-!
# HTUN12: prolonging a dependence relation (blueprint L23)

If a finite family `g : Fin r → K⟦X⟧` is not differentially independent, there are an index `i₀` and a
number `M` such that for every `n` the series `dq^[n] (g i₀)` is algebraic over `K[X]` and the set
`T n` of the derivatives `dq^[k] (g i)`, `i ≠ i₀`, `k ≤ M + n`, and `dq^[k] (g i₀)`, `k < M`.
-/

namespace HT.UN

open Polynomial

noncomputable section

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [CharZero K]

local notation "𝔸" => PowerSeries K

/-- the set `T n` of the blueprint -/
def Tset {r : ℕ} (g : Fin r → 𝔸) (i₀ : Fin r) (M n : ℕ) : Set 𝔸 :=
  {y | (∃ i k, i ≠ i₀ ∧ k ≤ M + n ∧ y = HT.dq^[k] (g i)) ∨ (∃ k, k < M ∧ y = HT.dq^[k] (g i₀))}

theorem Tset_mono {r : ℕ} (g : Fin r → 𝔸) (i₀ : Fin r) (M : ℕ) {a b : ℕ} (h : a ≤ b) :
    Tset g i₀ M a ⊆ Tset g i₀ M b := by
  rintro y (⟨i, k, hi, hk, rfl⟩ | ⟨k, hk, rfl⟩)
  · exact Or.inl ⟨i, k, hi, by omega, rfl⟩
  · exact Or.inr ⟨k, hk, rfl⟩

theorem algMap_inj : Function.Injective (algebraMap K[X] 𝔸) := fun p q hpq => by
  rw [PowerSeries.algebraMap_apply', PowerSeries.algebraMap_apply', Algebra.algebraMap_self,
    PowerSeries.map_id] at hpq
  exact Polynomial.coe_injective K hpq

theorem prolong {r : ℕ} {g : Fin r → 𝔸} (h : ¬ HT.DiffIndep g) :
    ∃ (i₀ : Fin r) (M : ℕ), ∀ n, HT.Cl (Tset g i₀ M n) (HT.dq^[n] (g i₀)) := by
  rw [diffIndep_iff] at h
  rcases Nat.eq_zero_or_pos r with hr | hr
  · exfalso
    subst hr
    apply h
    haveI : IsEmpty (Fin 0 × ℕ) := ⟨fun p => p.1.elim0⟩
    exact algebraicIndependent_empty_type_iff.mpr algMap_inj
  set x : ℕ → 𝔸 := fun k => HT.dq^[k / r] (g ⟨k % r, Nat.mod_lt _ hr⟩) with hx
  have hex : ∃ k, HT.Cl (x '' Set.Iio k) (x k) := by
    by_contra hcon
    push Not at hcon
    apply h
    have h1 := indep_of_prefix x hcon
    let f : Fin r × ℕ → ℕ := fun p => p.2 * r + p.1
    have hdiv : ∀ p : Fin r × ℕ, f p / r = p.2 := fun p => by
      show (p.2 * r + p.1) / r = p.2
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt p.1.2, zero_add]
    have hmod : ∀ p : Fin r × ℕ, f p % r = p.1 := fun p => by
      show (p.2 * r + p.1) % r = p.1
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.1.2]
    have hinj : Function.Injective f := fun p q hpq => by
      have h1 := hdiv p
      have h2 := hmod p
      rw [hpq, hdiv q] at h1
      rw [hpq, hmod q] at h2
      exact Prod.ext (Fin.ext h2.symm) h1.symm
    have e : ∀ p : Fin r × ℕ, x (f p) = HT.dq^[p.2] (g p.1) := by
      intro p
      show HT.dq^[f p / r] (g ⟨f p % r, _⟩) = _
      rw [hdiv p]
      exact congrArg (fun i => HT.dq^[p.2] (g i)) (Fin.ext (hmod p))
    have h2 := h1.comp f hinj
    have h3 : (x ∘ f) = fun p : Fin r × ℕ => HT.dq^[p.2] (g p.1) := funext e
    rwa [h3] at h2
  obtain ⟨k, hk⟩ := hex
  set i₀ : Fin r := ⟨k % r, Nat.mod_lt _ hr⟩ with hi₀
  set M : ℕ := k / r with hM
  refine ⟨i₀, M, ?_⟩
  have hsub : x '' Set.Iio k ⊆ Tset g i₀ M 0 := by
    rintro _ ⟨j, hj, rfl⟩
    have hj' : j < k := hj
    by_cases hji : (⟨j % r, Nat.mod_lt _ hr⟩ : Fin r) = i₀
    · right
      refine ⟨j / r, ?_, ?_⟩
      · have hle : j / r ≤ k / r := Nat.div_le_div_right hj'.le
        by_contra hnot
        have hd : j / r = k / r := le_antisymm hle (not_lt.1 hnot)
        have hm : j % r = k % r := congrArg Fin.val hji
        have e1 := Nat.div_add_mod j r
        have e2 := Nat.div_add_mod k r
        rw [hd, hm] at e1
        have : j = k := e1.symm.trans e2
        omega
      · show HT.dq^[j / r] (g ⟨j % r, _⟩) = _
        rw [hji]
    · left
      refine ⟨⟨j % r, Nat.mod_lt _ hr⟩, j / r, hji, ?_, rfl⟩
      have := Nat.div_le_div_right (c := r) hj'.le
      omega
  have hM0 : HT.Cl (Tset g i₀ M 0) (HT.dq^[M] (g i₀)) := HT.Cl.mono hsub hk
  have hdq : ∀ n, ∀ y ∈ Tset g i₀ M n, HT.Cl (Tset g i₀ M (n + 1)) (HT.dq y) := by
    rintro n y (⟨i, k', hi, hk', rfl⟩ | ⟨k', hk', rfl⟩)
    · refine HT.Cl.of_mem (Or.inl ⟨i, k' + 1, hi, by omega, ?_⟩)
      exact (Function.iterate_succ_apply' _ _ _).symm
    · rw [← Function.iterate_succ_apply' HT.dq k']
      by_cases h1 : k' + 1 < M
      · exact HT.Cl.of_mem (Or.inr ⟨k' + 1, h1, rfl⟩)
      · have h2 : k'.succ = M := by omega
        rw [h2]
        exact HT.Cl.mono (Tset_mono g i₀ M (Nat.zero_le _)) hM0
  have hd : ∀ d, HT.Cl (Tset g i₀ M (M + d)) (HT.dq^[M + d] (g i₀)) := by
    intro d
    induction d with
    | zero => exact HT.Cl.mono (Tset_mono g i₀ M (Nat.zero_le _)) hM0
    | succ d ih =>
      have := Cl.dq2 (Tset_mono g i₀ M (Nat.le_succ (M + d))) (hdq (M + d)) ih
      rw [← Function.iterate_succ_apply' HT.dq (M + d)] at this
      exact this
  intro n
  by_cases hn : n < M
  · exact HT.Cl.of_mem (Or.inr ⟨n, hn, rfl⟩)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hn)
    exact hd d

end

end HT.UN

#print axioms HT.UN.prolong
