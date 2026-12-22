import HKSLRow
import HKSLCrit
import HKSLRescale

/-!
# Theorem: `SL(n, ℤ)` and `GL(n, ℤ)` have symmetric generators with hypertranscendental cogrowth

* `SL_multiset`, `GL_multiset`: `n ≥ 7`, a finite symmetric generating multiset;
* `SL_set`, `GL_set`: `n ≥ 11`, a finite symmetric generating set;
* `GL8_27`: a symmetric set of 27 matrices in `GL(8, ℤ)` (it generates a proper subgroup).

`Green a d` is `∑ a n (z / d) ^ n`: with `a` the cogrowth and `d` the number of letters its coefficients are the return
probabilities of the random walk, and it is the Green function at the identity as a function of `z`.
-/

namespace HS

open HK HT Matrix

noncomputable section

/-- `∑ (a n / d ^ n) z ^ n`. -/
def Green (F : Type) [Field F] (a : ℕ → ℕ) (d : ℕ) : PowerSeries F := PowerSeries.mk fun n => (a n : F) / (d : F) ^ n

/-- The cogrowth series and the Green function at the identity are hypertranscendental over every field of
characteristic 0. -/
def Hyper (a : ℕ → ℕ) (d : ℕ) : Prop := ∀ (F : Type) [Field F] [CharZero F],
  Hypertranscendental (PowerSeries.mk fun n => (a n : F)) ∧ Hypertranscendental (Green F a d)

lemma hyper_of {a : ℕ → ℕ} {d : ℕ} (hd : d ≠ 0) (e : ℕ) (h : ∀ j, a (8 * j + 5) ≡ 2 ^ e * cnt j [MOD 2 ^ (e + 1)]) :
    Hyper a d := by
  intro F _ _
  have h1 := criterion F e h
  refine ⟨h1, ?_⟩
  have h2 := ht_rescale (c := (d : F)⁻¹) (inv_ne_zero (Nat.cast_ne_zero.2 hd)) h1
  have : rs (d : F)⁻¹ (PowerSeries.mk fun n => (a n : F)) = Green F a d := by
    ext n
    rw [coeff_rs, Green, PowerSeries.coeff_mk, PowerSeries.coeff_mk, _root_.inv_pow, div_eq_mul_inv, mul_comm]
  rwa [this] at h2

variable {n : ℕ}

lemma ne_empty {L : Type*} [Group L] {T : Set L} (hT : Subgroup.closure T = ⊤) {g : L} (hg : g ≠ 1) : T.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty.1 h, Subgroup.closure_empty] at hT
  exact hg (Subgroup.mem_bot.1 (hT ▸ Subgroup.mem_top g))

lemma E_ne (hn : 2 ≤ n) : ∃ g : SpecialLinearGroup (Fin n) ℤ, g ≠ 1 := by
  have h : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  refine ⟨Ec _ _ h 1, fun e => ?_⟩
  have := congrFun (congrFun (congrArg Subtype.val e) ⟨0, by omega⟩) ⟨1, by omega⟩
  change transvection _ _ (1 : ℤ) _ _ = (1 : Matrix (Fin n) (Fin n) ℤ) _ _ at this
  rw [transvection, Matrix.add_apply, one_apply_ne h, single_apply_same] at this
  norm_num at this

/-- **`SL(n, ℤ)`, `n ≥ 7`, multisets.** -/
theorem SL_multiset (hn : 7 ≤ n) : ∃ S : Multiset (SpecialLinearGroup (Fin n) ℤ), S.map (·⁻¹) = S ∧
    Subgroup.closure {g | g ∈ S} = ⊤ ∧ Hyper (cogrowthM S) S.card := by
  obtain ⟨S, h1, h2, h3⟩ := SL_multi_mod hn
  refine ⟨S, h1, h2, hyper_of ?_ 13 h3⟩
  obtain ⟨g, hg⟩ := E_ne (n := n) (by omega)
  obtain ⟨x, hx⟩ := ne_empty h2 hg
  exact (Multiset.card_pos_iff_exists_mem.2 ⟨x, hx⟩).ne'

/-- **`GL(n, ℤ)`, `n ≥ 7`, multisets.** -/
theorem GL_multiset (hn : 7 ≤ n) : ∃ S : Multiset (GL (Fin n) ℤ), S.map (·⁻¹) = S ∧
    Subgroup.closure {g | g ∈ S} = ⊤ ∧ Hyper (cogrowthM S) S.card := by
  obtain ⟨S, h1, h2, h3⟩ := GL_multi_mod hn
  refine ⟨S, h1, h2, hyper_of ?_ 13 h3⟩
  obtain ⟨g, hg⟩ := E_ne (n := n) (by omega)
  obtain ⟨x, hx⟩ := ne_empty h2 fun e => hg (SpecialLinearGroup.toGL_injective (e.trans (map_one _).symm))
  exact (Multiset.card_pos_iff_exists_mem.2 ⟨x, hx⟩).ne'

/-- **`SL(n, ℤ)`, `n ≥ 11`, sets.** -/
theorem SL_set (hn : 11 ≤ n) : ∃ S : Finset (SpecialLinearGroup (Fin n) ℤ), (∀ g ∈ S, g⁻¹ ∈ S) ∧
    Subgroup.closure (S : Set (SpecialLinearGroup (Fin n) ℤ)) = ⊤ ∧ Hyper (cogrowth S) S.card := by
  obtain ⟨S, h1, h2, h3⟩ := SL_set_mod hn
  refine ⟨S, h1, h2, hyper_of ?_ 11 h3⟩
  obtain ⟨g, hg⟩ := E_ne (n := n) (by omega)
  obtain ⟨x, hx⟩ := ne_empty h2 hg
  exact (Finset.card_pos.2 ⟨x, hx⟩).ne'

/-- **`GL(n, ℤ)`, `n ≥ 11`, sets.** -/
theorem GL_set (hn : 11 ≤ n) : ∃ S : Finset (GL (Fin n) ℤ), (∀ g ∈ S, g⁻¹ ∈ S) ∧
    Subgroup.closure (S : Set (GL (Fin n) ℤ)) = ⊤ ∧ Hyper (cogrowth S) S.card := by
  obtain ⟨S, h1, h2, h3⟩ := GL_set_mod hn
  refine ⟨S, h1, h2, hyper_of ?_ 11 h3⟩
  obtain ⟨g, hg⟩ := E_ne (n := n) (by omega)
  obtain ⟨x, hx⟩ := ne_empty h2 fun e => hg (SpecialLinearGroup.toGL_injective (e.trans (map_one _).symm))
  exact (Finset.card_pos.2 ⟨x, hx⟩).ne'

/-- **27 matrices in `GL(8, ℤ)`.** -/
theorem GL8_27 : T27.card = 27 ∧ (∀ g ∈ T27, g⁻¹ ∈ T27) ∧ Hyper (cogrowth T27) 27 :=
  ⟨T27_mod.1, T27_mod.2.1, hyper_of (by norm_num) 11 T27_mod.2.2⟩

end

end HS

#print axioms HS.SL_multiset
#print axioms HS.GL_multiset
#print axioms HS.SL_set
#print axioms HS.GL_set
#print axioms HS.GL8_27
