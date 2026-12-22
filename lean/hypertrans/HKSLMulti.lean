import HKSLRing
import Mathlib.Data.Multiset.Fintype
import Mathlib.GroupTheory.Finiteness

/-!
# Symmetric generating multisets

`multi_of_core`: every finitely generated group that contains the core has a finite symmetric generating multiset whose
cogrowth satisfies the criterion.
-/

namespace HS

open Finset HK

noncomputable section

/-- The number of words of length `n` with product 1 over the multiset `S`; equal elements are different letters. -/
def cogrowthM {L : Type*} [Group L] [DecidableEq L] (S : Multiset L) (n : ℕ) : ℕ :=
  Fintype.card {w : Fin n → S // (List.ofFn fun i => ((w i).1 : L)).prod = 1}

variable {L : Type*} [Group L] [DecidableEq L]

lemma wc_congr {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {s : ι → L} {t : κ → L}
    (h : el s = el t) (n : ℕ) : wc s n = wc t n := by
  have := wc_eq_tr s n
  rw [h, ← wc_eq_tr] at this
  exact_mod_cast this

lemma el_val {ι : Type*} [Fintype ι] (s : ι → L) : el s = ((univ.val.map s).map sg).sum := by
  rw [Multiset.map_map]; rfl

theorem cogrowthM_map {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → L) (n : ℕ) :
    cogrowthM (univ.val.map s) n = wc s n := by
  classical
  have h1 : cogrowthM (univ.val.map s) n = wc (fun x : (univ.val.map s : Multiset L) => (x.1 : L)) n := card_fun _ n
  rw [h1]
  refine wc_congr ?_ n
  rw [el_val, el_val]
  congr 2
  exact Multiset.map_univ_coe _

lemma und_dinv (x : Dc) : und (dinv x) = linv (und x) := by rcases x with i | ⟨⟨k, e⟩, h⟩ <;> rfl

/-- A family closed under inversion gives a symmetric multiset. -/
lemma sym_val {ι : Type*} [Fintype ι] (s : ι → L) (e : ι ≃ ι) (h : ∀ i, (s i)⁻¹ = s (e i)) :
    (univ.val.map s).map (·⁻¹) = univ.val.map s := by
  rw [Multiset.map_map]
  have h1 : univ.val.map e = univ.val := congrArg Finset.val (Finset.map_univ_equiv e)
  calc _ = univ.val.map (s ∘ e) := Multiset.map_congr rfl fun i _ => h i
    _ = (univ.val.map e).map s := (Multiset.map_map _ _ _).symm
    _ = _ := by rw [h1]

lemma multi_aux {κ : Type*} [Fintype κ] [DecidableEq κ] {y : Lt → L} (hy : IsCore y) (t : κ → L) (e : κ ≃ κ)
    (ht : ∀ i, (t i)⁻¹ = t (e i)) (hc : Subgroup.closure (Set.range t) = ⊤) (M : ℕ) [NeZero M] :
    ∃ S : Multiset L, S.map (·⁻¹) = S ∧ Subgroup.closure {g | g ∈ S} = ⊤ ∧
      ∀ n, cogrowthM S n ≡ wc (fun x : Dc => y (und x)) n [MOD M] := by
  let s : Dc ⊕ κ × Fin M → L := Sum.elim (fun x => y (und x)) fun x => t x.1
  let e₀ : Dc ≃ Dc := ⟨dinv, dinv, dinv_dinv, dinv_dinv⟩
  refine ⟨univ.val.map s, ?_, ?_, fun n => ?_⟩
  · refine sym_val s (e₀.sumCongr (e.prodCongr (Equiv.refl _))) ?_
    rintro (x | ⟨x, i⟩)
    · change (y (und x))⁻¹ = y (und (dinv x))
      rw [und_dinv, hy.inv]
    · exact ht x
  · rw [eq_top_iff, ← hc]
    refine Subgroup.closure_mono ?_
    rintro _ ⟨x, rfl⟩
    exact Multiset.mem_map.2 ⟨.inr (x, 0), mem_univ_val _, rfl⟩
  · rw [cogrowthM_map]
    exact wc_copies _ t M _

theorem multi_of_core [Group.FG L] {y : Lt → L} (hy : IsCore y) :
    ∃ S : Multiset L, S.map (·⁻¹) = S ∧ Subgroup.closure {g | g ∈ S} = ⊤ ∧
      ∀ j, cogrowthM S (8 * j + 5) ≡ 2 ^ 13 * cnt j [MOD 2 ^ 14] := by
  obtain ⟨X, hX⟩ : (⊤ : Subgroup L).FG := Group.fg_def.1 inferInstance
  obtain ⟨S, h1, h2, h3⟩ := multi_aux hy (Sum.elim (fun x : X => (x : L)) fun x : X => (x : L)⁻¹) (Equiv.sumComm X X)
    (by rintro (x | x); exacts [rfl, inv_inv _])
    (by
      rw [eq_top_iff, ← hX]
      exact Subgroup.closure_mono fun x hx => ⟨.inl ⟨x, hx⟩, rfl⟩) (2 ^ 14)
  exact ⟨S, h1, h2, fun j => (h3 _).trans (hy.wc_four j)⟩

end

end HS

#print axioms HS.multi_of_core
