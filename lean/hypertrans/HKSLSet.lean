import HKSLSign
import HKSLMulti

/-!
# Symmetric generating sets

`set_of_core`: a group of matrices of size `11 + r` that contains the core and the matrices `Pm`, and has a finite generating
set of matrices with a suitable first row, has a finite symmetric generating SET whose cogrowth satisfies the criterion.
-/

namespace HS

open Finset HK Matrix

noncomputable section

variable {r : ℕ}

/-- The first index. -/
def i0 : Fin (7 + (4 + r)) := Fin.castAdd (4 + r) 0
/-- The indices 7, 8, 9, 10. -/
def jj (j : Fin 4) : Fin (7 + (4 + r)) := Fin.natAdd 7 (Fin.castAdd r j)

/-- The condition on the first row. -/
def Good7 (A : Mt (7 + (4 + r))) : Prop :=
  (∃ c : Fin 7, A i0 (Fin.castAdd (4 + r) c) ≠ 0) ∧ (∀ j, A i0 (jj j) ≠ 0) ∧
    ∀ i j, (A i0 (jj i)).natAbs = (A i0 (jj j)).natAbs → i = j

lemma Good7.free {A : Mt (7 + (4 + r))} (hA : Good7 A) {k l : Kg} (h : A * Pm r k = Pm r l * A) : k = 1 := by
  obtain ⟨⟨c, hc⟩, h1, h2⟩ := hA
  have e1 : ∀ j, (Pm r l * A) i0 j = (PP l).det * A i0 j := by
    intro j
    rw [Pm_apply, i0, dsum_mul_l, sum_eq_single 0]
    · rw [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one]
    · intro b _ hb; rw [Matrix.smul_apply, one_apply_ne hb.symm, smul_zero, zero_mul]
    · intro h; exact absurd (mem_univ _) h
  have e2 : (PP k).det = (PP l).det := by
    have := congrFun (congrFun h i0) (Fin.castAdd (4 + r) c)
    rw [e1, Pm_apply, mul_dsum_l, sum_eq_single c] at this
    · rw [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, mul_comm] at this
      exact mul_right_cancel₀ hc this
    · intro b _ hb; rw [Matrix.smul_apply, one_apply_ne hb, smul_zero, mul_zero]
    · intro h; exact absurd (mem_univ _) h
  have e3 : ∀ j, ∑ i, A i0 (jj i) * PP k i j = A i0 (jj j) * (PP l).det := by
    intro j
    have := congrFun (congrFun h i0) (jj j)
    rw [e1, Pm_apply, jj, mul_dsum_r, Fin.sum_univ_add] at this
    simp only [dsum_ll, dsum_rl, mul_zero, sum_const_zero, add_zero] at this
    rw [mul_comm]; exact this
  obtain ⟨h3, h4⟩ := PP_scalar h1 h2 (det_PP l) e3
  refine PP_one_of h3 fun j => ?_
  rw [h4, ← e2, det_scalar h3 h4]
  rcases det_PP l with h | h <;> rw [h] <;> norm_num

variable {L : Type*} [Group L] [DecidableEq L]

theorem set_of_core (v : L →* Mt (7 + (4 + r))) (hv : Function.Injective v) {y : Lt → L} (hy : IsCore y)
    (hyv : ∀ a, v (y a) = dsum (M7 a) 1) (κ : Kg →* L) (hκv : ∀ k, v (κ k) = Pm r k) (z : L) (hz : Good7 (v z))
    (G : Finset L) (hG : ∀ g ∈ G, Good7 (v (z * g))) (hc : Subgroup.closure (G : Set L) = ⊤) :
    ∃ S : Finset L, (∀ g ∈ S, g⁻¹ ∈ S) ∧ Subgroup.closure (S : Set L) = ⊤ ∧
      ∀ j, cogrowth S (8 * j + 5) ≡ 2 ^ 11 * cnt j [MOD 2 ^ 12] := by
  have hfree : ∀ x, Good7 (v x) → Free κ x := by
    intro x hx k l e
    have := congrArg v e
    rw [map_mul, map_mul, hκv, hκv] at this
    exact hx.free this
  have hκ : Function.Injective κ := by
    refine (injective_iff_map_eq_one κ).2 fun k hk => hfree z hz k 1 ?_
    rw [hk, map_one, mul_one, one_mul]
  -- the letters of the first kind
  let d : HH →* L := κ.comp iH
  have hcomm : ∀ a k, Commute (y a) (κ k) := by
    intro a k
    apply hv
    rw [map_mul, map_mul, hyv, hκv, Pm_apply, dsum_smul_comm]
  have hprod : ∀ u : List Lt, v (u.map y).prod = dsum (u.map M7).prod 1 := by
    intro u
    induction u with
    | nil => exact (map_one v).trans dsum_one.symm
    | cons a u ih => rw [List.map_cons, List.prod_cons, map_mul, ih, hyv, dsum_mul, one_mul, List.map_cons, List.prod_cons]
  have hd1 : ∀ (u : List Lt) (h : HH), (u.map y).prod * d h = 1 → h = 1 := by
    intro u h e
    have e1 := congrArg v e
    rw [map_mul, map_one, hprod] at e1
    change _ * v (κ (iH h)) = 1 at e1
    rw [hκv, Pm_apply, dsum_mul, one_mul, dsum_eq_one, dsum_eq_one] at e1
    exact iH_one e1.2.1
  have hd : ∀ a h, Commute (y a) (d h) := fun a h => hcomm a _
  let s : Dc → L := dec y d
  have hinj : Function.Injective s := hy.dec_injective hd hd1
  -- block diagonal elements
  let Z : Subgroup L :=
    { carrier := {g | UR (v g) ∧ UR (v g⁻¹)}
      one_mem' := by
        have : UR (v (1 : L)) := by rw [map_one, ← dsum_one]; exact UR_dsum _ _
        exact ⟨this, by rwa [inv_one]⟩
      mul_mem' := fun {a b} ha hb => ⟨by rw [map_mul]; exact ha.1.mul hb.1, by
        rw [_root_.mul_inv_rev, map_mul]; exact hb.2.mul ha.2⟩
      inv_mem' := fun {a} ha => ⟨ha.2, by rw [inv_inv]; exact ha.1⟩ }
  have hZy : ∀ a, y a ∈ Z := fun a => ⟨by rw [hyv]; exact UR_dsum _ _, by rw [← hy.inv, hyv]; exact UR_dsum _ _⟩
  have hZκ : ∀ k, κ k ∈ Z := fun k => ⟨by rw [hκv]; exact UR_dsum _ _, by rw [← map_inv, hκv]; exact UR_dsum _ _⟩
  have hZs : ∀ i, s i ∈ Z := fun i => Z.mul_mem (hZy _) (hZκ _)
  have hZG : ∀ x, Good7 (v x) → x ∉ Z := fun x hx h => hx.2.1 0 (h.1 0 (Fin.castAdd r 0))
  have hs : ∀ i, ∃ e : Kg ≃ Kg, ∀ k, s i * κ k = κ (e k) * s i := by
    intro i
    refine ⟨(MulAut.conj (iH (hpart i))).toEquiv, fun k => ?_⟩
    change y (und i) * κ (iH (hpart i)) * κ k = κ (iH (hpart i) * k * (iH (hpart i))⁻¹) * (y (und i) * κ (iH (hpart i)))
    rw [← mul_assoc _ (y (und i)), ← (hcomm _ _).eq, mul_assoc, mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel_right]
  -- the letters of the second kind
  let X₁ : Finset L := insert z (G.image (z * ·))
  have hX₁ : ∀ x ∈ X₁, Good7 (v x) := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact hz
    · obtain ⟨g, hg, rfl⟩ := mem_image.1 hx
      exact hG g hg
  let X₀ : Finset L := X₁ ∪ X₁.image (·⁻¹)
  have hX₀ : ∀ x ∈ X₀, x ∈ X₁ ∨ x⁻¹ ∈ X₁ := by
    intro x hx
    rcases mem_union.1 hx with hx | hx
    · exact .inl hx
    · obtain ⟨g, hg, rfl⟩ := mem_image.1 hx
      exact .inr (by rwa [inv_inv])
  have hX₀i : ∀ x ∈ X₀, x⁻¹ ∈ X₀ := by
    intro x hx
    rcases hX₀ x hx with h | h
    · exact mem_union_right _ (mem_image_of_mem _ h)
    · exact mem_union_left _ h
  have hf : ∀ x ∈ X₀, Free κ x := by
    intro x hx
    rcases hX₀ x hx with h | h
    · exact hfree x (hX₁ x h)
    · have := (hfree _ (hX₁ _ h)).inv κ hκ
      rwa [inv_inv] at this
  have hXZ : ∀ x ∈ XX κ X₀, x ∉ Z := by
    intro x hx hxZ
    obtain ⟨x', hx', k, l, rfl⟩ := mem_XX.1 hx
    have h1 : x' ∈ Z := (Z.mul_mem_cancel_left (hZκ k)).1 ((Z.mul_mem_cancel_right (hZκ l)).1 hxZ)
    rcases hX₀ x' hx' with h | h
    · exact hZG _ (hX₁ _ h) h1
    · exact hZG _ (hX₁ _ h) (Z.inv_mem h1)
  have hsub : X₀ ⊆ XX κ X₀ := fun x hx => mem_XX.2 ⟨x, hx, 1, 1, by rw [map_one, one_mul, mul_one]⟩
  refine ⟨univ.image s ∪ XX κ X₀, ?_, ?_, fun j => ?_⟩
  · intro g hg
    rcases mem_union.1 hg with hg | hg
    · obtain ⟨x, _, rfl⟩ := mem_image.1 hg
      refine mem_union_left _ ?_
      change (dec y d x)⁻¹ ∈ _
      rw [hy.dec_inv hd]
      exact mem_image_of_mem s (mem_univ _)
    · obtain ⟨x, hx, k, l, rfl⟩ := mem_XX.1 hg
      refine mem_union_right _ (mem_XX.2 ⟨x⁻¹, hX₀i x hx, l⁻¹, k⁻¹, ?_⟩)
      rw [map_inv, map_inv, _root_.mul_inv_rev, _root_.mul_inv_rev, mul_assoc]
  · rw [eq_top_iff, ← hc, Subgroup.closure_le]
    have hm : ∀ x ∈ X₁, x ∈ Subgroup.closure ((univ.image s ∪ XX κ X₀ : Finset L) : Set L) := fun x hx =>
      Subgroup.subset_closure (mem_coe.2 (mem_union_right _ (hsub (mem_union_left _ hx))))
    intro g hg
    refine (Subgroup.mul_mem_cancel_left _ (hm z (mem_insert_self _ _))).1 (hm (z * g) ?_)
    exact mem_insert_of_mem (mem_image_of_mem _ hg)
  · have hdis : Disjoint (univ.image s) (XX κ X₀) := by
      rw [disjoint_left]
      intro g hg hg'
      obtain ⟨x, _, rfl⟩ := mem_image.1 hg
      exact hXZ _ hg' (hZs x)
    have h1 : el (fun g : (univ.image s ∪ XX κ X₀ : Finset L) => (g : L)) = el (Sum.elim s fun x : XX κ X₀ => (x : L)) := by
      rw [el, el, Fintype.sum_sum_type]
      refine (sum_coe_sort (univ.image s ∪ XX κ X₀) fun g => (sg g : MonoidAlgebra ℤ L)).trans ?_
      rw [sum_union hdis, sum_image fun a _ b _ h => hinj h]
      congr 1
      exact (sum_coe_sort (XX κ X₀) fun g => (sg g : MonoidAlgebra ℤ L)).symm
    rw [cogrowth_eq_wc, wc_congr h1]
    refine Nat.ModEq.trans ((wc_cosets s hκ hs Z hZs hf hXZ _).of_dvd ?_) (hy.wc_dec hd hd1 j)
    rw [card_Kg]; norm_num

end

end HS

#print axioms HS.set_of_core
