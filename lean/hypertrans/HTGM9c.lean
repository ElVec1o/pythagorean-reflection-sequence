import HTGM9b

/-!
# HTGM9c: the growth series of `P_F` as the sum (S)

`growth_sum`: `∑_{p ∈ P_F} x^{ellL p} = ∑_{a ∈ ℤ} P_a (2 U_{a+1} - (G_{a+1} + G_a))`.

Elements with `k ≥ 0` are exactly the `build θ k l u` (`HTGM8.build_inj`, `build_surj`); the reflection of the line
exchanges `k ≥ 0` and `k ≤ 0` and preserves the length (`HTGM6.ellL_refl`); the elements with `k = 0` are counted
twice.  Summing over the left half is `HTGM9.peelB`.
-/

namespace HTGM9

open PowerSeries HTGM HTGM6 HTGM8 Classical

noncomputable section

variable {F : Type} [Group F]

def reflEquiv : PL F ≃ PL F := ⟨reflL, reflL, reflL_reflL, reflL_reflL⟩

/-- the data with `k = 0`, both halves -/
def z0 (q : Hs F × (Bool × Hs F)) : Hs F × Jr F := (q.1, e0 q.2)

theorem z0_inj : Function.Injective (z0 (F := F)) := fun _ _ h =>
  Prod.ext (Prod.mk.inj h).1 (e0_inj (Prod.mk.inj h).2)

variable (A : Type*) [CommRing A]

def tP (p : PL F) : A⟦X⟧ := if 0 ≤ p.g.k then X ^ ellL p else 0
def tN (p : PL F) : A⟦X⟧ := if p.g.k ≤ 0 then X ^ ellL p else 0
def tZ (p : PL F) : A⟦X⟧ := if p.g.k = 0 then X ^ ellL p else 0

variable [Fintype F] (F)

theorem sum_k_nonneg : psum (tP (F := F) A) = psum fun a : ℤ => Us F A (a + 1) * Pv F A a := by
  have hW : LF fun i : Hs F × Jr F => (X : A⟦X⟧) ^ Wt i := LF_pow FB_Wt
  have h1 : psum (tP (F := F) A) = psum fun i : Hs F × Jr F => (X : A⟦X⟧) ^ Wt i := by
    rw [← psum_emb bmap bmap_inj (t := tP (F := F) A) (fun p hp => if_neg (fun hk =>
      hp ⟨(lft p, (p.g.s, p.g.k.toNat, rgt p)), build_surj p hk⟩))]
    exact psum_congr fun i => if_pos (show (0 : ℤ) ≤ ((i.2.2.1 : ℕ) : ℤ) by omega)
  have hin : ∀ l : Hs F, psum (fun j : Jr F => (X : A⟦X⟧) ^ Wt (l, j)) =
      Us F A (hd l + 1) * X ^ B l := fun l => by
    have e : (fun j : Jr F => (X : A⟦X⟧) ^ Wt (l, j)) = fun j => X ^ B l * X ^ wU (hd l + 1) j :=
      funext fun j => by rw [Wt_eq, pow_add]
    rw [e, psum_mul_left (LF_pow (FB_wU (hd l + 1))), mul_comm]
    rfl
  have hO : LF fun l : Hs F => Us F A (hd l + 1) * X ^ B l := by
    have h := hW.curry_outer
    have e : (fun l : Hs F => psum fun j : Jr F => (X : A⟦X⟧) ^ Wt (l, j)) = fun l =>
        Us F A (hd l + 1) * X ^ B l := funext hin
    rw [← e]
    exact h
  rw [h1, psum_curry hW, psum_congr hin]
  exact peelB F A (fun a => Us F A (a + 1)) hO

theorem sum_k_zero : psum (tZ (F := F) A) =
    psum fun a : ℤ => (Gs F A (a + 1) + Gs F A a) * Pv F A a := by
  have hW : LF fun q : Hs F × (Bool × Hs F) => (X : A⟦X⟧) ^ Wt (z0 q) :=
    (LF_pow FB_Wt).comp_injective z0 z0_inj
  have h1 : psum (tZ (F := F) A) = psum fun q : Hs F × (Bool × Hs F) => (X : A⟦X⟧) ^ Wt (z0 q) := by
    rw [← psum_emb (fun q : Hs F × (Bool × Hs F) => bmap (z0 q)) (bmap_inj.comp z0_inj)
      (t := tZ (F := F) A) (fun p hp => if_neg (fun hk => hp ⟨(lft p, (p.g.s, rgt p)), by
        have h := build_surj p (le_of_eq hk.symm)
        rw [hk] at h
        exact h⟩))]
    exact psum_congr fun q => if_pos rfl
  have hin : ∀ l : Hs F, psum (fun q : Bool × Hs F => (X : A⟦X⟧) ^ Wt (z0 (l, q))) =
      (Gs F A (hd l + 1) + Gs F A (hd l)) * X ^ B l := fun l => by
    have e : (fun q : Bool × Hs F => (X : A⟦X⟧) ^ Wt (z0 (l, q))) = fun q =>
        X ^ B l * X ^ wU (hd l + 1) (e0 q) := funext fun q => by
      show (X : A⟦X⟧) ^ Wt (l, e0 q) = _
      rw [Wt_eq, pow_add]
    rw [e, psum_mul_left (U_zero_part F A (hd l + 1)).1, (U_zero_part F A (hd l + 1)).2,
      add_sub_cancel_right, mul_comm]
  have hO : LF fun l : Hs F => (Gs F A (hd l + 1) + Gs F A (hd l)) * X ^ B l := by
    have h := hW.curry_outer
    have e : (fun l : Hs F => psum fun q : Bool × Hs F => (X : A⟦X⟧) ^ Wt (z0 (l, q))) = fun l =>
        (Gs F A (hd l + 1) + Gs F A (hd l)) * X ^ B l := funext hin
    rw [← e]
    exact h
  rw [h1, psum_curry hW, psum_congr hin]
  exact peelB F A (fun a => Gs F A (a + 1) + Gs F A a) hO

/-- **The sum (S).** -/
theorem growth_sum : psum (fun p : PL F => (X : A⟦X⟧) ^ ellL p) =
    psum fun a : ℤ => Pv F A a * (2 * Us F A (a + 1) - (Gs F A (a + 1) + Gs F A a)) := by
  have hT : LF fun p : PL F => (X : A⟦X⟧) ^ ellL p := LF_pow (fun n => ball_finite n)
  have hP : LF (tP (F := F) A) := LF.ite (fun p : PL F => 0 ≤ p.g.k) hT
  have hN : LF (tN (F := F) A) := LF.ite (fun p : PL F => p.g.k ≤ 0) hT
  have hZ : LF (tZ (F := F) A) := LF.ite (fun p : PL F => p.g.k = 0) hT
  have h_add : psum (fun p : PL F => (X : A⟦X⟧) ^ ellL p) + psum (tZ (F := F) A) =
      psum (tP (F := F) A) + psum (tN (F := F) A) := by
    rw [← psum_add hT hZ, ← psum_add hP hN]
    exact psum_congr fun p => by
      unfold tP tN tZ
      split_ifs <;> first | ring1 | omega
  have hNP : psum (tN (F := F) A) = psum (tP (F := F) A) := by
    rw [← psum_equiv reflEquiv (tN (F := F) A)]
    exact psum_congr fun p => by
      show (if -p.g.k ≤ 0 then (X : A⟦X⟧) ^ ellL (reflL p) else 0) = if 0 ≤ p.g.k then X ^ ellL p else 0
      rw [ellL_refl]
      exact if_congr (by omega) rfl rfl
  have l1 : LF fun a : ℤ => Us F A (a + 1) * Pv F A a := LF_Pv F A _
  have l2 : LF fun a : ℤ => (Gs F A (a + 1) + Gs F A a) * Pv F A a := LF_Pv F A _
  have e : (fun a : ℤ => Pv F A a * (2 * Us F A (a + 1) - (Gs F A (a + 1) + Gs F A a))) = fun a =>
      2 * (Us F A (a + 1) * Pv F A a) + (-1) * ((Gs F A (a + 1) + Gs F A a) * Pv F A a) :=
    funext fun a => by ring
  rw [e, psum_add (l1.mul_left 2) (l2.mul_left (-1)), psum_mul_left l1, psum_mul_left l2,
    ← sum_k_nonneg F A, ← sum_k_zero F A]
  linear_combination h_add + hNP

end

end HTGM9

#print axioms HTGM9.growth_sum
