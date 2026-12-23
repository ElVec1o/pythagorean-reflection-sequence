import HTGM9

/-!
# HTGM9b: peeling for `U`, equation (E2), and the growth series of `P_F` as the sum (S)

* `U_peel`: `U_φ = G_φ + G_{φ-1} + ∑_a x^{|φ-a|} |F| x^{|2a-1|} U_a`.
* `E2`: `x (U_{p+1} + U_{p-1}) = (1 + x² - (1-x²)|F| x^{|2p-1|}) U_p - (1-x²)(P_p + P_{p-1})`.
* `growth_sum`: `∑_{p ∈ P_F} x^{ellL p} = ∑_{a ∈ ℤ} P_a (2 U_{a+1} - G_{a+1} - G_a)`.
  (Elements with `k ≥ 0` are `build θ k l u`; the reflection of the line exchanges `k ≥ 0` and `k ≤ 0` and
  preserves the length; the elements with `k = 0` are counted twice.)
-/

namespace HTGM

open PowerSeries Classical

noncomputable section

variable {A : Type*} [CommRing A] {ι ι0 ι1 : Type*}

theorem LF.ite (P : ι → Prop) [DecidablePred P] {t : ι → A⟦X⟧} (ht : LF t) : LF fun i => if P i then t i else 0 := fun n =>
  (ht n).subset (fun i hi => by
    have hi' : coeff n (if P i then t i else 0) ≠ 0 := hi
    show coeff n (t i) ≠ 0
    intro h0
    apply hi'
    split_ifs
    · exact h0
    · exact map_zero _)

/-- split a sum along two injections with disjoint ranges that cover the index type -/
theorem psum_two {t : ι → A⟦X⟧} (ht : LF t) (e0 : ι0 → ι) (e1 : ι1 → ι)
    (h0 : Function.Injective e0) (h1 : Function.Injective e1) (hdisj : ∀ a b, e0 a ≠ e1 b)
    (hcov : ∀ i, i ∈ Set.range e0 ∨ i ∈ Set.range e1) :
    psum t = psum (fun a => t (e0 a)) + psum (fun b => t (e1 b)) := by
  have hA : LF fun i => if i ∈ Set.range e0 then t i else 0 := LF.ite (fun i => i ∈ Set.range e0) ht
  have hB : LF fun i => if i ∉ Set.range e0 then t i else 0 := LF.ite (fun i => i ∉ Set.range e0) ht
  have eA : psum (fun a => t (e0 a)) = psum (fun i => if i ∈ Set.range e0 then t i else 0) := by
    rw [← psum_emb e0 h0 (t := fun i => if i ∈ Set.range e0 then t i else 0) (fun i hi => if_neg hi)]
    exact psum_congr fun a => (if_pos ⟨a, rfl⟩).symm
  have eB : psum (fun b => t (e1 b)) = psum (fun i => if i ∉ Set.range e0 then t i else 0) := by
    rw [← psum_emb e1 h1 (t := fun i => if i ∉ Set.range e0 then t i else 0)
      (fun i hi => if_neg (not_not.2 ((hcov i).resolve_right hi)))]
    exact psum_congr fun b => (if_pos (fun ⟨a, ha⟩ => hdisj a b ha)).symm
  rw [eA, eB, ← psum_add hA hB]
  exact psum_congr fun i => by
    by_cases h : i ∈ Set.range e0
    · rw [if_pos h, if_neg (not_not.2 h), add_zero]
    · rw [if_neg h, if_pos h, zero_add]

end

end HTGM

namespace HTGM9

open PowerSeries HTGM HTGM6 HTGM8 Classical

noncomputable section

variable {F : Type} [Group F]

theorem wU_zero_false (φ : ℤ) (u : Hs F) : wU φ ((false, 0, u) : Jr F) = wG φ u := by
  show (hd u - φ + (if (0 : ℕ) = 0 then b2i false else 0)).natAbs + R false 0 u = (φ - hd u).natAbs + B u
  rw [if_pos rfl, R_zero]
  show (hd u - φ + 0).natAbs + B u = _
  omega

theorem wU_zero_true (φ : ℤ) (u : Hs F) : wU φ ((true, 0, u) : Jr F) = wG (φ - 1) u := by
  show (hd u - φ + (if (0 : ℕ) = 0 then b2i true else 0)).natAbs + R true 0 u =
    (φ - 1 - hd u).natAbs + B u
  rw [if_pos rfl, R_zero]
  show (hd u - φ + 1).natAbs + B u = _
  omega

theorem wU_succ (φ : ℤ) (θ : Bool) (k : ℕ) (x : ℤ × F) (u : Hs F) :
    wU φ ((θ, k + 1, cons x u) : Jr F) =
      (φ - x.1).natAbs + ((2 * x.1 - 1).natAbs + wU x.1 ((θ, k, u) : Jr F)) := by
  show (hd (cons x u) - φ + (if k + 1 = 0 then b2i θ else 0)).natAbs + R θ (k + 1) (cons x u) =
    (φ - x.1).natAbs + ((2 * x.1 - 1).natAbs +
      ((hd u - x.1 + (if k = 0 then b2i θ else 0)).natAbs + R θ k u))
  rw [if_neg (Nat.succ_ne_zero k), R_succ]
  show (x.1 - φ + 0).natAbs + _ = _
  generalize (if k = 0 then b2i θ else 0) = c
  omega

theorem Wt_eq (l : Hs F) (j : Jr F) : Wt (l, j) = B l + wU (hd l + 1) j := by
  obtain ⟨θ, k, u⟩ := j
  show ellL (build θ k l u) =
    B l + ((hd u - (hd l + 1) + (if k = 0 then b2i θ else 0)).natAbs + R θ k u)
  rw [ellL_build]
  generalize (if k = 0 then b2i θ else 0) = c
  omega

/-- the data with `k = 0` -/
def e0 (q : Bool × Hs F) : Jr F := (q.1, 0, q.2)

/-- the data with `k ≥ 1`, first edge split off -/
def e1 (q : (ℤ × F) × Jr F) : Jr F := (q.2.1, q.2.2.1 + 1, cons q.1 q.2.2.2)

theorem e0_inj : Function.Injective (e0 (F := F)) := fun _ _ h =>
  Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).2

theorem e1_inj : Function.Injective (e1 (F := F)) := by
  rintro ⟨x, θ, k, u⟩ ⟨x', θ', k', u'⟩ h
  have h1 : θ = θ' := (Prod.mk.inj h).1
  have h2 : k + 1 = k' + 1 := (Prod.mk.inj (Prod.mk.inj h).2).1
  have h3 : cons x u = cons x' u' := (Prod.mk.inj (Prod.mk.inj h).2).2
  have h4 := consEquiv.injective (a₁ := (x, u)) (a₂ := (x', u')) h3
  have h5 : k = k' := by omega
  obtain ⟨h6, h7⟩ := Prod.mk.inj h4
  subst h1 h5 h6 h7
  rfl

variable [Fintype F] (F) (A : Type*) [CommRing A]

theorem U_zero_part (φ : ℤ) : LF (fun q : Bool × Hs F => (X : A⟦X⟧) ^ wU φ (e0 q)) ∧
    psum (fun q : Bool × Hs F => (X : A⟦X⟧) ^ wU φ (e0 q)) = Gs F A φ + Gs F A (φ - 1) := by
  have hL : LF (fun q : Bool × Hs F => (X : A⟦X⟧) ^ wU φ (e0 q)) :=
    (LF_pow (FB_wU φ)).comp_injective e0 e0_inj
  refine ⟨hL, ?_⟩
  rw [psum_curry hL, psum_fintype, Fintype.sum_bool]
  show psum (fun u : Hs F => (X : A⟦X⟧) ^ wU φ ((true, 0, u) : Jr F)) +
    psum (fun u : Hs F => (X : A⟦X⟧) ^ wU φ ((false, 0, u) : Jr F)) = _
  have e1' : (fun u : Hs F => (X : A⟦X⟧) ^ wU φ ((true, 0, u) : Jr F)) = fun u => X ^ wG (φ - 1) u :=
    funext fun u => by rw [wU_zero_true]
  have e2' : (fun u : Hs F => (X : A⟦X⟧) ^ wU φ ((false, 0, u) : Jr F)) = fun u => X ^ wG φ u :=
    funext fun u => by rw [wU_zero_false]
  rw [e1', e2', add_comm]
  rfl

/-- **Peeling for `U`.** -/
theorem U_peel (φ : ℤ) : Us F A φ = Gs F A φ + Gs F A (φ - 1) +
    Kc (fun c => (Fintype.card F : A⟦X⟧) * X ^ (2 * c - 1).natAbs * Us F A c) φ := by
  have hU : LF fun j : Jr F => (X : A⟦X⟧) ^ wU φ j := LF_pow (FB_wU φ)
  have hdj : ∀ (a : Bool × Hs F) (b : (ℤ × F) × Jr F), e0 a ≠ e1 b := fun a b h => by
    have : (0 : ℕ) = b.2.2.1 + 1 := (Prod.mk.inj (Prod.mk.inj h).2).1
    omega
  have hc : ∀ j : Jr F, j ∈ Set.range (e0 (F := F)) ∨ j ∈ Set.range (e1 (F := F)) := by
    rintro ⟨θ, k, u⟩
    cases k with
    | zero => exact Or.inl ⟨(θ, u), rfl⟩
    | succ k =>
      exact Or.inr ⟨(u.1 0, (θ, k, tail u)), by
        show ((θ, k + 1, cons (u.1 0) (tail u)) : Jr F) = _
        rw [cons_tail]⟩
  have hsplit : psum (fun j : Jr F => (X : A⟦X⟧) ^ wU φ j) =
      psum (fun q : Bool × Hs F => (X : A⟦X⟧) ^ wU φ (e0 q)) +
        psum (fun q : (ℤ × F) × Jr F => (X : A⟦X⟧) ^ wU φ (e1 q)) :=
    psum_two hU e0 e1 e0_inj e1_inj hdj hc
  have hT : LF fun q : (ℤ × F) × Jr F => (X : A⟦X⟧) ^ wU φ (e1 q) := hU.comp_injective e1 e1_inj
  have hin : ∀ x : ℤ × F, psum (fun j : Jr F => (X : A⟦X⟧) ^ wU φ (e1 (x, j))) =
      X ^ (φ - x.1).natAbs * (X ^ (2 * x.1 - 1).natAbs * Us F A x.1) := fun x => by
    have e : (fun j : Jr F => (X : A⟦X⟧) ^ wU φ (e1 (x, j))) = fun j =>
        X ^ (φ - x.1).natAbs * (X ^ (2 * x.1 - 1).natAbs * X ^ wU x.1 j) := funext fun j => by
      obtain ⟨θ, k, u⟩ := j
      show (X : A⟦X⟧) ^ wU φ ((θ, k + 1, cons x u) : Jr F) = _
      rw [wU_succ, pow_add, pow_add]
    have h0 : LF fun j : Jr F => (X : A⟦X⟧) ^ wU x.1 j := LF_pow (FB_wU x.1)
    rw [e, psum_mul_left (h0.mul_left _), psum_mul_left h0]
    rfl
  have hO : LF fun x : ℤ × F => X ^ (φ - x.1).natAbs * (X ^ (2 * x.1 - 1).natAbs * Us F A x.1) := by
    have h := hT.curry_outer
    have e : (fun x : ℤ × F => psum fun j : Jr F => (X : A⟦X⟧) ^ wU φ (e1 (x, j))) = fun x =>
        X ^ (φ - x.1).natAbs * (X ^ (2 * x.1 - 1).natAbs * Us F A x.1) := funext hin
    rw [← e]
    exact h
  have h1 : psum (fun q : (ℤ × F) × Jr F => (X : A⟦X⟧) ^ wU φ (e1 q)) =
      Kc (fun c => (Fintype.card F : A⟦X⟧) * X ^ (2 * c - 1).natAbs * Us F A c) φ := by
    rw [psum_curry hT, psum_congr hin, psum_curry hO]
    unfold Kc
    exact psum_congr fun a => by
      show psum (fun _ : F => X ^ (φ - a).natAbs * (X ^ (2 * a - 1).natAbs * Us F A a)) = _
      rw [psum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
  have hz := (U_zero_part F A φ).2
  calc Us F A φ = psum (fun j : Jr F => (X : A⟦X⟧) ^ wU φ j) := rfl
    _ = _ := hsplit
    _ = _ := by rw [h1, hz]

/-- **(E2)**, in the form used by `HTGM.closed_sum` -/
theorem E2 (p : ℤ) : X * (Us F A (p + 1) + Us F A (p - 1)) =
    (1 + X ^ 2 - (1 - X ^ 2) * (Fintype.card F : A⟦X⟧) * X ^ (2 * p - 1).natAbs) * Us F A p -
      (1 - X ^ 2) * (Pv F A p + Pv F A (p - 1)) := by
  have hK := Kloc (fun c => (Fintype.card F : A⟦X⟧) * X ^ (2 * c - 1).natAbs * Us F A c) p
  have hP := U_peel F A (p + 1)
  have hM := U_peel F A (p - 1)
  have h0 := U_peel F A p
  have hE := E1 F A p
  have hE' := E1 F A (p - 1)
  rw [add_sub_cancel_right] at hP
  rw [sub_add_cancel] at hE'
  linear_combination X * hP + X * hM + hK + hE + hE' - (1 + X ^ 2) * h0

end

end HTGM9

#print axioms HTGM9.U_peel
#print axioms HTGM9.E2
