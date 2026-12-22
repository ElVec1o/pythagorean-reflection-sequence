import HKFull

/-!
# `full` satisfies the hypotheses of the count
-/

namespace HK

open Matrix Finset

section eight
variable {n0 n1 n2 n3 n4 n5 n6 n7 : ℕ} {A0 B0 : Mt n0} {A1 B1 : Mt n1} {A2 B2 : Mt n2} {A3 B3 : Mt n3} {A4 B4 : Mt n4} {A5 B5 : Mt n5} {A6 B6 : Mt n6} {A7 B7 : Mt n7}

lemma eight_inv (h0 : A0 * B0 = 1) (h1 : A1 * B1 = 1) (h2 : A2 * B2 = 1) (h3 : A3 * B3 = 1) (h4 : A4 * B4 = 1) (h5 : A5 * B5 = 1) (h6 : A6 * B6 = 1) (h7 : A7 * B7 = 1) :
    dsum (dsum (dsum (dsum (dsum (dsum (dsum A0 A1) A2) A3) A4) A5) A6) A7 *
      dsum (dsum (dsum (dsum (dsum (dsum (dsum B0 B1) B2) B3) B4) B5) B6) B7 = 1 := by
  simp only [dsum_mul, h0, h1, h2, h3, h4, h5, h6, h7, dsum_one]

lemma eight_comm (h0 : A0 * B0 = B0 * A0) (h1 : A1 * B1 = B1 * A1) (h2 : A2 * B2 = B2 * A2) (h3 : A3 * B3 = B3 * A3) (h4 : A4 * B4 = B4 * A4) (h5 : A5 * B5 = B5 * A5) (h6 : A6 * B6 = B6 * A6) (h7 : A7 * B7 = B7 * A7) :
    dsum (dsum (dsum (dsum (dsum (dsum (dsum A0 A1) A2) A3) A4) A5) A6) A7 *
      dsum (dsum (dsum (dsum (dsum (dsum (dsum B0 B1) B2) B3) B4) B5) B6) B7 =
    dsum (dsum (dsum (dsum (dsum (dsum (dsum B0 B1) B2) B3) B4) B5) B6) B7 *
      dsum (dsum (dsum (dsum (dsum (dsum (dsum A0 A1) A2) A3) A4) A5) A6) A7 := by
  simp only [dsum_mul, h0, h1, h2, h3, h4, h5, h6, h7]
end eight

lemma toFin_inv {a b d : ℕ} {A B : Matrix ((Fin a ⊕ Fin b) ⊕ Fin d) ((Fin a ⊕ Fin b) ⊕ Fin d) ℤ} (h : A * B = 1) :
    toFin A * toFin B = 1 := by rw [toFin_mul, h, toFin_one]

lemma toFin_comm {a b d : ℕ} {A : Matrix ((Fin a ⊕ Fin b) ⊕ Fin d) ((Fin a ⊕ Fin b) ⊕ Fin d) ℤ} (h : A = 1)
    (B : Matrix ((Fin a ⊕ Fin b) ⊕ Fin d) ((Fin a ⊕ Fin b) ⊕ Fin d) ℤ) : toFin A * toFin B = toFin B * toFin A := by
  rw [toFin_mul, toFin_mul, h, one_mul, mul_one]

lemma eqBlk_linv {f : Cf} (hf : f.Inv) (x : Lt) : eqBlk f (linv x) * eqBlk f x = 1 :=
  blk_linv _ _ _ _ _ hf (fun _ => one_mul _) x

lemma sixBlk_linv (x : Lt) : sixBlk (linv x) * sixBlk x = 1 := blk_linv _ _ _ _ _ (fun _ => one_mul _) rmu_sq x

lemma heisBlk_linv (x : Lt) : heisBlk (linv x) * heisBlk x = 1 := by
  have : (([linv x, x] : List Lt).map heisBlk).prod = 1 := by
    rw [heis_one]
    rcases x with i | ⟨k, e⟩
    · rfl
    · fin_cases k <;> cases e <;> rfl
  simpa using this

lemma sgnBlk_linv (x : Lt) : sgnBlk (linv x) * sgnBlk x = 1 := by
  revert x; decide

lemma mat80_linv (x : Lt) : mat80 (linv x) * mat80 x = 1 :=
  eight_inv (toFin_inv (eqBlk_linv (eqs_inv 0) x)) (toFin_inv (eqBlk_linv (eqs_inv 1) x))
    (toFin_inv (eqBlk_linv (eqs_inv 2) x)) (toFin_inv (eqBlk_linv (eqs_inv 3) x)) (toFin_inv (eqBlk_linv (eqs_inv 4) x))
    (toFin_inv (sixBlk_linv x)) (heisBlk_linv x) (sgnBlk_linv x)

section generic
variable {M : Type*} [Monoid M] {Φ : Lt → M}

lemma prod_winv (h : ∀ x, Φ (linv x) * Φ x = 1) (u : List Lt) : ((winv u).map Φ).prod * (u.map Φ).prod = 1 := by
  induction u with
  | nil => simp [winv]
  | cons x u ih =>
    have : winv (x :: u) = winv u ++ [linv x] := by simp [winv]
    rw [this, List.map_append, List.prod_append]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [mul_assoc, ← mul_assoc (Φ (linv x)), h, one_mul, ih]

lemma adm_of (hc : ∀ a b : M, a * b = 1 → b * a = 1) (hi : ∀ x, Φ (linv x) * Φ x = 1)
    (hR : ∀ e x, Commute (Φ (.inr (2, e))) (Φ x))
    (hh : ∀ u : List Lt, (u.map Φ).prod = 1 → hz u = (0, 0, 0))
    (hs : ∀ u : List Lt, (u.map Φ).prod = 1 → Even (u.length - u.countP (isK 2))) :
    Adm fun u => (u.map Φ).prod = 1 where
  rot u v h := by
    rw [List.map_append, List.prod_append] at h ⊢
    exact hc _ _ h
  inv u h := by
    have := prod_winv hi u
    rwa [h, mul_one] at this
  cen e u v h := by
    rw [List.map_append, List.prod_append, List.map_cons, List.prod_cons] at h
    rw [List.map_cons, List.prod_cons, List.map_append, List.prod_append, ← mul_assoc]
    have hc : Commute (Φ (.inr (2, e))) (u.map Φ).prod := by
      refine Commute.list_prod_right _ _ fun x hx => ?_
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
      exact hR e y
    rw [hc.eq, mul_assoc]; exact h
  heis := hh
  sgn := hs
end generic

lemma mat80_R (e : Bool) (x : Lt) : Commute (mat80 (.inr (2, e))) (mat80 x) := by
  have h1 : ∀ i, eqBlk (eqs i) (.inr (2, e)) = 1 := fun i => rfl
  have h2 : sixBlk (.inr (2, e)) = 1 := rfl
  have h3 : heisBlk (.inr (2, e)) * heisBlk x = heisBlk x * heisBlk (.inr (2, e)) := by
    rcases x with i | ⟨k, e'⟩
    · simp [heisBlk]
    · fin_cases k <;> cases e <;> cases e' <;> decide
  have h4 : sgnBlk (.inr (2, e)) = 1 := by
    ext i j; fin_cases i; fin_cases j; rfl
  exact eight_comm (toFin_comm (h1 0) _) (toFin_comm (h1 1) _) (toFin_comm (h1 2) _) (toFin_comm (h1 3) _)
    (toFin_comm (h1 4) _) (toFin_comm h2 _) h3 (by rw [h4, one_mul, mul_one])

theorem adm_full : Adm full :=
  adm_of (Φ := mat80) (fun _ _ => mul_eq_one_comm.1) mat80_linv mat80_R
    (fun u h => heis_one.1 ((full_iff u).1 h).2.2.1) (fun u h => sgn_one.1 ((full_iff u).1 h).2.2.2)

end HK
