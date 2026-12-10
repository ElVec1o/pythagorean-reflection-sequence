/-
M3Port/Values.lean
==================
The span ends and the two values: under `Agree g h`,

  `M3.Elt.A g = CorrectedSpan.ATrue h`,   `M3.Elt.B g = CorrectedSpan.BTrue h`,
  `M3.Elt.lRTrue g = CorrectedSpan.lRTrue h`,   `M3.Elt.cTrue g = CorrectedSpan.cTrue h`.

Plus the two conversions `toE : M3.Elt → EltBridge.Elt` and `ofE : EltBridge.Elt → M3.Elt`,
each `Agree`ing with its input, so every element of either type has a partner of the other
type with the same `lRTrue` and `cTrue`.

No sorry, no native_decide, no axioms.
-/
import M3Port.Agree

namespace M3Port

open SiteCost

/-! ## `nsum` is a Finset sum over an integer interval -/

theorem nsum_eq_Ico (f : ℤ → ℕ) (a : ℤ) :
    ∀ n : ℕ, M3.nsum f a n = ∑ j ∈ Finset.Ico a (a + n), f j
  | 0 => by simp [M3.nsum]
  | n + 1 => by
    have e : Finset.Ico a (a + ((n + 1 : ℕ) : ℤ)) = insert (a + n) (Finset.Ico a (a + n)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; push_cast; omega
    rw [e, Finset.sum_insert (by simp), M3.nsum_succ, nsum_eq_Ico f a n]
    omega

theorem ite_one_congr {p q : Prop} {_ : Decidable p} {_ : Decidable q} (hpq : p ↔ q) :
    (if p then (1 : ℕ) else 0) = (if q then 1 else 0) := by
  by_cases hp : p
  · rw [if_pos hp, if_pos (hpq.1 hp)]
  · rw [if_neg hp, if_neg (fun hq => hp (hpq.2 hq))]

variable {g : M3.Elt} {h : EltBridge.Elt}

/-! ## the span ends -/

theorem A_eq (H : Agree g h) : g.A = CorrectedSpan.ATrue h := by
  symm
  apply g.A_unique
  · unfold CorrectedSpan.ATrue
    split_ifs
    · exact min_le_left _ _
    · exact le_refl _
  · intro j hj
    have hm := (occ_iff H j).1 hj
    unfold CorrectedSpan.ATrue
    rw [dif_pos ⟨j, hm⟩]
    exact le_trans (min_le_right _ _) (Finset.min'_le _ _ hm)
  · intro hlt
    unfold CorrectedSpan.ATrue at hlt ⊢
    split_ifs at hlt ⊢ with hne
    · have hm : (CorrectedSpan.occTrue h).min' hne < 0 := by
        rcases min_lt_iff.1 hlt with h0 | h0
        · exact absurd h0 (lt_irrefl _)
        · exact h0
      rw [min_eq_right hm.le]
      exact (occ_iff H _).2 (Finset.min'_mem _ hne)
    · exact absurd hlt (lt_irrefl 0)

theorem B_eq (H : Agree g h) : g.B = CorrectedSpan.BTrue h := by
  symm
  apply g.B_unique
  · unfold CorrectedSpan.BTrue
    split_ifs
    · exact le_max_left _ _
    · exact le_refl _
  · intro j hj
    have hm := (occ_iff H j).1 hj
    unfold CorrectedSpan.BTrue
    rw [dif_pos ⟨j, hm⟩]
    exact le_trans (Finset.le_max' _ _ hm) (le_max_right _ _)
  · intro hlt
    unfold CorrectedSpan.BTrue at hlt ⊢
    split_ifs at hlt ⊢ with hne
    · have hm : -1 < (CorrectedSpan.occTrue h).max' hne := by
        rcases lt_max_iff.1 hlt with h0 | h0
        · exact absurd h0 (lt_irrefl _)
        · exact h0
      rw [max_eq_right hm.le]
      exact (occ_iff H _).2 (Finset.max'_mem _ hne)
    · exact absurd hlt (lt_irrefl _)

/-! ## the two values -/

theorem lRTrue_eq (H : Agree g h) : g.lRTrue = CorrectedSpan.lRTrue h := by
  unfold M3.Elt.lRTrue CorrectedSpan.lRTrue
  rw [A_eq H, B_eq H, nsum_eq_Ico, nsum_eq_Ico]
  have e1 : Finset.Ico (CorrectedSpan.ATrue h)
      (CorrectedSpan.ATrue h + ((CorrectedSpan.BTrue h - CorrectedSpan.ATrue h + 1).toNat : ℤ))
      = Finset.Icc (CorrectedSpan.ATrue h) (CorrectedSpan.BTrue h) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  have e2 : Finset.Ico (CorrectedSpan.ATrue h)
      (CorrectedSpan.ATrue h + ((CorrectedSpan.BTrue h - CorrectedSpan.ATrue h + 2).toNat : ℤ))
      = Finset.Icc (CorrectedSpan.ATrue h) (CorrectedSpan.BTrue h + 1) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [e1, e2]
  congr 1
  · exact Finset.sum_congr rfl (fun j _ => mu_eq H j)
  · exact Finset.sum_congr rfl (fun s _ => site_eq H s)

theorem cTrue_eq (H : Agree g h) : g.cTrue = CorrectedSpan.cTrue h := by
  unfold M3.Elt.cTrue CorrectedSpan.cTrue
  rw [A_eq H, B_eq H, nsum_eq_Ico, Finset.card_filter]
  have e : Finset.Ico (CorrectedSpan.ATrue h + 1)
      (CorrectedSpan.ATrue h + 1 + ((CorrectedSpan.BTrue h - CorrectedSpan.ATrue h).toNat : ℤ))
      = Finset.Ioo (CorrectedSpan.ATrue h) (CorrectedSpan.BTrue h + 1) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_Ioo]; omega
  rw [e]
  congr 1
  · exact Finset.sum_congr rfl (fun s _ => ite_one_congr (cut_iff H s))
  · exact ite_one_congr (and_congr (g.SFb_iff.trans (SF_iff H)) (cut_iff H 0))

/-! ## the conversions -/

/-- an `M3.Elt` as an `EltBridge.Elt`, with support the window `[-N, N]` -/
noncomputable def toE (g : M3.Elt) : EltBridge.Elt where
  kstar := g.k
  eps := g.eps
  delta := g.delta
  heps := g.heps
  d := g.d
  hpar := fun j => by rw [← trav_eq]; exact g.hpar j
  supp := Finset.Icc (-(g.N : ℤ)) g.N
  hsupp := fun j hj => by
    have hw : ¬ (-(g.N : ℤ) ≤ j ∧ j ≤ g.N) := fun hw => hj (Finset.mem_Icc.2 hw)
    have hn : ¬ g.occ j := fun ho => hw (g.occ_window ho)
    simp only [M3.Elt.occ, M3.Elt.f, not_or, not_not] at hn
    exact ⟨hn.1, by rw [← trav_eq]; exact hn.2⟩

/-- an `EltBridge.Elt` as an `M3.Elt`, with window `|kstar| + Σ_{j ∈ supp} |j|` -/
noncomputable def ofE (h : EltBridge.Elt) : M3.Elt where
  k := h.kstar
  eps := h.eps
  delta := h.delta
  d := h.d
  N := h.kstar.natAbs + ∑ j ∈ h.supp, j.natAbs
  heps := h.heps
  hpar := fun j => by rw [trav_eq]; exact h.hpar j
  hsupp := fun j hj => by
    have hm : j ∈ h.supp := by
      by_contra hs
      exact hj (h.hsupp j hs).1
    have hle := Finset.single_le_sum (f := fun i : ℤ => i.natAbs) (fun _ _ => Nat.zero_le _) hm
    simp only at hle
    omega
  hk := by omega

theorem agree_toE (g : M3.Elt) : Agree g (toE g) := ⟨rfl, rfl, rfl, fun _ => rfl⟩

theorem agree_ofE (h : EltBridge.Elt) : Agree (ofE h) h := ⟨rfl, rfl, rfl, fun _ => rfl⟩

theorem lRTrue_toE (g : M3.Elt) : CorrectedSpan.lRTrue (toE g) = g.lRTrue :=
  (lRTrue_eq (agree_toE g)).symm

theorem cTrue_toE (g : M3.Elt) : CorrectedSpan.cTrue (toE g) = g.cTrue :=
  (cTrue_eq (agree_toE g)).symm

theorem lRTrue_ofE (h : EltBridge.Elt) : (ofE h).lRTrue = CorrectedSpan.lRTrue h :=
  lRTrue_eq (agree_ofE h)

theorem cTrue_ofE (h : EltBridge.Elt) : (ofE h).cTrue = CorrectedSpan.cTrue h :=
  cTrue_eq (agree_ofE h)

end M3Port

#print axioms M3Port.nsum_eq_Ico
#print axioms M3Port.A_eq
#print axioms M3Port.B_eq
#print axioms M3Port.lRTrue_eq
#print axioms M3Port.cTrue_eq
#print axioms M3Port.toE
#print axioms M3Port.ofE
#print axioms M3Port.agree_toE
#print axioms M3Port.agree_ofE
#print axioms M3Port.lRTrue_toE
#print axioms M3Port.cTrue_toE
#print axioms M3Port.lRTrue_ofE
#print axioms M3Port.cTrue_ofE
