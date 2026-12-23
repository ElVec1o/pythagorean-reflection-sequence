import HTGM8

/-!
# HTGM8b: the word length of `build θ k l u`

`ellL_build`: `ellL (build θ k l u) = B l + |u_0 - l_0 - 1 + [k=0] θ| + R θ k u`.

Proof: the edge terms and vertex terms of `ellE` are computed one index at a time (the hull to the right of `0` is
"`j < k` or some later entry is nontrivial", to the left "some entry further left is nontrivial"), and the two-sided
sum is split at the vertex `0`.
-/

namespace HTGM8

open HTGM1 HTGM4 HTGM6 Classical

variable {F : Type} [Group F] (θ : Bool) (k : ℕ) (l u : Hs F)

theorem MkE_iff' (g : G) (E : ℤ → Prop) (v : ℤ) : MkE g E v ↔
    v = 0 ∨ v = g.k ∨ (xf g v ≠ 0 ∨ E v) ∨ (xf g (v - 1) ≠ 0 ∨ E (v - 1)) := by
  unfold MkE Mk
  constructor
  · rintro ((h | h | h | h) | h | h)
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl (Or.inl h))),
      Or.inr (Or.inr (Or.inr (Or.inl h))), Or.inr (Or.inr (Or.inl (Or.inr h))),
      Or.inr (Or.inr (Or.inr (Or.inr h)))]
  · rintro (h | h | (h | h) | (h | h))
    exacts [Or.inl (Or.inl h), Or.inl (Or.inr (Or.inl h)), Or.inl (Or.inr (Or.inr (Or.inl h))),
      Or.inr (Or.inl h), Or.inl (Or.inr (Or.inr (Or.inr h))), Or.inr (Or.inr h)]

theorem xf_nat (m : ℕ) (j : ℤ) (hj : j = m) :
    xf (build θ k l u).g j = 2 * (u.1 m).1 - (if m < k then 1 else 0) := by
  unfold xf tau
  rw [build_φ_nat θ k l u m j hj]
  show 2 * (u.1 m).1 - (if 0 ≤ j ∧ j < (k : ℤ) then 1 else if (k : ℤ) ≤ j ∧ j < 0 then -1 else 0) = _
  subst hj
  split_ifs <;> omega

theorem xf_neg (m : ℕ) (j : ℤ) (hj : j = -1 - m) : xf (build θ k l u).g j = 2 * (l.1 m).1 := by
  unfold xf tau
  rw [build_φ_neg θ k l u m j hj]
  show 2 * (l.1 m).1 - (if 0 ≤ j ∧ j < (k : ℤ) then 1 else if (k : ℤ) ≤ j ∧ j < 0 then -1 else 0) = _
  subst hj
  split_ifs <;> omega

theorem mark_nat (m : ℕ) (j : ℤ) (hj : j = m) :
    (xf (build θ k l u).g j ≠ 0 ∨ lab (build θ k l u) j) ↔ (m < k ∨ u.1 m ≠ (0, 1)) := by
  rw [xf_nat θ k l u m j hj]
  show (_ ≠ 0 ∨ (build θ k l u).h j ≠ 1) ↔ _
  rw [build_h_nat θ k l u m j hj]
  constructor
  · rintro (h | h)
    · by_cases hk : m < k
      · exact Or.inl hk
      · right
        intro e
        have h0 : (u.1 m).1 = 0 := by rw [e]
        rw [if_neg hk] at h
        omega
    · right
      intro e
      exact h (by rw [e])
  · rintro (h | h)
    · left
      rw [if_pos h]
      omega
    · by_cases h1 : (u.1 m).1 = 0
      · right
        intro h2
        exact h (Prod.ext h1 h2)
      · left
        split_ifs <;> omega

theorem mark_neg (m : ℕ) (j : ℤ) (hj : j = -1 - m) :
    (xf (build θ k l u).g j ≠ 0 ∨ lab (build θ k l u) j) ↔ l.1 m ≠ (0, 1) := by
  rw [xf_neg θ k l u m j hj]
  show (_ ≠ 0 ∨ (build θ k l u).h j ≠ 1) ↔ _
  rw [build_h_neg θ k l u m j hj]
  constructor
  · rintro (h | h)
    · intro e
      have h0 : (l.1 m).1 = 0 := by rw [e]
      omega
    · intro e
      exact h (by rw [e])
  · intro h
    by_cases h1 : (l.1 m).1 = 0
    · right
      intro h2
      exact h (Prod.ext h1 h2)
    · left
      omega

theorem hull_nat (i : ℕ) :
    InHullE (build θ k l u).g (lab (build θ k l u)) (i : ℤ) ↔ (i < k ∨ live u.1 i) := by
  constructor
  · rintro ⟨_, v, hv, hm⟩
    rw [MkE_iff'] at hm
    have hgk : (build θ k l u).g.k = (k : ℤ) := rfl
    rcases hm with h | h | h | h
    · omega
    · left; omega
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, v = m := ⟨v.toNat, by omega⟩
      rcases (mark_nat θ k l u m v hm).1 h with h' | h'
      · left; omega
      · exact Or.inr ⟨m, by omega, h'⟩
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, v - 1 = m := ⟨(v - 1).toNat, by omega⟩
      rcases (mark_nat θ k l u m (v - 1) hm).1 h with h' | h'
      · left; omega
      · exact Or.inr ⟨m, by omega, h'⟩
  · intro h
    refine ⟨⟨0, by omega, (MkE_iff' _ _ _).2 (Or.inl rfl)⟩, ?_⟩
    rcases h with h | ⟨j, hj, hne⟩
    · exact ⟨(k : ℤ), by omega, (MkE_iff' _ _ _).2 (Or.inr (Or.inl rfl))⟩
    · exact ⟨(j : ℤ) + 1, by omega, (MkE_iff' _ _ _).2 (Or.inr (Or.inr (Or.inr
        ((mark_nat θ k l u j ((j : ℤ) + 1 - 1) (by omega)).2 (Or.inr hne)))))⟩

theorem hull_neg (i : ℕ) :
    InHullE (build θ k l u).g (lab (build θ k l u)) (-1 - (i : ℤ)) ↔ live l.1 i := by
  constructor
  · rintro ⟨⟨v, hv, hm⟩, _⟩
    rw [MkE_iff'] at hm
    have hgk : (build θ k l u).g.k = (k : ℤ) := rfl
    rcases hm with h | h | h | h
    · omega
    · omega
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, v = -1 - m := ⟨(-1 - v).toNat, by omega⟩
      exact ⟨m, by omega, (mark_neg θ k l u m v hm).1 h⟩
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, v - 1 = -1 - m := ⟨(-v).toNat, by omega⟩
      exact ⟨m, by omega, (mark_neg θ k l u m (v - 1) hm).1 h⟩
  · rintro ⟨j, hj, hne⟩
    exact ⟨⟨-1 - (j : ℤ), by omega, (MkE_iff' _ _ _).2 (Or.inr (Or.inr (Or.inl
      ((mark_neg θ k l u j (-1 - (j : ℤ)) rfl).2 hne))))⟩,
      ⟨0, by omega, (MkE_iff' _ _ _).2 (Or.inl rfl)⟩⟩

theorem eTE_nat (i : ℕ) : eTE (build θ k l u).g (lab (build θ k l u)) (i : ℤ) =
    if i < k then (2 * (u.1 i).1 - 1).natAbs else if live u.1 i then dB (u.1 i).1 else 0 := by
  have hx := xf_nat θ k l u i (i : ℤ) rfl
  have hH := hull_nat θ k l u i
  by_cases hk : i < k
  · rw [if_pos hk] at hx
    rw [if_pos hk, eTE_ne (by rw [hx]; omega), hx]
  · rw [if_neg hk] at hx
    rw [if_neg hk]
    by_cases ha : (u.1 i).1 = 0
    · have hx0 : xf (build θ k l u).g (i : ℤ) = 0 := by rw [hx]; omega
      by_cases hl : live u.1 i
      · rw [eTE_in hx0 (hH.2 (Or.inr hl)), if_pos hl, ha]
        rfl
      · rw [eTE_out hx0 (fun h => hl ((hH.1 h).resolve_left hk)), if_neg hl]
    · have hl : live u.1 i := ⟨i, le_refl i, fun e => ha (by rw [e])⟩
      rw [eTE_ne (by rw [hx]; omega), hx, if_pos hl]
      unfold dB
      rw [if_neg ha]
      omega

theorem eTE_neg (i : ℕ) : eTE (build θ k l u).g (lab (build θ k l u)) (-1 - (i : ℤ)) =
    if live l.1 i then dB (l.1 i).1 else 0 := by
  have hx := xf_neg θ k l u i (-1 - (i : ℤ)) rfl
  have hH := hull_neg θ k l u i
  by_cases ha : (l.1 i).1 = 0
  · have hx0 : xf (build θ k l u).g (-1 - (i : ℤ)) = 0 := by rw [hx]; omega
    by_cases hl : live l.1 i
    · rw [eTE_in hx0 (hH.2 hl), if_pos hl, ha]
      rfl
    · rw [eTE_out hx0 (fun h => hl (hH.1 h)), if_neg hl]
  · have hl : live l.1 i := ⟨i, le_refl i, fun e => ha (by rw [e])⟩
    rw [eTE_ne (by rw [hx]; omega), hx, if_pos hl]
    unfold dB
    rw [if_neg ha]
    omega

theorem vT_zero : vT (build θ k l u).g 0 =
    ((u.1 0).1 - (l.1 0).1 - 1 + (if k = 0 then b2i θ else 0)).natAbs := by
  unfold vT cc mkr
  rw [build_φ_nat θ k l u 0 0 (by omega), build_φ_neg θ k l u 0 (0 - 1) (by omega)]
  show ((u.1 0).1 - (l.1 0).1 - (if (0 : ℤ) = 0 then 1 else 0) +
    (if (0 : ℤ) = (k : ℤ) then b2i θ else 0)).natAbs = _
  rw [if_pos rfl, if_congr (show (0 : ℤ) = (k : ℤ) ↔ k = 0 by omega) rfl rfl]

theorem vT_succ (i : ℕ) : vT (build θ k l u).g ((i : ℤ) + 1) =
    ((u.1 (i + 1)).1 - (u.1 i).1 + (if i + 1 = k then b2i θ else 0)).natAbs := by
  unfold vT cc mkr
  rw [build_φ_nat θ k l u (i + 1) ((i : ℤ) + 1) (by omega),
    build_φ_nat θ k l u i ((i : ℤ) + 1 - 1) (by omega)]
  show ((u.1 (i + 1)).1 - (u.1 i).1 - (if (i : ℤ) + 1 = 0 then 1 else 0) +
    (if (i : ℤ) + 1 = (k : ℤ) then b2i θ else 0)).natAbs = _
  rw [if_neg (show ¬ ((i : ℤ) + 1 = 0) by omega),
    if_congr (show (i : ℤ) + 1 = (k : ℤ) ↔ i + 1 = k by omega) rfl rfl, Int.sub_zero]

theorem vT_neg (i : ℕ) : vT (build θ k l u).g (-1 - (i : ℤ)) =
    ((l.1 (i + 1)).1 - (l.1 i).1).natAbs := by
  unfold vT cc mkr
  rw [build_φ_neg θ k l u i (-1 - (i : ℤ)) rfl,
    build_φ_neg θ k l u (i + 1) (-1 - (i : ℤ) - 1) (by omega)]
  show ((l.1 i).1 - (l.1 (i + 1)).1 - (if -1 - (i : ℤ) = 0 then 1 else 0) +
    (if -1 - (i : ℤ) = (k : ℤ) then b2i θ else 0)).natAbs = _
  rw [if_neg (show ¬ (-1 - (i : ℤ) = 0) by omega), if_neg (show ¬ (-1 - (i : ℤ) = (k : ℤ)) by omega)]
  omega

/-- **Length of an element with `k ≥ 0`**: left weight + junction at the vertex `0` + right weight. -/
theorem ellL_build : ellL (build θ k l u) =
    B l + (hd u - hd l - 1 + (if k = 0 then b2i θ else 0)).natAbs + R θ k u := by
  obtain ⟨N, hN⟩ := supp_eTE (build θ k l u).g (supp_lab (build θ k l u))
  obtain ⟨M, hM⟩ := supp_vT (build θ k l u).g
  have e1 : (fun i : ℕ => eTE (build θ k l u).g (lab (build θ k l u)) (i : ℤ) +
      vT (build θ k l u).g ((i : ℤ) + 1)) = rt θ k u.1 := funext fun i => by
    rw [eTE_nat, vT_succ]
    rfl
  have e2 : (fun i : ℕ => eTE (build θ k l u).g (lab (build θ k l u)) (-1 - (i : ℤ)) +
      vT (build θ k l u).g (-1 - (i : ℤ))) = bt l.1 := funext fun i => by
    rw [eTE_neg, vT_neg]
    rfl
  show fsum (eTE (build θ k l u).g (lab (build θ k l u))) + fsum (vT (build θ k l u).g) = _
  rw [two_sided hN hM, vT_zero, e1, e2]
  show _ + ∑ᶠ i, rt θ k u.1 i + ∑ᶠ i, bt l.1 i = ∑ᶠ i, bt l.1 i + _ + ∑ᶠ i, rt θ k u.1 i
  unfold hd
  omega

end HTGM8

#print axioms HTGM8.ellL_build
#print axioms HTGM8.build_inj
#print axioms HTGM8.build_surj
#print axioms HTGM8.Bcons_ne
#print axioms HTGM8.R_succ
