import HTGM4

/-!
# HTGM5: descent for the marked metric

`descentE`: if `g ≠ 1` or some edge is marked, then one of the three moves `ν`, `a`, `a⁻¹`, FOLLOWED BY CLEARING THE
MARK OF THE CROSSED EDGE, lowers `ellE` by exactly one.  The case tree is the one of `HTGM1.descent` with the marked
hull in place of the hull.  Core Lean only.
-/

namespace HTGM5

open HTGM1 HTGM4 Classical

variable {E : Int → Prop}

theorem clear_agree (E : Int → Prop) (e : Int) : ∀ j, j ≠ e → (clear E e j ↔ E j) :=
  fun _ hj => ⟨fun h => h.1, fun h => ⟨h, hj⟩⟩

theorem dNu_posE (g : G) (hs : g.s = true) (hc : 0 ≤ cc g g.k) : ellE (actNu g) E + 1 = ellE g E := by
  have h := stepNuE g E
  have e1 : vT g g.k = (cc g g.k + 1).natAbs := by
    show (cc g g.k + (if g.k = g.k then (bif g.s then 1 else 0) else 0)).natAbs = _
    rw [if_pos rfl, hs]; rfl
  have e2 : vT (actNu g) g.k = (cc g g.k).natAbs := by
    show (cc g g.k + (if g.k = g.k then (bif !g.s then 1 else 0) else 0)).natAbs = _
    rw [if_pos rfl, hs]; simp
  rw [e1, e2] at h
  omega

theorem dNu_negE (g : G) (hs : g.s = false) (hc : cc g g.k ≤ -1) : ellE (actNu g) E + 1 = ellE g E := by
  have h := stepNuE g E
  have e1 : vT g g.k = (cc g g.k).natAbs := by
    show (cc g g.k + (if g.k = g.k then (bif g.s then 1 else 0) else 0)).natAbs = _
    rw [if_pos rfl, hs]; simp
  have e2 : vT (actNu g) g.k = (cc g g.k + 1).natAbs := by
    show (cc g g.k + (if g.k = g.k then (bif !g.s then 1 else 0) else 0)).natAbs = _
    rw [if_pos rfl, hs]; rfl
  rw [e1, e2] at h
  omega

theorem dA_alphaE (g : G) (hE : ∃ N, SuppP E N) (h1 : xf g g.k ≠ 0) (h2 : xf g g.k + sg g.s ≠ 0)
    (h3 : (xf g g.k + sg g.s).natAbs + 1 = (xf g g.k).natAbs) :
    ellE (actA g) (clear E g.k) + 1 = ellE g E := by
  have hs := stepAE g hE (clear_agree E g.k)
  have hx' : xf (actA g) g.k = xf g g.k + sg g.s := by rw [xf_actA, if_pos rfl]
  rw [eTE_ne h1, eTE_ne (g := actA g) (j := g.k) (by rw [hx']; exact h2), hx'] at hs
  omega

theorem dA_betaE (g : G) (hE : ∃ N, SuppP E N) (h1 : xf g g.k = 0) (hH : InHullE g E g.k) :
    ellE (actA g) (clear E g.k) + 1 = ellE g E := by
  have hs := stepAE g hE (clear_agree E g.k)
  have hx' : xf (actA g) g.k = xf g g.k + sg g.s := by rw [xf_actA, if_pos rfl]
  have hsg := sg_cases g.s
  rw [eTE_in h1 hH, eTE_ne (g := actA g) (j := g.k) (by rw [hx']; omega), hx'] at hs
  omega

theorem dA_gammaE (g : G) (hE : ∃ N, SuppP E N) (h1 : xf g g.k + sg g.s = 0)
    (hH : ¬ InHullE (actA g) (clear E g.k) g.k) : ellE (actA g) (clear E g.k) + 1 = ellE g E := by
  have hs := stepAE g hE (clear_agree E g.k)
  have hx' : xf (actA g) g.k = xf g g.k + sg g.s := by rw [xf_actA, if_pos rfl]
  have hsg := sg_cases g.s
  rw [eTE_ne (g := g) (j := g.k) (by omega), eTE_out (by rw [hx']; exact h1) hH] at hs
  omega

theorem dAi_alphaE (g : G) (hE : ∃ N, SuppP E N) (h1 : xf g (g.k - 1) ≠ 0)
    (h2 : xf g (g.k - 1) - sg g.s ≠ 0)
    (h3 : (xf g (g.k - 1) - sg g.s).natAbs + 1 = (xf g (g.k - 1)).natAbs) :
    ellE (actAi g) (clear E (g.k - 1)) + 1 = ellE g E := by
  have hs := stepAiE g hE (clear_agree E (g.k - 1))
  have hx' : xf (actAi g) (g.k - 1) = xf g (g.k - 1) - sg g.s := by rw [xf_actAi, if_pos rfl]
  rw [eTE_ne h1, eTE_ne (g := actAi g) (j := g.k - 1) (by rw [hx']; exact h2), hx'] at hs
  omega

theorem dAi_betaE (g : G) (hE : ∃ N, SuppP E N) (h1 : xf g (g.k - 1) = 0)
    (hH : InHullE g E (g.k - 1)) : ellE (actAi g) (clear E (g.k - 1)) + 1 = ellE g E := by
  have hs := stepAiE g hE (clear_agree E (g.k - 1))
  have hx' : xf (actAi g) (g.k - 1) = xf g (g.k - 1) - sg g.s := by rw [xf_actAi, if_pos rfl]
  have hsg := sg_cases g.s
  rw [eTE_in h1 hH, eTE_ne (g := actAi g) (j := g.k - 1) (by rw [hx']; omega), hx'] at hs
  omega

theorem dAi_gammaE (g : G) (hE : ∃ N, SuppP E N) (h1 : xf g (g.k - 1) - sg g.s = 0)
    (hH : ¬ InHullE (actAi g) (clear E (g.k - 1)) (g.k - 1)) :
    ellE (actAi g) (clear E (g.k - 1)) + 1 = ellE g E := by
  have hs := stepAiE g hE (clear_agree E (g.k - 1))
  have hx' : xf (actAi g) (g.k - 1) = xf g (g.k - 1) - sg g.s := by rw [xf_actAi, if_pos rfl]
  have hsg := sg_cases g.s
  rw [eTE_ne (g := g) (j := g.k - 1) (by omega), eTE_out (by rw [hx']; exact h1) hH] at hs
  omega

/-- case (γ) for a right move with `k < 0`: after the step and the clearing, the edge `k` is outside the hull -/
theorem hullRE (g : G) (hk : g.k ≤ -1) (hH : ¬ InHullE g E (g.k - 1))
    (hx : xf g g.k + sg g.s = 0) : ¬ InHullE (actA g) (clear E g.k) g.k := by
  rintro ⟨⟨u, hu, hmu⟩, _⟩
  apply hH
  refine ⟨?_, ⟨g.k, by omega, MkE_k g E⟩⟩
  have hk' : (actA g).k = g.k + 1 := rfl
  rcases hmu with (h | h | h | h) | h | h
  · omega
  · rw [hk'] at h; omega
  · rw [xf_actA] at h
    by_cases hu' : u = g.k
    · subst hu'; rw [if_pos rfl] at h; exact absurd hx h
    · rw [if_neg hu'] at h
      exact ⟨u, by omega, Or.inl (Or.inr (Or.inr (Or.inl (by omega))))⟩
  · rw [xf_actA] at h
    rw [if_neg (show ¬ u - 1 = g.k by omega)] at h
    exact ⟨u - 1, by omega, Or.inl (Or.inr (Or.inr (Or.inl (by omega))))⟩
  · exact ⟨u, by have := h.2; omega, Or.inr (Or.inl h.1)⟩
  · exact ⟨u - 1, by omega, Or.inr (Or.inl h.1)⟩

/-- case (γ) for a left move with `k > 0` -/
theorem hullLE (g : G) (hk : 1 ≤ g.k) (hH : ¬ InHullE g E g.k)
    (hx : xf g (g.k - 1) - sg g.s = 0) : ¬ InHullE (actAi g) (clear E (g.k - 1)) (g.k - 1) := by
  rintro ⟨_, ⟨v, hv, hmv⟩⟩
  apply hH
  refine ⟨⟨g.k, Int.le_refl _, MkE_k g E⟩, ?_⟩
  have hk' : (actAi g).k = g.k - 1 := rfl
  rcases hmv with (h | h | h | h) | h | h
  · omega
  · rw [hk'] at h; omega
  · rw [xf_actAi, if_neg (show ¬ v = g.k - 1 by omega)] at h
    refine ⟨v + 1, by omega, Or.inl (Or.inr (Or.inr (Or.inr ?_)))⟩
    rw [show v + 1 - 1 = v by omega]
    omega
  · rw [xf_actAi] at h
    by_cases hv' : v - 1 = g.k - 1
    · rw [if_pos hv', hv'] at h; exact absurd hx h
    · rw [if_neg hv'] at h
      exact ⟨v, by omega, Or.inl (Or.inr (Or.inr (Or.inr (by omega))))⟩
  · refine ⟨v + 1, by omega, Or.inr (Or.inr ?_)⟩
    rw [show v + 1 - 1 = v by omega]
    exact h.1
  · exact ⟨v, by have := h.2; omega, Or.inr (Or.inr h.1)⟩

theorem isOneE (g : G) (hs : g.s = true) (hk : g.k = 0) (h0 : ¬ InHullE g E g.k)
    (h1 : ¬ InHullE g E (g.k - 1)) : g = one ∧ ∀ j, ¬ E j := by
  have hx : ∀ j, xf g j = 0 := by
    intro j
    by_cases hj : xf g j = 0
    · exact hj
    · exfalso
      by_cases hj0 : 0 ≤ j
      · apply h0
        exact ⟨⟨g.k, Int.le_refl _, MkE_k g E⟩,
          ⟨j + 1, by omega,
            Or.inl (Or.inr (Or.inr (Or.inr (by rw [show j + 1 - 1 = j by omega]; exact hj))))⟩⟩
      · apply h1
        exact ⟨⟨j, by omega, Or.inl (Or.inr (Or.inr (Or.inl hj)))⟩, ⟨g.k, by omega, MkE_k g E⟩⟩
  refine ⟨?_, ?_⟩
  · apply G.ext' hs hk
    intro j
    have h := hx j
    have ht : tau 0 j = 0 := by unfold tau; (repeat' split) <;> omega
    unfold xf at h
    rw [hk, ht] at h
    show g.φ j = 0
    omega
  · intro j hj
    by_cases hj0 : 0 ≤ j
    · apply h0
      exact ⟨⟨g.k, Int.le_refl _, MkE_k g E⟩,
        ⟨j + 1, by omega, Or.inr (Or.inr (by rw [show j + 1 - 1 = j by omega]; exact hj))⟩⟩
    · apply h1
      exact ⟨⟨j, by omega, Or.inr (Or.inl hj)⟩, ⟨g.k, by omega, MkE_k g E⟩⟩

/-- **Descent with marks.**  One of `ν`, `a` + clearing the edge `k`, `a⁻¹` + clearing the edge `k - 1`
lowers `ellE` by one, unless `g = 1` and nothing is marked. -/
theorem descentE (g : G) (hE : ∃ N, SuppP E N) (hne : g ≠ one ∨ ∃ j, E j) :
    ellE (actNu g) E + 1 = ellE g E ∨ ellE (actA g) (clear E g.k) + 1 = ellE g E ∨
      ellE (actAi g) (clear E (g.k - 1)) + 1 = ellE g E := by
  have hX := xk_eq g
  have hY := xkm1_eq g
  have hc := cc_eq g
  have A := fun h => (Or.inr (Or.inl h) : ellE (actNu g) E + 1 = ellE g E ∨
    ellE (actA g) (clear E g.k) + 1 = ellE g E ∨ ellE (actAi g) (clear E (g.k - 1)) + 1 = ellE g E)
  have Ai := fun h => (Or.inr (Or.inr h) : ellE (actNu g) E + 1 = ellE g E ∨
    ellE (actA g) (clear E g.k) + 1 = ellE g E ∨ ellE (actAi g) (clear E (g.k - 1)) + 1 = ellE g E)
  cases hs : g.s
  · -- mode -1
    have hsg : sg g.s = -1 := by rw [hs]; rfl
    by_cases hc0 : cc g g.k ≤ -1
    · exact Or.inl (dNu_negE g hs hc0)
    rcases Int.lt_trichotomy g.k 0 with hk | hk | hk
    · by_cases h1 : 1 ≤ g.φ g.k
      · exact A (dA_alphaE g hE (by omega) (by omega) (by omega))
      by_cases h2 : g.φ (g.k - 1) ≤ -1
      · exact Ai (dAi_alphaE g hE (by omega) (by omega) (by omega))
      by_cases hH : InHullE g E (g.k - 1)
      · exact Ai (dAi_betaE g hE (by omega) hH)
      · exact A (dA_gammaE g hE (by omega) (hullRE g (by omega) hH (by omega)))
    · by_cases h1 : 1 ≤ g.φ g.k
      · exact A (dA_alphaE g hE (by omega) (by omega) (by omega))
      · exact Ai (dAi_alphaE g hE (by omega) (by omega) (by omega))
    · by_cases h1 : 1 ≤ g.φ g.k
      · exact A (dA_alphaE g hE (by omega) (by omega) (by omega))
      by_cases h2 : g.φ (g.k - 1) ≤ -1
      · exact Ai (dAi_alphaE g hE (by omega) (by omega) (by omega))
      by_cases hH : InHullE g E g.k
      · exact A (dA_betaE g hE (by omega) hH)
      · exact Ai (dAi_gammaE g hE (by omega) (hullLE g (by omega) hH (by omega)))
  · -- mode +1
    have hsg : sg g.s = 1 := by rw [hs]; rfl
    by_cases hc0 : 0 ≤ cc g g.k
    · exact Or.inl (dNu_posE g hs hc0)
    rcases Int.lt_trichotomy g.k 0 with hk | hk | hk
    · by_cases h1 : 1 ≤ g.φ (g.k - 1)
      · exact Ai (dAi_alphaE g hE (by omega) (by omega) (by omega))
      by_cases h2 : g.φ g.k ≤ -2
      · exact A (dA_alphaE g hE (by omega) (by omega) (by omega))
      by_cases hH : InHullE g E (g.k - 1)
      · exact Ai (dAi_betaE g hE (by omega) hH)
      · exact A (dA_gammaE g hE (by omega) (hullRE g (by omega) hH (by omega)))
    · by_cases h1 : g.φ g.k ≤ -1
      · exact A (dA_alphaE g hE (by omega) (by omega) (by omega))
      by_cases h2 : 1 ≤ g.φ (g.k - 1)
      · exact Ai (dAi_alphaE g hE (by omega) (by omega) (by omega))
      by_cases hH : InHullE g E g.k
      · exact A (dA_betaE g hE (by omega) hH)
      by_cases hH' : InHullE g E (g.k - 1)
      · exact Ai (dAi_betaE g hE (by omega) hH')
      obtain ⟨h1', h2'⟩ := isOneE g hs hk hH hH'
      rcases hne with hne | ⟨j, hj⟩
      · exact absurd h1' hne
      · exact absurd hj (h2' j)
    · by_cases h1 : g.φ g.k ≤ -1
      · exact A (dA_alphaE g hE (by omega) (by omega) (by omega))
      by_cases h2 : 2 ≤ g.φ (g.k - 1)
      · exact Ai (dAi_alphaE g hE (by omega) (by omega) (by omega))
      by_cases hH : InHullE g E g.k
      · exact A (dA_betaE g hE (by omega) hH)
      · exact Ai (dAi_gammaE g hE (by omega) (hullLE g (by omega) hH (by omega)))

end HTGM5

#print axioms HTGM5.descentE
