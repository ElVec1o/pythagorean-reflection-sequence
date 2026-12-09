/-
GamLengthH.lean  --  core Lean 4 (v4.13.0); imports `GamModel` (and through it `GammaMetric`).

gamma.tex, Proposition `prop:rational`, step "The metric on Γ⁺":
  for every g = (+1, k, x) ∈ Γ⁺,   |g|_{S₀} = Σ_{j edge of hull(g)} w(x_j) = E(g),
  w(0) = 2, w(y) = |y|, with |·|_{S₀} the TRUE word length (least length of a word over
  S₀ = {a^{±1}, b^{±1}}, b = ν a ν); and every s = +1 triple is reached, i.e. Γ⁺ = ⟨a, b⟩.

`E g = fsum (eT g)` is the edge part of `GammaMetric.ell` (`eT g j = w(x_j)` on hull edges, `0`
off the hull, hull = `GammaMetric.InHull`, the smallest vertex interval containing `0`, `k` and the
endpoints of every edge with `x_j ≠ 0`), exactly the paper's `E(g)`.

Proof route (differs from the paper's, same statement):
  lower bound: `E` is 1-Lipschitz along `a^{±1}` (from `GammaMetric.stepA/stepAi/eT_step`) and
  invariant under `ν`, hence along `b^{±1} = ν a^{±1} ν`; `E(1) = 0`.  (The paper counts crossings.)
  upper bound: every `g ≠ 1` in `Γ⁺` has an `S₀`-neighbour with `E` one smaller (`descentH`,
  built from `GammaMetric`'s case lemmas `dA_*`, `dAi_*`, `hullL`, `hullR`, `isOne`), then induction.
  (The paper uses an Euler trail; the descent replaces it.)

Main results: `lengthH`, `wordLengthH_eq`, `gammaPlus_eq_span`.
No `sorry`, no `native_decide`, no new axioms.
-/
import GamModel

namespace GamLengthH

open GammaMetric GamModel
open Classical

/-- the edge part `E(g) = Σ_hull w(x_j)` -/
noncomputable def E (g : G) : Nat := fsum (eT g)

theorem E_stepA (g : G) : E (actA g) + eT g g.k = E g + eT (actA g) g.k := by
  have h := stepA g
  have hV : fsum (vT (actA g)) = fsum (vT g) := by rw [funext (vT_actA g)]
  unfold ell at h; unfold E; omega

theorem E_stepAi (g : G) : E (actAi g) + eT g (g.k - 1) = E g + eT (actAi g) (g.k - 1) := by
  have h := stepAi g
  have hV : fsum (vT (actAi g)) = fsum (vT g) := by rw [funext (vT_actAi g)]
  unfold ell at h; unfold E; omega

theorem E_nu (g : G) : E (actNu g) = E g := rfl

theorem E_one : E one = 0 := by
  have h := ell_one
  unfold ell at h; unfold E; omega

theorem E_actA_le (g : G) : E (actA g) ≤ E g + 1 := by
  have h := E_stepA g
  have hs := eT_step (g := g) (h := actA g) (j := g.k) (by
    rw [xf_actA, if_pos rfl]; rcases sg_cases g.s with e | e <;> rw [e] <;> omega)
  omega

theorem E_actAi_le (g : G) : E (actAi g) ≤ E g + 1 := by
  have h := E_stepAi g
  have hs := eT_step (g := g) (h := actAi g) (j := g.k - 1) (by
    rw [xf_actAi, if_pos rfl]; rcases sg_cases g.s with e | e <;> rw [e] <;> omega)
  omega

theorem E_actH_le (g : G) (γ : S0) : E (actH g γ) ≤ E g + 1 := by
  cases γ
  · exact E_actA_le g
  · exact E_actAi_le g
  · show E (actNu (actA (actNu g))) ≤ E g + 1
    rw [E_nu]; exact E_actA_le (actNu g)
  · show E (actNu (actAi (actNu g))) ≤ E g + 1
    rw [E_nu]; exact E_actAi_le (actNu g)

theorem E_foldl (w : List S0) : ∀ g : G, E (w.foldl actH g) ≤ E g + w.length := by
  induction w with
  | nil => intro g; simp
  | cons γ w ih =>
    intro g
    have h1 := ih (actH g γ)
    have h2 := E_actH_le g γ
    simp only [List.foldl, List.length_cons]
    omega

/-- lower bound: every word over `S₀` for `g` has length `≥ E(g)` -/
theorem E_le_length (w : List S0) : E (evalH w) ≤ w.length := by
  have := E_foldl w one
  rw [E_one] at this
  unfold evalH
  omega

/-! ## descent -/

theorem eA (g : G) (h : ell (actA g) + 1 = ell g) : E (actA g) + 1 = E g := by
  have hV : fsum (vT (actA g)) = fsum (vT g) := by rw [funext (vT_actA g)]
  unfold ell at h; unfold E; omega

theorem eAi (g : G) (h : ell (actAi g) + 1 = ell g) : E (actAi g) + 1 = E g := by
  have hV : fsum (vT (actAi g)) = fsum (vT g) := by rw [funext (vT_actAi g)]
  unfold ell at h; unfold E; omega

theorem eB (g : G) (h : ell (actA (actNu g)) + 1 = ell (actNu g)) : E (actB g) + 1 = E g := by
  show E (actNu (actA (actNu g))) + 1 = E g
  rw [E_nu]; exact eA (actNu g) h

theorem eBi (g : G) (h : ell (actAi (actNu g)) + 1 = ell (actNu g)) :
    E (actBi g) + 1 = E g := by
  show E (actNu (actAi (actNu g))) + 1 = E g
  rw [E_nu]; exact eAi (actNu g) h

theorem sgN {g : G} (hs : g.s = true) : sg (actNu g).s = -1 := by
  show sg (!g.s) = -1; rw [hs]; rfl

/-- every `g ≠ 1` in `Γ⁺` has an `S₀`-neighbour with `E` one smaller -/
theorem descentH (g : G) (hs : g.s = true) (hg : g ≠ one) :
    ∃ γ : S0, E (actH g γ) + 1 = E g := by
  have hX := xk_eq g
  have hY := xkm1_eq g
  have hsg : sg g.s = 1 := by rw [hs]; rfl
  have hn := sgN hs
  have kN : (actNu g).k = g.k := rfl
  have xN : ∀ j, xf (actNu g) j = xf g j := fun _ => rfl
  rcases Int.lt_trichotomy g.k 0 with hk | hk | hk
  · -- k < 0 : x_k = 2φ_k + 1 odd, x_{k-1} = 2φ_{k-1} even
    by_cases h1 : 1 ≤ g.φ (g.k - 1)
    · exact ⟨.ai, eAi g (dAi_alpha g (by omega) (by omega) (by omega))⟩
    by_cases h2 : g.φ (g.k - 1) ≤ -1
    · exact ⟨.bi, eBi g (dAi_alpha (actNu g) (by rw [kN, xN]; omega)
        (by rw [kN, xN, hn]; omega) (by rw [kN, xN, hn]; omega))⟩
    by_cases hH : InHull g (g.k - 1)
    · exact ⟨.ai, eAi g (dAi_beta g (by omega) hH)⟩
    by_cases h3 : 1 ≤ g.φ g.k
    · exact ⟨.b, eB g (dA_alpha (actNu g) (by rw [kN, xN]; omega)
        (by rw [kN, xN, hn]; omega) (by rw [kN, xN, hn]; omega))⟩
    by_cases h4 : g.φ g.k ≤ -2
    · exact ⟨.a, eA g (dA_alpha g (by omega) (by omega) (by omega))⟩
    by_cases h5 : g.φ g.k = 0
    · have hx : xf (actNu g) (actNu g).k + sg (actNu g).s = 0 := by rw [kN, xN, hn]; omega
      exact ⟨.b, eB g (dA_gamma (actNu g) hx (hullR (actNu g) (by rw [kN]; omega) hH hx))⟩
    · have hx : xf g g.k + sg g.s = 0 := by omega
      exact ⟨.a, eA g (dA_gamma g hx (hullR g (by omega) hH hx))⟩
  · -- k = 0
    by_cases h1 : g.φ g.k ≤ -1
    · exact ⟨.a, eA g (dA_alpha g (by omega) (by omega) (by omega))⟩
    by_cases h2 : 1 ≤ g.φ g.k
    · exact ⟨.b, eB g (dA_alpha (actNu g) (by rw [kN, xN]; omega)
        (by rw [kN, xN, hn]; omega) (by rw [kN, xN, hn]; omega))⟩
    by_cases h3 : 1 ≤ g.φ (g.k - 1)
    · exact ⟨.ai, eAi g (dAi_alpha g (by omega) (by omega) (by omega))⟩
    by_cases h4 : g.φ (g.k - 1) ≤ -1
    · exact ⟨.bi, eBi g (dAi_alpha (actNu g) (by rw [kN, xN]; omega)
        (by rw [kN, xN, hn]; omega) (by rw [kN, xN, hn]; omega))⟩
    by_cases hH : InHull g g.k
    · exact ⟨.a, eA g (dA_beta g (by omega) hH)⟩
    by_cases hH' : InHull g (g.k - 1)
    · exact ⟨.ai, eAi g (dAi_beta g (by omega) hH')⟩
    exact absurd (isOne g hs hk hH hH') hg
  · -- k > 0 : x_k = 2φ_k even, x_{k-1} = 2φ_{k-1} - 1 odd
    by_cases h1 : g.φ g.k ≤ -1
    · exact ⟨.a, eA g (dA_alpha g (by omega) (by omega) (by omega))⟩
    by_cases h2 : 1 ≤ g.φ g.k
    · exact ⟨.b, eB g (dA_alpha (actNu g) (by rw [kN, xN]; omega)
        (by rw [kN, xN, hn]; omega) (by rw [kN, xN, hn]; omega))⟩
    by_cases hH : InHull g g.k
    · exact ⟨.a, eA g (dA_beta g (by omega) hH)⟩
    by_cases h3 : 2 ≤ g.φ (g.k - 1)
    · exact ⟨.ai, eAi g (dAi_alpha g (by omega) (by omega) (by omega))⟩
    by_cases h4 : g.φ (g.k - 1) ≤ -1
    · exact ⟨.bi, eBi g (dAi_alpha (actNu g) (by rw [kN, xN]; omega)
        (by rw [kN, xN, hn]; omega) (by rw [kN, xN, hn]; omega))⟩
    by_cases h5 : g.φ (g.k - 1) = 1
    · have hx : xf g (g.k - 1) - sg g.s = 0 := by omega
      exact ⟨.ai, eAi g (dAi_gamma g hx (hullL g (by omega) hH hx))⟩
    · have hx : xf (actNu g) ((actNu g).k - 1) - sg (actNu g).s = 0 := by
        rw [kN, xN, hn]; omega
      exact ⟨.bi, eBi g (dAi_gamma (actNu g) hx (hullL (actNu g) (by rw [kN]; omega) hH hx))⟩

/-! ## upper bound and the theorem -/

theorem evalH_append (w : List S0) (γ : S0) : evalH (w ++ [γ]) = actH (evalH w) γ := by
  simp [evalH, List.foldl_append]

theorem upperH : ∀ n : Nat, ∀ g : G, g.s = true → E g = n →
    ∃ w : List S0, evalH w = g ∧ w.length = n := by
  intro n
  induction n with
  | zero =>
    intro g hs hg
    by_cases h1 : g = one
    · exact ⟨[], by rw [h1]; rfl, rfl⟩
    · obtain ⟨γ, hγ⟩ := descentH g hs h1
      omega
  | succ n ih =>
    intro g hs hg
    by_cases h1 : g = one
    · rw [h1, E_one] at hg; omega
    · obtain ⟨γ, hγ⟩ := descentH g hs h1
      obtain ⟨w, hw, hl⟩ := ih (actH g γ) (actH_s g γ hs) (by omega)
      refine ⟨w ++ [γ.inv], ?_, ?_⟩
      · rw [evalH_append, hw, actH_inv]
      · simp [hl]

theorem exists_wordH (g : G) (hs : g.s = true) : ∃ w : List S0, evalH w = g ∧ w.length = E g :=
  upperH (E g) g hs rfl

/-- `Γ⁺ = ⟨a, b⟩` in the model: the triples with `s = +1` are exactly the values of `S₀`-words -/
theorem gammaPlus_eq_span (g : G) : g.s = true ↔ ∃ w : List S0, evalH w = g :=
  ⟨fun hs => let ⟨w, hw, _⟩ := exists_wordH g hs; ⟨w, hw⟩,
   fun ⟨w, hw⟩ => hw ▸ evalH_s w⟩

/-- word length over `S₀` (least length of a word; `0` if unreachable, which happens only off `Γ⁺`) -/
def ReachH (g : G) (n : Nat) : Prop := ∃ w : List S0, evalH w = g ∧ w.length = n

noncomputable def wordLengthH (g : G) : Nat :=
  if h : ∃ n, ReachH g n then least (ReachH g) (Classical.choose h) else 0

theorem wordLengthH_spec {g : G} {n : Nat} (h : ReachH g n) :
    ReachH g (wordLengthH g) ∧ ∀ m, m < wordLengthH g → ¬ ReachH g m := by
  have hex : ∃ n, ReachH g n := ⟨n, h⟩
  unfold wordLengthH
  rw [dif_pos hex]
  exact least_spec (Classical.choose_spec hex)

/-- **The metric on `Γ⁺`.** `|g|_{S₀} = E(g)` for every `g` with `s = +1`. -/
theorem wordLengthH_eq (g : G) (hs : g.s = true) : wordLengthH g = E g := by
  have hR : ReachH g (E g) := exists_wordH g hs
  obtain ⟨hW, hmin⟩ := wordLengthH_spec hR
  obtain ⟨w, hw, hl⟩ := hW
  have h1 : E g ≤ wordLengthH g := by rw [← hl, ← hw]; exact E_le_length w
  have h2 : wordLengthH g ≤ E g := by
    by_cases h : wordLengthH g ≤ E g
    · exact h
    · exact absurd hR (hmin _ (by omega))
  omega

/-- unpacked: a word of length `E(g)` exists, none is shorter, and `|g|_{S₀} = E(g)` -/
theorem lengthH (g : G) (hs : g.s = true) :
    wordLengthH g = E g ∧ (∃ w : List S0, evalH w = g ∧ w.length = E g) ∧
    ∀ w : List S0, evalH w = g → E g ≤ w.length :=
  ⟨wordLengthH_eq g hs, exists_wordH g hs, fun w hw => hw ▸ E_le_length w⟩

end GamLengthH

#print axioms GamLengthH.E_le_length
#print axioms GamLengthH.descentH
#print axioms GamLengthH.gammaPlus_eq_span
#print axioms GamLengthH.wordLengthH_eq
#print axioms GamLengthH.lengthH
