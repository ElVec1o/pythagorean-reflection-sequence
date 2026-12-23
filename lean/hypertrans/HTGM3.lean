import HTGM1
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# HTGM3: the word metric of `Γ = ⟨a, ν⟩` as a group of maps of `ℂ`

`t : ℂ` is transcendental over `ℚ` (no other hypothesis; `|t| = 1` is not needed).
`a(z) = t z + 1 - t`, `ν(z) = -z`, `a⁻¹(z) = (z - (1 - t))/t`.  A word `w = γ₁ ⋯ γₙ` is the map
`γ₁ ∘ ⋯ ∘ γₙ`, built as `evalC t w = (((id ∘ γ₁) ∘ γ₂) ∘ ⋯)`, so that `evalC (w ++ [γ]) = evalC w ∘ γ`.
The triple `(s, k, φ)` (a `HTGM1.G`) is the map `z ↦ s t^k z + (1 - t) Σ_j x_j t^j`, `x_j = 2 φ_j - τ_j`
(`gmap`; it is the paper's `z ↦ s t^k z + Σ x_j (t^j - t^{j+1})`).

Results: `evalC_eq` (every word is such a map), `gmap_injective` (the triple is determined by the
map), `metric_maps` and `wordLenC_eq` (Theorem `thm:metric` for the maps).
-/

namespace HTGM3
open HTGM1

variable (t : ℂ)

/-- the constant term `Σ_j x_j t^j` (a finite sum) -/
noncomputable def lamp (g : G) : ℂ := ∑ᶠ j : ℤ, ((xf g j : ℤ) : ℂ) * t ^ j

/-- the map of `ℂ` of the triple `g` -/
noncomputable def gmap (g : G) : ℂ → ℂ :=
  fun z => ((sg g.s : ℤ) : ℂ) * t ^ g.k * z + (1 - t) * lamp t g

/-- the three generators as maps -/
noncomputable def genC : Gen → ℂ → ℂ
  | .a => fun z => t * z + (1 - t)
  | .ai => fun z => (z - (1 - t)) / t
  | .nu => fun z => -z

/-- value of a word: `((id ∘ γ₁) ∘ γ₂) ∘ ⋯` -/
noncomputable def evalC (w : List Gen) : ℂ → ℂ := w.foldl (fun f γ => f ∘ genC t γ) id

/-! ### Finite sums -/

theorem supp_fin (g : G) : (Function.support fun j : ℤ => ((xf g j : ℤ) : ℂ) * t ^ j).Finite := by
  obtain ⟨N, hN⟩ := g.fin
  apply (Finset.Icc (-((N : ℤ) + g.k.natAbs + 1)) ((N : ℤ) + g.k.natAbs + 1)).finite_toSet.subset
  intro j hj
  by_contra hjn
  apply hj
  have : xf g j = 0 := xf_zero g hN j (by
    simp only [Finset.coe_Icc, Set.mem_Icc, not_and_or, not_le] at hjn; omega)
  simp [this]

theorem supp_single (c : ℂ) (i : ℤ) :
    (Function.support fun j : ℤ => if j = i then c else 0).Finite :=
  (Set.finite_singleton i).subset (fun j hj => by
    by_contra h
    exact hj (if_neg h))

theorem lamp_actA (g : G) : lamp t (actA g) = lamp t g + ((sg g.s : ℤ) : ℂ) * t ^ g.k := by
  unfold lamp
  have h : ∀ j : ℤ, ((xf (actA g) j : ℤ) : ℂ) * t ^ j =
      ((xf g j : ℤ) : ℂ) * t ^ j + (if j = g.k then ((sg g.s : ℤ) : ℂ) * t ^ g.k else 0) := by
    intro j
    rw [xf_actA]
    by_cases hj : j = g.k
    · subst hj; simp only [if_true]; push_cast; ring
    · simp only [if_neg hj]; push_cast; ring
  rw [finsum_congr h, finsum_add_distrib (supp_fin t g) (supp_single _ _),
    finsum_eq_single _ g.k (fun j hj => if_neg hj)]
  simp

theorem lamp_actAi (g : G) : lamp t (actAi g) = lamp t g - ((sg g.s : ℤ) : ℂ) * t ^ (g.k - 1) := by
  unfold lamp
  have h : ∀ j : ℤ, ((xf (actAi g) j : ℤ) : ℂ) * t ^ j =
      ((xf g j : ℤ) : ℂ) * t ^ j +
        (if j = g.k - 1 then -(((sg g.s : ℤ) : ℂ) * t ^ (g.k - 1)) else 0) := by
    intro j
    rw [xf_actAi]
    by_cases hj : j = g.k - 1
    · subst hj; simp only [if_true]; push_cast; ring
    · simp only [if_neg hj]; push_cast; ring
  rw [finsum_congr h, finsum_add_distrib (supp_fin t g) (supp_single _ _),
    finsum_eq_single _ (g.k - 1) (fun j hj => if_neg hj)]
  simp [sub_eq_add_neg]

theorem lamp_one : lamp t one = 0 := by
  unfold lamp
  simp [xf_one]

/-! ### Words are the maps `gmap` -/

variable {t}

theorem gmap_actA (ht : t ≠ 0) (g : G) : gmap t (actA g) = gmap t g ∘ genC t .a := by
  funext z
  have hk : (actA g).k = g.k + 1 := rfl
  have hs : (actA g).s = g.s := rfl
  simp only [gmap, Function.comp, genC, hk, hs, lamp_actA, zpow_add₀ ht, zpow_one]
  ring

theorem gmap_actAi (ht : t ≠ 0) (g : G) : gmap t (actAi g) = gmap t g ∘ genC t .ai := by
  funext z
  have hk : (actAi g).k = g.k - 1 := rfl
  have hs : (actAi g).s = g.s := rfl
  have e : t ^ g.k = t ^ (g.k - 1) * t := by
    rw [← zpow_add_one₀ ht]; congr 1; omega
  simp only [gmap, Function.comp, genC, hk, hs, lamp_actAi, e]
  field_simp
  ring

theorem gmap_actNu (g : G) : gmap t (actNu g) = gmap t g ∘ genC t .nu := by
  funext z
  have hs : sg (!g.s) = - sg g.s := by cases g.s <;> simp [sg]
  have hl : lamp t (actNu g) = lamp t g := rfl
  simp only [gmap, Function.comp, genC]
  show ((sg (!g.s) : ℤ) : ℂ) * t ^ g.k * z + (1 - t) * lamp t (actNu g) = _
  rw [hs, hl]; push_cast; ring

theorem gmap_act (ht : t ≠ 0) (g : G) (γ : Gen) : gmap t (act g γ) = gmap t g ∘ genC t γ := by
  cases γ
  · exact gmap_actA ht g
  · exact gmap_actAi ht g
  · exact gmap_actNu g

theorem gmap_one : gmap t one = id := by
  funext z
  have h1 : one.k = 0 := rfl
  have h2 : one.s = true := rfl
  simp only [gmap, h1, h2, lamp_one]
  simp [sg]

theorem foldl_gmap (ht : t ≠ 0) (w : List Gen) :
    ∀ (g : G) (f : ℂ → ℂ), f = gmap t g →
      w.foldl (fun f γ => f ∘ genC t γ) f = gmap t (w.foldl act g) := by
  induction w with
  | nil => intro g f h; simpa using h
  | cons γ w ih =>
    intro g f h
    simp only [List.foldl]
    exact ih (act g γ) _ (by rw [gmap_act ht, h])

/-- every word is the map of the triple it evaluates to in the model -/
theorem evalC_eq (ht : t ≠ 0) (w : List Gen) : evalC t w = gmap t (eval w) :=
  foldl_gmap ht w one id gmap_one.symm

/-! ### Transcendence: the map determines the triple -/

open Polynomial in
theorem pow_eq_pm (ht : Transcendental ℚ t) (n : ℤ) (c : ℂ) (hc : c = 1 ∨ c = -1) (h : t ^ n = c) :
    n = 0 := by
  by_contra hn
  have hm : 0 < n.natAbs := Int.natAbs_pos.mpr hn
  have h0 : t ≠ 0 := by
    intro h0; apply ht; exact ⟨X, X_ne_zero, by simp [h0]⟩
  have key : t ^ n.natAbs = c := by
    rcases Int.natAbs_eq n with e | e
    · have h' := h
      rw [e, zpow_natCast] at h'
      exact h'
    · have h' := h
      rw [e, zpow_neg, zpow_natCast] at h'
      have : t ^ n.natAbs = c⁻¹ := by rw [← h', inv_inv]
      rw [this]; rcases hc with rfl | rfl <;> simp
  apply ht
  refine ⟨X ^ n.natAbs - C ((if c = 1 then 1 else -1 : ℚ)), X_pow_sub_C_ne_zero hm _, ?_⟩
  rcases hc with rfl | rfl
  · simp [key]
  · have : ¬ ((-1 : ℂ) = 1) := by norm_num
    simp [this, key]

open Polynomial in
theorem finsum_zero_coeff (ht : Transcendental ℚ t) (d : ℤ → ℤ) (M : ℕ)
    (hd : ∀ j : ℤ, (M : ℤ) ≤ j ∨ j < -(M : ℤ) → d j = 0)
    (hs : ∑ᶠ j : ℤ, (d j : ℂ) * t ^ j = 0) : ∀ j, d j = 0 := by
  have h0 : t ≠ 0 := by
    intro h0; apply ht; exact ⟨X, X_ne_zero, by simp [h0]⟩
  let S : Finset ℤ := (Finset.range (2 * M)).image (fun i : ℕ => (i : ℤ) - M)
  have hsub : Function.support (fun j : ℤ => (d j : ℂ) * t ^ j) ⊆ (S : Set ℤ) := by
    intro j hj
    by_contra hjn
    apply hj
    have : d j = 0 := by
      apply hd
      by_contra hcon
      push Not at hcon
      apply hjn
      simp only [S, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
      exact ⟨(j + M).toNat, by omega, by omega⟩
    simp [this]
  rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_image (by intro a _ b _ h; simp only at h; omega)] at hs
  let p : ℚ[X] := ∑ i ∈ Finset.range (2 * M), C ((d ((i : ℤ) - M) : ℤ) : ℚ) * X ^ i
  have hp : aeval t p = 0 := by
    have : aeval t p = t ^ M * ∑ i ∈ Finset.range (2 * M), (d ((i : ℤ) - M) : ℂ) * t ^ ((i : ℤ) - M) := by
      simp only [p, map_sum, map_mul, aeval_C, aeval_X_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have : t ^ ((i : ℤ) - M) * t ^ M = t ^ i := by
        rw [← zpow_natCast t M, ← zpow_add₀ h0]; simp
      simp only [map_intCast, eq_ratCast]
      push_cast
      rw [← this]; ring
    rw [this, hs, mul_zero]
  have hp0 : p = 0 := by
    by_contra hne
    exact ht ⟨p, hne, hp⟩
  intro j
  by_cases hj : (M : ℤ) ≤ j ∨ j < -(M : ℤ)
  · exact hd j hj
  · push Not at hj
    have hc : p.coeff (j + M).toNat = 0 := by rw [hp0]; simp
    have : p.coeff (j + M).toNat = ((d j : ℤ) : ℚ) := by
      simp only [p, finsetSum_coeff, coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single (j + M).toNat]
      · simp; congr 1; omega
      · intro b _ hb
        rw [if_neg]; omega
      · intro hb; exfalso; apply hb; simp; omega
    rw [this] at hc
    exact_mod_cast hc

theorem xf_bound (g : G) : ∃ M : ℕ, ∀ j : ℤ, (M : ℤ) ≤ j ∨ j < -(M : ℤ) → xf g j = 0 := by
  obtain ⟨N, hN⟩ := g.fin
  exact ⟨N + g.k.natAbs + 1, fun j hj => xf_zero g hN j (by omega)⟩

theorem gmap_injective (ht : Transcendental ℚ t) {g h : G} (e : gmap t g = gmap t h) : g = h := by
  have h0 : t ≠ 0 := by
    intro h0; apply ht; exact ⟨Polynomial.X, Polynomial.X_ne_zero, by simp [h0]⟩
  have h1 : (1 : ℂ) - t ≠ 0 := by
    intro h1
    have := pow_eq_pm ht 1 1 (Or.inl rfl) (by rw [zpow_one]; linear_combination -h1)
    omega
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  simp only [gmap, mul_zero, zero_add, mul_one] at e0 e1
  have el : lamp t g = lamp t h := mul_left_cancel₀ h1 e0
  rw [el] at e1
  have e2 : ((sg g.s : ℤ) : ℂ) * t ^ g.k = ((sg h.s : ℤ) : ℂ) * t ^ h.k := by linear_combination e1
  have hk : g.k = h.k ∧ g.s = h.s := by
    have hinj : ∀ a b : Bool, sg a = sg b → a = b := by
      intro a b; cases a <;> cases b <;> simp [sg]
    have hsg := sg_cases g.s
    have hsh := sg_cases h.s
    have key : ∀ (c : ℂ), (c = 1 ∨ c = -1) → t ^ (g.k - h.k) = c → g.k - h.k = 0 ∧ c = 1 :=
      fun c hc hcc => by
        have := pow_eq_pm ht _ c hc hcc
        refine ⟨this, ?_⟩
        rw [this, zpow_zero] at hcc; exact hcc.symm
    have hq : t ^ (g.k - h.k) * t ^ h.k = t ^ g.k := by
      rw [← zpow_add₀ h0]; congr 1; ring
    rcases hsg with hg | hg <;> rcases hsh with hh | hh <;> rw [hg, hh] at e2 <;> push_cast at e2
    · obtain ⟨hd, -⟩ := key 1 (Or.inl rfl) (by
        have : t ^ (g.k - h.k) * t ^ h.k = 1 * t ^ h.k := by rw [hq]; linear_combination e2
        exact mul_right_cancel₀ (zpow_ne_zero _ h0) (by simpa using this))
      exact ⟨by omega, hinj _ _ (by rw [hg, hh])⟩
    · exfalso
      obtain ⟨-, hc⟩ := key (-1) (Or.inr rfl) (by
        have : t ^ (g.k - h.k) * t ^ h.k = (-1) * t ^ h.k := by rw [hq]; linear_combination e2
        exact mul_right_cancel₀ (zpow_ne_zero _ h0) this)
      norm_num at hc
    · exfalso
      obtain ⟨-, hc⟩ := key (-1) (Or.inr rfl) (by
        have : t ^ (g.k - h.k) * t ^ h.k = (-1) * t ^ h.k := by rw [hq]; linear_combination -e2
        exact mul_right_cancel₀ (zpow_ne_zero _ h0) this)
      norm_num at hc
    · obtain ⟨hd, -⟩ := key 1 (Or.inl rfl) (by
        have : t ^ (g.k - h.k) * t ^ h.k = 1 * t ^ h.k := by rw [hq]; linear_combination -e2
        exact mul_right_cancel₀ (zpow_ne_zero _ h0) (by simpa using this))
      exact ⟨by omega, hinj _ _ (by rw [hg, hh])⟩
  obtain ⟨hk, hs⟩ := hk
  obtain ⟨M1, hM1⟩ := xf_bound g
  obtain ⟨M2, hM2⟩ := xf_bound h
  have hx : ∀ j, xf g j = xf h j := by
    have := finsum_zero_coeff ht (fun j => xf g j - xf h j) (max M1 M2) (by
      intro j hj
      have a1 := hM1 j (by omega)
      have a2 := hM2 j (by omega)
      simp [a1, a2]) (by
      have f1 := supp_fin t g
      have f2 := supp_fin t h
      have : ∑ᶠ j : ℤ, (((xf g j - xf h j : ℤ)) : ℂ) * t ^ j
          = lamp t g - lamp t h := by
        unfold lamp
        rw [← finsum_sub_distrib f1 f2]
        exact finsum_congr (fun j => by push_cast; ring)
      rw [this, el, sub_self])
    intro j; have := this j; simp only at this; omega
  refine G.ext' hs hk (fun j => ?_)
  have := hx j
  unfold xf at this
  rw [hk] at this
  omega

/-! ### The word metric for the maps -/

/-- Theorem `thm:metric` for maps: every triple is a map of the group, with a word of length `ℓ`,
and no word for that map is shorter. -/
theorem metric_maps (ht : Transcendental ℚ t) (g : G) :
    (∃ w : List Gen, evalC t w = gmap t g ∧ w.length = ell g) ∧
    ∀ w : List Gen, evalC t w = gmap t g → ell g ≤ w.length := by
  have h0 : t ≠ 0 := by
    intro h0; apply ht; exact ⟨Polynomial.X, Polynomial.X_ne_zero, by simp [h0]⟩
  refine ⟨?_, fun w hw => ?_⟩
  · obtain ⟨w, hw, hl⟩ := exists_word g
    exact ⟨w, by rw [evalC_eq h0, hw], hl⟩
  · rw [evalC_eq h0] at hw
    have := gmap_injective ht hw
    rw [← this]
    exact ell_le_length w

/-- word length of a map of `ℂ` with respect to `{a, a⁻¹, ν}` -/
noncomputable def wordLenC (t : ℂ) (f : ℂ → ℂ) : ℕ :=
  sInf {n | ∃ w : List Gen, evalC t w = f ∧ w.length = n}

theorem wordLenC_eq (ht : Transcendental ℚ t) (g : G) : wordLenC t (gmap t g) = ell g := by
  obtain ⟨⟨w, hw, hl⟩, hlow⟩ := metric_maps ht g
  apply le_antisymm
  · exact Nat.sInf_le ⟨w, hw, hl⟩
  · have hmem : wordLenC t (gmap t g) ∈
        {n | ∃ w : List Gen, evalC t w = gmap t g ∧ w.length = n} :=
      Nat.sInf_mem ⟨ell g, w, hw, hl⟩
    obtain ⟨v, hv, hvl⟩ := hmem
    rw [← hvl]; exact hlow v hv

/-- every element of `Γ` (value of a word) is the map of a triple, and `wordLenC` of it is `ℓ` -/
theorem word_is_triple (ht : Transcendental ℚ t) (w : List Gen) :
    ∃ g : G, evalC t w = gmap t g ∧ wordLenC t (evalC t w) = ell g := by
  have h0 : t ≠ 0 := by
    intro h0; apply ht; exact ⟨Polynomial.X, Polynomial.X_ne_zero, by simp [h0]⟩
  exact ⟨eval w, evalC_eq h0 w, by rw [evalC_eq h0]; exact wordLenC_eq ht _⟩

end HTGM3

#print axioms HTGM3.metric_maps
#print axioms HTGM3.wordLenC_eq
#print axioms HTGM3.gmap_injective
#print axioms HTGM3.word_is_triple
