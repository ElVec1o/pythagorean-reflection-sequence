/-
DevCor.lean  --  Mathlib-free (Lean core v4.13.0).  Imports DevQuad.

The arithmetic content of Corollary cor:rational of deviation_depth.tex.  Throughout,
n_T = λ(c, e)/2 is thm:quad (DevQuad, CONDITIONAL on `KerHyp`); the passage from the triangle
(β², or the legs) to (c, e) via ζ + ζ⁻¹ = 2(1 − β²)/(1 + β²) in lowest terms is NOT formalized
(algebraic numbers); the legs recipe is taken as the definition `legC`, `legE`.

* (a) `n_bounds`: 6c < n_T < 9c.  `nine_shapes`: the nine tabulated values.  `legs_cases`:
  for unequal legs with no common factor 2, 3 or 5 (in particular coprime legs), n_T = 33 exactly
  for (1,2), n_T = 39 for (1,3), and n_T ≥ 87 otherwise.  `legs_coprime`: the nine (c, e) are
  in lowest terms (Bézout).
* (b) `cor_b`: λ ≥ 26, with equality iff (c, e) = (2, 1); `beta_half`: e/c = 1/2 iff
  β² ∈ {3/5, 5/3}.
* (c) `phi_span_bound`: Φ(b) ≥ 4(span + 1) + 2, equality iff all |b_k| ≤ 1.  `cor_c`: if every
  nonzero b ∈ M has span ≥ 4 or Φ(b) ≥ 26 (the algebraic input: deg μ_T is even, so either
  deg μ_T ≥ 4 or μ_T is quadratic — `quad_hM` discharges the quadratic case formally), then
  Φ ≥ 22 on M, with equality iff span = 4 and all |b_k| ≤ 1.  `example_poly`: Φ = 22 for
  t⁴ − t³ − t² − t + 1.
-/
import DevQuad

namespace Dev

def nT (c e : Int) : Int := lam c e / 2

/-! ## (a) -/

theorem lam_even_bounds {c e : Int} (hc : 2 ≤ c) (he : 0 < e) (he2 : e < 2 * c) (hne : e ≠ c) :
    12 * c < lam c e ∧ lam c e < 18 * c ∧ lam c e % 2 = 0 := by
  have := lam_spec c e; omega

theorem n_bounds {c e : Int} (hc : 2 ≤ c) (he : 0 < e) (he2 : e < 2 * c) (hne : e ≠ c) :
    6 * c < nT c e ∧ nT c e < 9 * c := by
  have := lam_even_bounds hc he he2 hne; unfold nT; omega

def legC (a b : Int) : Int := if (a + b) % 2 = 1 then a * a + b * b else (a * a + b * b) / 2
def legE (a b : Int) : Int :=
  if (a + b) % 2 = 1 then 2 * iabs (a * a - b * b) else iabs (a * a - b * b)

theorem nine_shapes :
    (legC 1 2, legE 1 2, nT (legC 1 2) (legE 1 2)) = (5, 6, 33) ∧
    (legC 1 3, legE 1 3, nT (legC 1 3) (legE 1 3)) = (5, 8, 39) ∧
    (legC 2 3, legE 2 3, nT (legC 2 3) (legE 2 3)) = (13, 10, 87) ∧
    (legC 1 5, legE 1 5, nT (legC 1 5) (legE 1 5)) = (13, 24, 111) ∧
    (legC 3 5, legE 3 5, nT (legC 3 5) (legE 3 5)) = (17, 16, 105) ∧
    (legC 1 4, legE 1 4, nT (legC 1 4) (legE 1 4)) = (17, 30, 141) ∧
    (legC 3 4, legE 3 4, nT (legC 3 4) (legE 3 4)) = (25, 14, 164) ∧
    (legC 2 5, legE 2 5, nT (legC 2 5) (legE 2 5)) = (29, 42, 213) ∧
    (legC 4 5, legE 4 5, nT (legC 4 5) (legE 4 5)) = (41, 18, 264) := by
  decide

/-- the nine (c, e) are coprime (Bézout witnesses) and satisfy the hypotheses of thm:quad -/
theorem legs_coprime :
    (∃ x y : Int, 5 * x + 6 * y = 1) ∧ (∃ x y : Int, 5 * x + 8 * y = 1) ∧
    (∃ x y : Int, 13 * x + 10 * y = 1) ∧ (∃ x y : Int, 13 * x + 24 * y = 1) ∧
    (∃ x y : Int, 17 * x + 16 * y = 1) ∧ (∃ x y : Int, 17 * x + 30 * y = 1) ∧
    (∃ x y : Int, 25 * x + 14 * y = 1) ∧ (∃ x y : Int, 29 * x + 42 * y = 1) ∧
    (∃ x y : Int, 41 * x + 18 * y = 1) :=
  ⟨⟨-1, 1, by decide⟩, ⟨-3, 2, by decide⟩, ⟨-3, 4, by decide⟩, ⟨-11, 6, by decide⟩,
   ⟨1, -1, by decide⟩, ⟨-7, 4, by decide⟩, ⟨-5, 9, by decide⟩, ⟨-13, 9, by decide⟩,
   ⟨-7, 16, by decide⟩⟩

theorem lam_ge_12c {c e : Int} (he : 0 ≤ e) : 12 * c ≤ lam c e := by
  have := lam_spec c e; omega

/-- **cor:rational(a)**, the leg part -/
theorem legs_cases (a b : Int) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b)
    (h2 : ¬(a % 2 = 0 ∧ b % 2 = 0)) (h3 : ¬(a % 3 = 0 ∧ b % 3 = 0))
    (h5 : ¬(a % 5 = 0 ∧ b % 5 = 0)) :
    ((a = 1 ∧ b = 2 ∨ a = 2 ∧ b = 1) ∧ nT (legC a b) (legE a b) = 33) ∨
    ((a = 1 ∧ b = 3 ∨ a = 3 ∧ b = 1) ∧ nT (legC a b) (legE a b) = 39) ∨
    87 ≤ nT (legC a b) (legE a b) := by
  by_cases hsmall : a ≤ 5 ∧ b ≤ 5
  · have ha' : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
    have hb' : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by omega
    revert hab h2 h3 h5
    rcases ha' with rfl | rfl | rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl | rfl | rfl <;>
      decide
  · right; right
    have hsq : 37 ≤ a * a + b * b := by
      have hb1 : 1 ≤ b * b := Int.mul_le_mul hb hb (by decide) (by omega)
      have ha1 : 1 ≤ a * a := Int.mul_le_mul ha ha (by decide) (by omega)
      by_cases h6 : 6 ≤ a
      · have : 6 * 6 ≤ a * a := Int.mul_le_mul h6 h6 (by decide) (by omega)
        omega
      · have h6' : 6 ≤ b := by omega
        have : 6 * 6 ≤ b * b := Int.mul_le_mul h6' h6' (by decide) (by omega)
        omega
    have hc : 18 ≤ legC a b := by unfold legC; split <;> omega
    have he : 0 ≤ legE a b := by
      unfold legE; have := iabs_nonneg (a * a - b * b); split <;> omega
    have := lam_ge_12c (c := legC a b) he
    unfold nT; omega

/-! ## (b) -/

/-- **cor:rational(b)**: n_T ≥ 13, with equality iff (c, e) = (2, 1) -/
theorem cor_b {c e : Int} (hc : 2 ≤ c) (he : 0 < e) (he2 : e < 2 * c) (hne : e ≠ c) :
    13 ≤ nT c e ∧ (nT c e = 13 ↔ c = 2 ∧ e = 1) := by
  have := lam_spec c e; unfold nT; omega

/-- with ζ + ζ⁻¹ = 2(Q − P)/(Q + P) for β² = P/Q: e/c = 1/2 iff β² ∈ {3/5, 5/3} -/
theorem beta_half (P Q : Int) (hP : 0 < P) (hQ : 0 < Q) :
    2 * iabs (2 * (Q - P)) = Q + P ↔ (5 * P = 3 * Q ∨ 3 * P = 5 * Q) := by
  have := iabs_def (2 * (Q - P)); omega

/-! ## (c) -/

theorem sumI_one (a : Int) : ∀ n : Nat, sumI (fun _ => (1 : Int)) a n = n
  | 0 => rfl
  | n + 1 => by rw [sumI_succ, sumI_one a n]; push_cast; omega

theorem phi_small {b : Int → Int} {p : Int} {s : Nat} (hs : IsSpan b p s)
    (hsmall : ∀ k, iabs (b k) ≤ 1) : PhiW b p s = 4 * ((s : Int) + 1) + 2 := by
  have hP' : ∀ k, (fun _ => (0 : Int)) k = prof b p s k - ind (p ≤ k ∧ k ≤ p + s) := by
    intro k
    by_cases hk : p ≤ k ∧ k ≤ p + s
    · rw [prof_in hk.1 hk.2, ind_pos hk]
      have := hsmall k; have := mx1_def (iabs (b k)); have := iabs_nonneg (b k)
      show (0 : Int) = _; omega
    · rw [prof_out (by omega), ind_neg hk]; rfl
  have hJ : ∀ k, p ≤ k → k ≤ p + s → prof b p s k = 1 := by
    intro k h1 h2
    rw [prof_in h1 h2]; have := hsmall k; have := mx1_def (iabs (b k)); omega
  have := phi_split (prof b p s) (fun _ => 0) p s p (p + s) 1 (Int.le_refl _) (by omega)
    (Int.le_refl _) hP' hJ (by rw [prof_out (by omega)]; decide)
    (by rw [prof_out (by omega)]; decide)
  have z1 : sumI (fun _ => (0 : Int)) p (s + 1) = 0 := sumI_const_zero _ _
  have z2 : tvI (fun _ => (0 : Int)) (p - 1) (s + 2) = 0 := by
    unfold tvI
    rw [sumI_congr (g := fun _ => 0) (fun i _ => by show iabs (0 - 0) = 0; decide)]
    exact sumI_const_zero _ _
  unfold PhiW; rw [this, z1, z2]; omega

/-- **Φ(b) ≥ 4(span + 1) + 2, with equality iff all coefficients are in {−1, 0, 1}** -/
theorem phi_span_bound {b : Int → Int} {p : Int} {s : Nat} (hs : IsSpan b p s) :
    4 * ((s : Int) + 1) + 2 ≤ PhiW b p s ∧
      (PhiW b p s = 4 * ((s : Int) + 1) + 2 ↔ ∀ k, iabs (b k) ≤ 1) := by
  have hsum : (s : Int) + 1 ≤ sumI (prof b p s) p (s + 1) := by
    have := sumI_le (f := fun _ => (1 : Int)) (g := prof b p s) (a := p) (n := s + 1)
      (fun i hi => prof_ge_one (by omega) (by omega))
    rw [sumI_one] at this; push_cast at this; exact this
  have htv : 2 ≤ tvI (prof b p s) (p - 1) (s + 2) := by
    unfold tvI
    have h2t : iabs (prof b p s (p - 1 + ((0 : Nat) : Int) + 1) - prof b p s (p - 1 + ((0 : Nat) : Int))) +
        iabs (prof b p s (p - 1 + ((s + 1 : Nat) : Int) + 1) - prof b p s (p - 1 + ((s + 1 : Nat) : Int))) ≤
        sumI (fun k => iabs (prof b p s (k + 1) - prof b p s k)) (p - 1) (s + 2) :=
      sumI_ge_two (f := fun k => iabs (prof b p s (k + 1) - prof b p s k)) (fun i _ => iabs_nonneg _) 0 (s + 1)
        (by omega) (by omega)
    have e1 : prof b p s (p - 1 + ((0 : Nat) : Int) + 1) = prof b p s p := fun_arg (by omega)
    have e2 : prof b p s (p - 1 + ((0 : Nat) : Int)) = 0 := prof_out (by omega)
    have e3 : prof b p s (p - 1 + ((s + 1 : Nat) : Int) + 1) = 0 := prof_out (by omega)
    have e4 : prof b p s (p - 1 + ((s + 1 : Nat) : Int)) = prof b p s (p + s) := fun_arg (by omega)
    rw [e1, e2, e3, e4] at h2t
    have := prof_ge_one (b := b) (p := p) (s := s) (k := p) (by omega) (by omega)
    have := prof_ge_one (b := b) (p := p) (s := s) (k := p + s) (by omega) (by omega)
    have := iabs_def (prof b p s p - 0); have := iabs_def (0 - prof b p s (p + s))
    omega
  refine ⟨by unfold PhiW; omega, ⟨fun heq => ?_, fun h => phi_small hs h⟩⟩
  have hsum' : sumI (prof b p s) p (s + 1) = (s : Int) + 1 := by unfold PhiW at heq; omega
  intro k
  by_cases hk : p ≤ k ∧ k ≤ p + s
  · have hg := sumI_ge_term (f := fun j => prof b p s j - 1) (a := p) (n := s + 1)
      (fun i hi => by have := prof_ge_one (b := b) (p := p) (s := s) (k := p + i) (by omega) (by omega)
                      show 0 ≤ prof b p s (p + i) - 1; omega) (k - p).toNat (by omega)
    have e : sumI (fun j => prof b p s j - 1) p (s + 1) = 0 := by
      rw [sumI_sub, sumI_one, hsum']; push_cast; omega
    rw [e, show p + (((k - p).toNat : Nat) : Int) = k by omega] at hg
    have hg' : prof b p s k - 1 ≤ 0 := hg
    have : prof b p s k = mx1 (iabs (b k)) := prof_in hk.1 hk.2
    have := mx1_def (iabs (b k))
    omega
  · rw [span_out hs (by omega), iabs_zero]; decide

/-- **cor:rational(c)**, given the algebraic input `hM` -/
theorem cor_c (M : (Int → Int) → Prop)
    (hM : ∀ b p s, M b → IsSpan b p s → 4 ≤ s ∨ 26 ≤ PhiW b p s) :
    ∀ b p s, M b → IsSpan b p s →
      22 ≤ PhiW b p s ∧ (PhiW b p s = 22 ↔ s = 4 ∧ ∀ k, iabs (b k) ≤ 1) := by
  intro b p s hb hs
  obtain ⟨h1, h2⟩ := phi_span_bound hs
  rcases hM b p s hb hs with h | h
  · refine ⟨by omega, fun heq => ⟨by omega, h2.1 (by omega)⟩, fun ⟨hs4, hk⟩ => ?_⟩
    have := h2.2 hk; subst hs4; omega
  · refine ⟨by omega, fun heq => by omega, fun ⟨hs4, hk⟩ => ?_⟩
    have := h2.2 hk; subst hs4; omega

/-- the quadratic case of the algebraic input, formally -/
theorem quad_hM {c e : Int} (hc : 2 ≤ c) (he : 0 < e) (he2 : e < 2 * c) (hne : e ≠ c) :
    ∀ b p s, Mq c e b → IsSpan b p s → 4 ≤ s ∨ 26 ≤ PhiW b p s := by
  intro b p s hb hs
  right
  have := Mq_K1 hc he he2 hne b p s hb hs
  have := lam_spec c e
  omega

/-- t⁴ − t³ − t² − t + 1 -/
def exB (j : Int) : Int := if j = 0 ∨ j = 4 then 1 else if j = 1 ∨ j = 2 ∨ j = 3 then -1 else 0

theorem example_poly : IsSpan exB 0 4 ∧ PhiW exB 0 4 = 22 := by
  have hs : IsSpan exB 0 4 := by
    refine ⟨by decide, by decide, fun k hk => ?_⟩
    unfold exB at hk
    by_cases h1 : k = 0 ∨ k = 4
    · omega
    · rw [if_neg h1] at hk
      by_cases h2 : k = 1 ∨ k = 2 ∨ k = 3
      · omega
      · rw [if_neg h2] at hk; exact absurd rfl hk
  refine ⟨hs, ?_⟩
  rw [phi_small hs (fun k => by
    unfold exB
    by_cases h1 : k = 0 ∨ k = 4
    · rw [if_pos h1]; decide
    · rw [if_neg h1]
      by_cases h2 : k = 1 ∨ k = 2 ∨ k = 3
      · rw [if_pos h2]; decide
      · rw [if_neg h2]; decide)]
  rfl

end Dev
