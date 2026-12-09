/-
DevArith.lean  --  Mathlib-free (Lean core v4.13.0).  Imports DevArithPos.

Lemma lem:arith of deviation_depth.tex, complete:

  for integers c ≥ 2, 0 < e < 2c, e ≠ c, μ = c t² − e t + c and λ(c, e) =
    12c + min(2e, 6(c − e))   (e < c),      6c + 6e   (e > c),
  * Φ(μ m) ≥ λ(c, e) for every m ∈ Λ, m ≠ 0                      (`arith_lower`)
  * Φ(μ) = 10c + 4e + 2|c − e|, Φ((1+t) μ) = 12c + 6|c − e|       (`phi_mu`, `phi_mu1t`)
  * the smaller of the two is λ(c, e); the minimum over m ≠ 0 is λ(c, e), attained at m = 1
    when 4e ≤ 3c and at m = 1 + t when 4e ≥ 3c                     (`lam_min`, `lem_arith`)

Gcd(c, e) = 1 is not needed for this lemma.  An element m ∈ Λ, m ≠ 0, is a coefficient
function with a span (`IsSpan m p0 k`, see DevPhi: every nonzero finitely supported function
has one, `span_exists`).
-/
import DevArithPos

namespace Dev

theorem core_pos {c e : Int} (hc : 2 ≤ c) (he : 0 < e) (he2 : e < 2 * c) (hne : e ≠ c)
    (m : Int → Int) (n : Nat) (hm : IsSpan m 0 (n + 1)) (hm0 : 0 < m 0) :
    lam c e ≤ PhiW (muMul c e m) 0 (n + 3) := by
  have hc0 : 0 < c := by omega
  have hd : 0 ≤ 2 * c - e := by omega
  by_cases hUV' : ¬ (m 0 = 1 ∧ iabs (m ((n : Int) + 1)) = 1)
  · exact pos_big hc he he2 hm hm0 hUV'
  have hUV : m 0 = 1 ∧ iabs (m ((n : Int) + 1)) = 1 := Classical.byContradiction hUV'
  clear hUV'
  obtain ⟨hU, hV1⟩ := hUV
  obtain ⟨hΦ, hT, hS0, hA1, hB1, hA, hB⟩ := pos_facts (e := e) hc0 hm hm0
  rw [hU, Int.mul_one] at hΦ hA
  rw [hV1, Int.mul_one] at hΦ
  obtain ⟨y, x, hPy, hx0, hx1, hxN, hxb, hxrel⟩ := right_end (c := c) (e := e) hU hV1
  rw [hPy] at hB
  have hnn : ∀ k, 0 ≤ prof (muMul c e m) 0 (n + 3) k := prof_nonneg _ _ _
  obtain ⟨eA1, eA2⟩ := endpt hc0 he he2 (m 1)
  obtain ⟨eB1, eB2⟩ := endpt hc0 he he2 y
  rw [← hA] at eA1 eA2
  rw [← hB] at eB1 eB2
  have hl := lam_spec c e
  have hT0 := tvI_nonneg (prof (muMul c e m) 0 (n + 3)) 1 (n + 1)
  clear hA hB
  have i1 := iabs_def (prof (muMul c e m) 0 (n + 3) 1 - c)
  have i2 := iabs_def (c - prof (muMul c e m) 0 (n + 3) ((n : Int) + 2))
  have i3 := iabs_def (prof (muMul c e m) 0 (n + 3) ((n : Int) + 2) -
    prof (muMul c e m) 0 (n + 3) 1)
  -- case e < c
  by_cases hec : e < c
  · have := eA1 hec; have := eB1 hec; omega
  have hec' : c < e := by omega
  have fA := eA2 hec'
  have fB := eB2 hec'
  clear eA1 eA2 eB1 eB2
  -- k = 1: both ends good
  by_cases hn : n = 0
  · have h1 : m 1 = 1 ∨ m 1 = -1 := by
      have : m 1 = m ((n : Int) + 1) := congrArg m (by omega)
      rw [← this] at hV1; have := iabs_def (m 1); omega
    have h2 : y = 1 ∨ y = -1 := by
      rcases hxrel with h | h
      · have := h 1; rw [hx1, show (n : Int) + 1 - 1 = 0 by omega, hU] at this; omega
      · have := h 1; rw [hx1, show (n : Int) + 1 - 1 = 0 by omega, hU] at this; omega
    omega
  -- 2d ≥ c: both ends effectively good
  by_cases h3 : 2 * e ≤ 3 * c
  · omega
  by_cases hL : m 1 = 2
  · obtain ⟨J, hJ1, hJn, hlrun, hSL⟩ := left_S hc0 hd m n (by omega) hU hL hV1
    have hSLn := sumI_window hnn 2 2 n J (by omega) (by omega)
    by_cases hR : y = 2
    · obtain ⟨J', hJ'1, hJ'n, hrrun, hSR⟩ := right_S hc0 hd m n (by omega) x hxb hx0
        (by rw [hx1, hR]) hxN
      by_cases hov : n + 1 ≤ J + J'
      · rcases hxrel with hx | hx
        · have hS := overlap_S hc0 hd m n J J' hJ1 hJ'1 hJn hJ'n hov hlrun
            (fun j hj => by rw [← hx j]; exact hrrun j hj)
          omega
        · exfalso
          have a := hlrun (n + 1 - J') (by omega)
          have b := hrrun J' (Nat.le_refl _)
          rw [hx, show (n : Int) + 1 - (J' : Int) = ((n + 1 - J' : Nat) : Int) by omega, a] at b
          omega
      · have hS2 := sumI_two_windows hnn 2 2 ((n : Int) + 2 - J') n J J' (by omega) (by omega)
          (by omega)
        omega
    · omega
  · by_cases hR : y = 2
    · obtain ⟨J', hJ'1, hJ'n, hrrun, hSR⟩ := right_S hc0 hd m n (by omega) x hxb hx0
        (by rw [hx1, hR]) hxN
      have hSRn := sumI_window hnn 2 ((n : Int) + 2 - J') n J' (by omega) (by omega)
      omega
    · omega

/-! ## lem:arith -/

/-- every m ≠ 0 normalised (shift, sign) to span [0, k] with m₀ > 0 -/
theorem core {c e : Int} (hc : 2 ≤ c) (he : 0 < e) (he2 : e < 2 * c) (hne : e ≠ c)
    (m : Int → Int) (k : Nat) (hm : IsSpan m 0 k) (hm0 : 0 < m 0) :
    lam c e ≤ PhiW (muMul c e m) 0 (k + 2) := by
  cases k with
  | zero => exact core_k0 hc he he2 m hm hm0
  | succ n => exact core_pos hc he he2 hne m n hm hm0

/-- Lemma lem:arith, lower bound: Φ(μ m) ≥ λ(c, e) for every m ∈ Λ, m ≠ 0 -/
theorem arith_lower {c e : Int} (hc : 2 ≤ c) (he : 0 < e) (he2 : e < 2 * c) (hne : e ≠ c)
    (m : Int → Int) (p0 : Int) (k : Nat) (hm : IsSpan m p0 k) (p : Int) (s : Nat)
    (hb : IsSpan (muMul c e m) p s) : lam c e ≤ PhiW (muMul c e m) p s := by
  have hspan : IsSpan (muMul c e m) p0 (k + 2) := muMul_span (by omega) hm
  obtain ⟨rfl, rfl⟩ := span_unique hb hspan
  have hshift : ∀ f : Int → Int, PhiW (fun j => f (j + p)) 0 (k + 2) = PhiW f p (k + 2) := by
    intro f; have := PhiW_shift f p p (k + 2); rwa [show p - p = 0 by omega] at this
  have hsp : ∀ m' : Int → Int, (∀ j, m' j = m (j + p) ∨ m' j = -m (j + p)) →
      (∀ j, m' j = 0 ↔ m (j + p) = 0) → IsSpan m' 0 k := by
    intro m' _ h
    refine ⟨fun h0 => hm.1 ?_, fun h0 => hm.2.1 ?_, fun j hj => ?_⟩
    · have := (h 0).1 h0; rwa [show (0 : Int) + p = p by omega] at this
    · have := (h (0 + k)).1 h0; rwa [show (0 : Int) + k + p = p + k by omega] at this
    · have := hm.2.2 (j + p) (fun h' => hj ((h j).2 h')); omega
  by_cases hpos : 0 < m p
  · have hmb : (muMul c e fun j => m (j + p)) = fun j => muMul c e m (j + p) := by
      funext j; unfold muMul
      show c * m (j + p) - e * m (j - 1 + p) + c * m (j - 2 + p) = _
      rw [show j - 1 + p = j + p - 1 by omega, show j - 2 + p = j + p - 2 by omega]
    have h := core hc he he2 hne (fun j => m (j + p)) k
      (hsp _ (fun _ => Or.inl rfl) (fun _ => Iff.rfl))
      (by show 0 < m (0 + p); rw [show (0 : Int) + p = p by omega]; exact hpos)
    rw [hmb, hshift] at h; exact h
  · have hneg : m p < 0 := by have := hm.1; omega
    have hmb : (muMul c e fun j => - m (j + p)) = fun j => - muMul c e m (j + p) := by
      funext j; unfold muMul
      show c * -m (j + p) - e * -m (j - 1 + p) + c * -m (j - 2 + p) = _
      rw [show j - 1 + p = j + p - 1 by omega, show j - 2 + p = j + p - 2 by omega,
        Int.mul_neg, Int.mul_neg, Int.mul_neg]
      omega
    have h := core hc he he2 hne (fun j => - m (j + p)) k
      (hsp _ (fun _ => Or.inr rfl) (fun _ => by constructor <;> intro h <;> omega))
      (by show 0 < - m (0 + p); rw [show (0 : Int) + p = p by omega]; omega)
    rw [hmb, PhiW_neg (fun j => muMul c e m (j + p)), hshift] at h; exact h

/-! ## the two values -/

/-- m = 1 -/
def mOne (j : Int) : Int := if j = 0 then 1 else 0
/-- m = 1 + t -/
def mOneT (j : Int) : Int := if j = 0 ∨ j = 1 then 1 else 0

theorem mOne_span : IsSpan mOne 0 0 := by
  refine ⟨by decide, by decide, fun k hk => ?_⟩
  unfold mOne at hk; by_cases h : k = 0
  · omega
  · rw [if_neg h] at hk; exact absurd rfl hk

theorem mOneT_span : IsSpan mOneT 0 1 := by
  refine ⟨by decide, by decide, fun k hk => ?_⟩
  unfold mOneT at hk; by_cases h : k = 0 ∨ k = 1
  · omega
  · rw [if_neg h] at hk; exact absurd rfl hk

/-- Φ(μ) = 10c + 4e + 2|c − e| -/
theorem phi_mu {c e : Int} (hc : 2 ≤ c) (he : 0 < e) :
    PhiW (muMul c e mOne) 0 2 = 10 * c + 4 * e + 2 * iabs (c - e) := by
  have hdec : PhiW (muMul c e mOne) 0 2 = _ := dec0 (prof (muMul c e mOne) 0 2)
  have v0 : muMul c e mOne 0 = c := by simp [muMul, mOne]
  have v1 : muMul c e mOne 1 = -e := by simp [muMul, mOne]
  have v2 : muMul c e mOne 2 = c := by simp [muMul, mOne]
  have hP0 : prof (muMul c e mOne) 0 2 0 = c := by
    rw [prof_eq_abs (by omega) (by omega) (by rw [v0]; omega), v0, iabs_of_nonneg (by omega)]
  have hP1 : prof (muMul c e mOne) 0 2 1 = e := by
    rw [prof_eq_abs (by omega) (by omega) (by rw [v1]; omega), v1, iabs_neg,
      iabs_of_nonneg (by omega)]
  have hP2 : prof (muMul c e mOne) 0 2 2 = c := by
    rw [prof_eq_abs (by omega) (by omega) (by rw [v2]; omega), v2, iabs_of_nonneg (by omega)]
  have hPm : prof (muMul c e mOne) 0 2 (-1) = 0 := prof_out (by omega)
  have hP3 : prof (muMul c e mOne) 0 2 3 = 0 := prof_out (by omega)
  rw [hdec, hP0, hP1, hP2, hPm, hP3]
  have := iabs_def (c - e); have := iabs_def (e - c); have := iabs_def (c - 0)
  have := iabs_def (0 - c)
  omega

/-- Φ((1 + t) μ) = 12c + 6|c − e| -/
theorem phi_mu1t {c e : Int} (hc : 2 ≤ c) (he : 0 < e) (he2 : e < 2 * c) (hne : e ≠ c) :
    PhiW (muMul c e mOneT) 0 3 = 12 * c + 6 * iabs (c - e) := by
  have hdec : PhiW (muMul c e mOneT) 0 3 = _ := decN (prof (muMul c e mOneT) 0 3) 0
  have v0 : muMul c e mOneT 0 = c := by simp [muMul, mOneT]
  have v1 : muMul c e mOneT 1 = c - e := by simp [muMul, mOneT]
  have v2 : muMul c e mOneT 2 = c - e := by simp [muMul, mOneT]; omega
  have v3 : muMul c e mOneT 3 = c := by simp [muMul, mOneT]
  have hP0 : prof (muMul c e mOneT) 0 3 0 = c := by
    rw [prof_eq_abs (by omega) (by omega) (by rw [v0]; omega), v0, iabs_of_nonneg (by omega)]
  have hP1 : prof (muMul c e mOneT) 0 3 1 = iabs (c - e) := by
    rw [prof_eq_abs (by omega) (by omega) (by rw [v1]; omega), v1]
  have hP2 : prof (muMul c e mOneT) 0 3 2 = iabs (c - e) := by
    rw [prof_eq_abs (by omega) (by omega) (by rw [v2]; omega), v2]
  have hP3 : prof (muMul c e mOneT) 0 3 3 = c := by
    rw [prof_eq_abs (by omega) (by omega) (by rw [v3]; omega), v3, iabs_of_nonneg (by omega)]
  have hPm : prof (muMul c e mOneT) 0 3 (-1) = 0 := prof_out (by omega)
  have hP4 : prof (muMul c e mOneT) 0 3 4 = 0 := prof_out (by omega)
  have hS : sumI (prof (muMul c e mOneT) 0 3) 2 0 = 0 := rfl
  have hT : tvI (prof (muMul c e mOneT) 0 3) 1 (0 + 1) =
      iabs (prof (muMul c e mOneT) 0 3 2 - prof (muMul c e mOneT) 0 3 1) := by
    show 0 + iabs (prof (muMul c e mOneT) 0 3 (1 + ((0 : Nat) : Int) + 1) -
      prof (muMul c e mOneT) 0 3 (1 + ((0 : Nat) : Int))) = _
    simp
  rw [hdec, hS, hT, show ((0 : Nat) : Int) + 2 = 2 by decide, show ((0 : Nat) : Int) + 3 = 3 by decide,
    show ((0 : Nat) : Int) + 4 = 4 by decide, hP0, hP1, hP2, hP3, hPm, hP4]
  have := iabs_def (c - e)
  have := iabs_def (iabs (c - e) - c); have := iabs_def (c - iabs (c - e))
  have := iabs_def (iabs (c - e) - iabs (c - e)); have := iabs_def (c - 0)
  have := iabs_def (0 - c)
  omega

/-- the smaller of Φ(μ), Φ((1+t)μ) is λ(c, e); which one is attained -/
theorem lam_min {c e : Int} (hc : 2 ≤ c) (he : 0 < e) (he2 : e < 2 * c) (hne : e ≠ c) :
    lam c e ≤ 10 * c + 4 * e + 2 * iabs (c - e) ∧ lam c e ≤ 12 * c + 6 * iabs (c - e) ∧
    (4 * e ≤ 3 * c → lam c e = 10 * c + 4 * e + 2 * iabs (c - e)) ∧
    (3 * c ≤ 4 * e → lam c e = 12 * c + 6 * iabs (c - e)) := by
  have := lam_spec c e; have := iabs_def (c - e)
  omega

/-- **Lemma lem:arith**: min { Φ(μ m) : 0 ≠ m ∈ Λ } = λ(c, e), with the minimiser m = 1 for
4e ≤ 3c and m = 1 + t for 4e ≥ 3c -/
theorem lem_arith {c e : Int} (hc : 2 ≤ c) (he : 0 < e) (he2 : e < 2 * c) (hne : e ≠ c) :
    (∀ (m : Int → Int) (p0 : Int) (k : Nat), IsSpan m p0 k →
      ∀ p s, IsSpan (muMul c e m) p s → lam c e ≤ PhiW (muMul c e m) p s) ∧
    (4 * e ≤ 3 * c → PhiEq (muMul c e mOne) (lam c e)) ∧
    (3 * c ≤ 4 * e → PhiEq (muMul c e mOneT) (lam c e)) := by
  refine ⟨fun m p0 k hm p s hb => arith_lower hc he he2 hne m p0 k hm p s hb, fun h => ?_,
    fun h => ?_⟩
  · refine ⟨0, 2, muMul_span (by omega) mOne_span, ?_⟩
    rw [phi_mu hc he]; exact ((lam_min hc he he2 hne).2.2.1 h).symm
  · refine ⟨0, 3, muMul_span (by omega) mOneT_span, ?_⟩
    rw [phi_mu1t hc he he2 hne]; exact ((lam_min hc he he2 hne).2.2.2 h).symm

end Dev
