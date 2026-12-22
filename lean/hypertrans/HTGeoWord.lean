import HTGeoPot

/-!
# HTGeoWord: geodesic words with six letters `y`

`geod_W`: `W r = (hx)^(r 0) y (hx)^(r 1) y ... y (hx)^(r 6)` is geodesic if two turning points of opposite sign never
coincide (Lemma B).
-/

namespace HTGeo

open EltBridge EltBridge.Elt RJPhi LaurentPolynomial M3Port.Cayley M3Port.EvalZeta

/-! ### The words `W r` -/

/-- `(hx)^n`. -/
def R : ℕ → List G3
  | 0 => []
  | n + 1 => .h :: .x :: R n

/-- `(hx)^(r b) y (hx)^(r (b+1)) y ... y (hx)^(r (b+k))`. -/
def tailW : ℕ → ℕ → (ℕ → ℕ) → List G3
  | 0, b, r => R (r b)
  | k + 1, b, r => R (r b) ++ .y :: tailW k (b + 1) r

/-- `(hx)^(r 0) y (hx)^(r 1) y ... y (hx)^(r 6)`. -/
def W (r : ℕ → ℕ) : List G3 := tailW 6 0 r

theorem length_R (n : ℕ) : (R n).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [R, List.length_cons, ih]; ring

theorem length_W (r : ℕ → ℕ) : (W r).length = 2 * (r 0 + r 1 + r 2 + r 3 + r 4 + r 5 + r 6) + 6 := by
  simp only [W, tailW, List.length_append, List.length_cons, length_R]; ring

/-- Running a word from any element. -/
noncomputable def run (g : Elt) (w : List G3) : Elt := w.foldl (fun g i => step i g) g

theorem run_append (g : Elt) (u v : List G3) : run g (u ++ v) = run (run g u) v := by simp [run]

/-- What the proof follows along a run: total, sign, side, position, image of `1`. -/
structure St (g : Elt) (A : ℤ) (δ : Bool) (k : ℤ) (p : L) : Prop where
  a : aug (D g) = A
  e : sgn g = 1
  d : g.delta = δ
  k : g.kstar = k
  p : pt g = p

theorem St.R {g : Elt} {A k : ℤ} {δ : Bool} {p : L} (h : St g A δ k p) (n : ℕ) :
    St (run g (R n)) (A + n) δ (if δ then k + n else k - n) p := by
  induction n generalizing g A k with
  | zero => simpa [HTGeo.R, run] using h
  | succ n ih =>
    have h' : St (step .x (step .h g)) (A + 1) δ (if δ then k + 1 else k - 1) p := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [show D (step .x (step .h g)) = D (step .h g) from rfl, aug_h, h.a, h.e]
      · rw [sgn_x, sgn_h, h.e]; rfl
      · have := h.d; cases δ <;> simp [step, s1, s3, this]
      · have := h.d; have := h.k; cases δ <;> simp_all [step, s1, s3]
      · rw [pt_x, pt_h, h.p]
    have := ih h'
    have e : run g (HTGeo.R (n + 1)) = run (step .x (step .h g)) (HTGeo.R n) := rfl
    rw [e]
    convert this using 1
    · push_cast; ring
    · cases δ <;> simp <;> ring

theorem St.y {g : Elt} {A k : ℤ} {δ : Bool} {p : L} (h : St g A δ k p) :
    St (step .y g) A (!δ) k (p - C (if δ then -2 else 2) * T k) := by
  refine ⟨h.a, by rw [sgn_y, h.e], by simp [step, s2, h.d], by simp [step, s2, h.k], ?_⟩
  have he : 2 * g.eps = if δ then -2 else 2 := by
    have h1 := h.e; have h2 := h.d
    cases δ <;> simp only [sgn, h2] at h1 ⊢ <;> simp at h1 ⊢ <;> omega
  rw [pt_y, h.p, he, h.k]

theorem run_tail (g : Elt) (k b : ℕ) (r : ℕ → ℕ) :
    run g (tailW (k + 1) b r) = run (step .y (run g (R (r b)))) (tailW k (b + 1) r) := by
  rw [tailW, run_append]; rfl

theorem St.segF {g : Elt} {A k : ℤ} {p : L} (h : St g A false k p) (n : ℕ) :
    St (step .y (run g (HTGeo.R n))) (A + n) true (k - n) (p - C 2 * T (k - n)) := (h.R n).y

theorem St.segT {g : Elt} {A k : ℤ} {p : L} (h : St g A true k p) (n : ℕ) :
    St (step .y (run g (HTGeo.R n))) (A + n) false (k + n) (p - C (-2) * T (k + n)) := (h.R n).y

theorem St.one : St Elt.one 0 false 0 1 := by
  refine ⟨by simp [D, Elt.one], by simp [sgn, Elt.one], rfl, rfl, ?_⟩
  unfold pt; rw [Phi_one]; rfl

/-- Turning points: `T_i = -r 0 + r 1 - ... ± r i`. -/
def tp (r : ℕ → ℕ) : ℕ → ℤ
  | 0 => -r 0
  | i + 1 => if i % 2 = 0 then tp r i + r (i + 1) else tp r i - r (i + 1)

theorem run_W (r : ℕ → ℕ) : ∃ k, St (runW (W r)) (r 0 + r 1 + r 2 + r 3 + r 4 + r 5 + r 6) false k
    (1 - C 2 * T (tp r 0) - C (-2) * T (tp r 1) - C 2 * T (tp r 2) - C (-2) * T (tp r 3) - C 2 * T (tp r 4)
      - C (-2) * T (tp r 5)) := by
  have e : runW (W r) = run Elt.one (W r) := rfl
  rw [e, W, run_tail, run_tail, run_tail, run_tail, run_tail, run_tail, tailW]
  have h1 := St.one.segF (r 0)
  rw [zero_add, zero_sub] at h1
  exact ⟨_, ((((((h1.segT (r 1)).segF (r 2)).segT (r 3)).segF (r 4)).segT (r 5)).R (r 6))⟩

/-- **Lemma B.**  If turning points of opposite sign never coincide, `W r` is geodesic. -/
theorem geod_W {ζ : ℂ} (hn : ‖ζ‖ = 1) (ht : Transcendental ℤ ζ) (r : ℕ → ℕ)
    (hr : ∀ i < 6, ∀ j < 6, i % 2 = 0 → j % 2 = 1 → tp r i ≠ tp r j) : IsGeod (genC ζ) (W r) := by
  classical
  let J : Finset ℤ := (Finset.range 6).image (tp r)
  let s : ℤ → ℤ := fun k => if k = tp r 0 ∨ k = tp r 2 ∨ k = tp r 4 then -1 else 1
  have hs : ∀ j, |s j| ≤ 1 := by intro j; simp only [s]; split_ifs <;> simp
  refine geod_of_pot hn ht J hs _ ?_
  obtain ⟨k, h⟩ := run_W r
  have hJ : ∀ i < 6, tp r i ∈ J := fun i hi => Finset.mem_image_of_mem _ (Finset.mem_range.2 hi)
  have e0 : s (tp r 0) = -1 := by simp [s]
  have e2 : s (tp r 2) = -1 := by simp [s]
  have e4 : s (tp r 4) = -1 := by simp [s]
  have o : ∀ j < 6, j % 2 = 1 → s (tp r j) = 1 := by
    intro j hj hj2
    have a0 := hr 0 (by omega) j hj rfl hj2
    have a2 := hr 2 (by omega) j hj rfl hj2
    have a4 := hr 4 (by omega) j hj rfl hj2
    simp only [s]
    rw [if_neg]
    rintro (h | h | h)
    · exact a0 h.symm
    · exact a2 h.symm
    · exact a4 h.symm
  have q := St.one
  unfold pot
  rw [h.a, h.e, h.p, q.a, q.e, q.p, length_W]
  simp only [Fs_sub_CT, hJ 0 (by omega), hJ 1 (by omega), hJ 2 (by omega), hJ 3 (by omega), hJ 4 (by omega),
    hJ 5 (by omega), if_true, e0, e2, e4, o 1 (by omega) rfl, o 3 (by omega) rfl, o 5 (by omega) rfl]
  push_cast
  omega

end HTGeo

#print axioms HTGeo.geod_W
