import HTBrTri

/-!
# HTBrEven: the subgroup of orientation-preserving elements

Generators: the five products `xy, xh, hx, yh, hy` of two different reflections.  For `|ζ| = 1` (transcendence is not needed) the
word length over the five is half the word length over the three, so the growth series is `∑ u_{2n} q^n`.
-/

namespace HT.Br

open M3Port.EvalZeta M3Port.Cayley ComplexConjugate

/-- The five generators of the even subgroup. -/
inductive G5
  | xy | xh | hx | yh | hy
  deriving DecidableEq, Fintype

/-- The two letters. -/
def G5.fst : G5 → G3
  | .xy => .x | .xh => .x | .hx => .h | .yh => .y | .hy => .h
def G5.snd : G5 → G3
  | .xy => .y | .xh => .h | .hx => .x | .yh => .h | .hy => .y

/-- The five products of two of the three maps `s`. -/
def even5 {X : Type*} (s : G3 → X → X) (i : G5) : X → X := s i.fst ∘ s i.snd

/-- `F` preserves the orientation: `F z = a z + b`. -/
def Orient (F : ℂ → ℂ) : Prop := ∃ a b : ℂ, ∀ z, F z = a * z + b

theorem evalOf_even5 {X : Type*} (s : G3 → X → X) (v : List G5) :
    evalOf (even5 s) v = evalOf s (v.flatMap fun i => [i.fst, i.snd]) := by
  induction v with
  | nil => rfl
  | cons i v ih => rw [evalOf, ih, List.flatMap_cons, evalOf_append]; rfl

theorem length_flat (v : List G5) : (v.flatMap fun i => [i.fst, i.snd]).length = 2 * v.length := by
  induction v with
  | nil => rfl
  | cons i v ih => rw [List.flatMap_cons, List.length_append, ih, List.length_cons]; simp; ring

variable {ζ : ℂ}

/-- A word of even length is `z ↦ a z + b`, a word of odd length is `z ↦ a conj z + b`, `a ≠ 0`. -/
theorem evalOf_form (hz : ζ ≠ 0) (w : List G3) : ∃ a b : ℂ, a ≠ 0 ∧
    ∀ z, evalOf (genC ζ) w z = a * (if Even w.length then z else conj z) + b := by
  induction w with
  | nil => exact ⟨1, 0, one_ne_zero, fun z => by simp [evalOf]⟩
  | cons i w ih =>
    obtain ⟨a, b, ha, h⟩ := ih
    have ha' : conj a ≠ 0 := (map_ne_zero _).2 ha
    have hc : ∀ z : ℂ, conj (if Even w.length then z else conj z) = if Even (i :: w).length then z else conj z := by
      intro z
      rw [List.length_cons]
      by_cases hw : Even w.length
      · rw [if_pos hw, if_neg (by rw [Nat.even_add_one]; exact fun h => h hw)]
      · rw [if_neg hw, if_pos (Nat.even_add_one.2 hw), Complex.conj_conj]
    cases i
    · refine ⟨conj a, conj b, ha', fun z => ?_⟩
      rw [← hc]
      change conj (evalOf (genC ζ) w z) = _
      rw [h, map_add, map_mul]
    · refine ⟨-conj a, -conj b, neg_ne_zero.2 ha', fun z => ?_⟩
      rw [← hc]
      change -conj (evalOf (genC ζ) w z) = _
      rw [h, map_add, map_mul]; ring
    · refine ⟨ζ⁻¹ * conj a, ζ⁻¹ * conj b + 1 - ζ⁻¹, mul_ne_zero (inv_ne_zero hz) ha', fun z => ?_⟩
      rw [← hc]
      change ζ⁻¹ * conj (evalOf (genC ζ) w z) + 1 - ζ⁻¹ = _
      rw [h, map_add, map_mul]; ring

/-- The words with orientation-preserving value are those of even length. -/
theorem orient_iff (hz : ζ ≠ 0) (w : List G3) : Orient (evalOf (genC ζ) w) ↔ Even w.length := by
  obtain ⟨a, b, ha, h⟩ := evalOf_form hz w
  constructor
  · rintro ⟨a', b', h'⟩
    by_contra hw
    simp only [if_neg hw] at h
    have e0 := (h 0).symm.trans (h' 0)
    have e1 := (h 1).symm.trans (h' 1)
    have eI := (h Complex.I).symm.trans (h' Complex.I)
    simp only [map_zero, mul_zero, zero_add, map_one, mul_one, Complex.conj_I] at e0 e1 eI
    have : 2 * a * Complex.I = 0 := by linear_combination -eI + e0 + Complex.I * (e1 - e0)
    exact ha (by simpa [Complex.I_ne_zero] using this)
  · intro hw
    simp only [if_pos hw] at h
    exact ⟨a, b, h⟩

/-- Two letters are the identity or one of the five generators. -/
theorem pair_cases (hn : ‖ζ‖ = 1) (i j : G3) :
    genC ζ i ∘ genC ζ j = id ∨ ∃ k : G5, even5 (genC ζ) k = genC ζ i ∘ genC ζ j := by
  have hyx : even5 (genC ζ) .xy = genC ζ .y ∘ genC ζ .x := by
    funext z
    change conj (-conj z) = -conj (conj z)
    rw [map_neg]
  cases i <;> cases j
  · exact .inl (funext (genC_invol hn _))
  · exact .inr ⟨.xy, rfl⟩
  · exact .inr ⟨.xh, rfl⟩
  · exact .inr ⟨.xy, hyx⟩
  · exact .inl (funext (genC_invol hn _))
  · exact .inr ⟨.yh, rfl⟩
  · exact .inr ⟨.hx, rfl⟩
  · exact .inr ⟨.hy, rfl⟩
  · exact .inl (funext (genC_invol hn _))

/-- A word of length `2n` is a product of at most `n` of the five generators. -/
theorem exists_pairs (hn : ‖ζ‖ = 1) (n : ℕ) : ∀ w : List G3, w.length = 2 * n →
    ∃ v : List G5, v.length ≤ n ∧ evalOf (even5 (genC ζ)) v = evalOf (genC ζ) w := by
  induction n with
  | zero => intro w hw; exact ⟨[], le_rfl, by
    obtain rfl : w = [] := List.length_eq_zero_iff.1 (by simpa using hw)
    rfl⟩
  | succ n ih =>
    intro w hw
    match w, hw with
    | [], hw => simp at hw
    | [_], hw => simp at hw; omega
    | i :: j :: w, hw =>
      obtain ⟨v, hv, e⟩ := ih w (by simp at hw; omega)
      have e2 : evalOf (genC ζ) (i :: j :: w) = (genC ζ i ∘ genC ζ j) ∘ evalOf (genC ζ) w := rfl
      rcases pair_cases hn i j with h | ⟨k, h⟩
      · exact ⟨v, by omega, by rw [e2, h, e]; rfl⟩
      · exact ⟨k :: v, by simp; omega, by rw [e2, ← h, evalOf, e]⟩

/-- **The five elements generate the orientation-preserving subgroup.** -/
theorem mem_even_iff (hn : ‖ζ‖ = 1) (F : ℂ → ℂ) :
    F ∈ genBy (even5 (genC ζ)) ↔ F ∈ genBy (genC ζ) ∧ Orient F := by
  have hz := ne_zero_of_norm hn
  constructor
  · rintro ⟨v, rfl⟩
    rw [evalOf_even5]
    exact ⟨⟨_, rfl⟩, (orient_iff hz _).2 ⟨v.length, by rw [length_flat]; ring⟩⟩
  · rintro ⟨⟨w, rfl⟩, ho⟩
    obtain ⟨n, hw⟩ := (orient_iff hz _).1 ho
    obtain ⟨v, _, e⟩ := exists_pairs hn n w (by omega)
    exact ⟨v, e⟩

/-- **Half the length.** -/
theorem length_even (hn : ‖ζ‖ = 1) {F : ℂ → ℂ} (hF : F ∈ genBy (even5 (genC ζ))) :
    lengthOf (genC ζ) F = 2 * lengthOf (even5 (genC ζ)) F := by
  have hz := ne_zero_of_norm hn
  obtain ⟨h1, h2⟩ := (mem_even_iff hn F).1 hF
  obtain ⟨v, hv, ev⟩ := exists_word _ hF
  obtain ⟨w, hw, ew⟩ := exists_word _ h1
  obtain ⟨n, hn2⟩ := (orient_iff hz w).1 (by rw [ew]; exact h2)
  obtain ⟨v', hv', ev'⟩ := exists_pairs hn n w (by omega)
  have a1 := lengthOf_le (even5 (genC ζ)) v'
  have a2 := lengthOf_le (genC ζ) (v.flatMap fun i => [i.fst, i.snd])
  rw [ev', ew] at a1
  rw [← evalOf_even5, ev, length_flat, hv] at a2
  omega

/-- **Bridge 2.**  The growth series of the even subgroup is `∑ u_{2n} q^n`. -/
theorem coeff_even (hn : ‖ζ‖ = 1) (n : ℕ) :
    PowerSeries.coeff n (growthOf (even5 (genC ζ))) = PowerSeries.coeff (2 * n) (growthSeriesC ζ) := by
  rw [← growthOf_genC, growthOf, growthOf, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  have : ∀ F, (F ∈ genBy (even5 (genC ζ)) ∧ lengthOf (even5 (genC ζ)) F = n) ↔
      (F ∈ genBy (genC ζ) ∧ lengthOf (genC ζ) F = 2 * n) := by
    intro F
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨((mem_even_iff hn F).1 h1).1, by rw [length_even hn h1, h2]⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨w, hw, ew⟩ := exists_word _ h1
      have h3 : F ∈ genBy (even5 (genC ζ)) := (mem_even_iff hn F).2
        ⟨h1, by rw [← ew]; exact (orient_iff (ne_zero_of_norm hn) w).2 ⟨n, by omega⟩⟩
      have := length_even hn h3
      exact ⟨h3, by omega⟩
  simp only [this]

/-! ### The triangle -/

/-- For a right triangle with transcendental leg ratio: the five products generate the orientation-preserving subgroup, and the
growth series is `∑ u_{2n} q^n`. -/
theorem triangle_even {A B C : ℂ} (hR : RightAt A B C) (ht : Transcendental ℤ (legRatio A B C)) :
    (∀ F, F ∈ genBy (even5 (triGen A B C)) ↔ F ∈ genBy (triGen A B C) ∧ Orient F) ∧
    ∀ n, PowerSeries.coeff n (growthOf (even5 (triGen A B C))) = PowerSeries.coeff (2 * n) (growthOf (triGen A B C)) := by
  obtain ⟨ζ, hn, -, hg, φ, ⟨a, b, ha, hφ⟩, hc⟩ := exists_zeta hR ht
  have hc5 : ∀ i z, even5 (triGen A B C) i (φ z) = φ (even5 (genC ζ) i z) := fun i z => by
    simp only [even5, Function.comp_apply, hc]
  have hs : ∀ z, φ.symm z = a⁻¹ * z + -(a⁻¹ * b) := fun z => by
    rw [Equiv.symm_apply_eq, hφ]; field_simp; ring
  constructor
  · intro F
    obtain ⟨G, rfl⟩ := (φ.arrowCongr φ).surjective F
    change φ ∘ G ∘ φ.symm ∈ _ ↔ φ ∘ G ∘ φ.symm ∈ _ ∧ Orient (φ ∘ G ∘ φ.symm)
    rw [mem_genBy_conj φ hc5, mem_genBy_conj φ hc, mem_even_iff hn]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨c, d, h⟩
      refine ⟨c, a * (c * -(a⁻¹ * b) + d) + b, fun z => ?_⟩
      simp only [Function.comp_apply, h, hφ, hs]
      field_simp
      ring
    · rintro ⟨c, d, h⟩
      refine ⟨c, a⁻¹ * (c * b + d) + -(a⁻¹ * b), fun z => ?_⟩
      have e : G z = φ.symm (φ (G (φ.symm (φ z)))) := by simp
      have h' := h (φ z)
      simp only [Function.comp_apply] at h'
      rw [e, h', hs, hφ]
      field_simp
      ring
  · intro n
    rw [growthOf_conj φ hc5, hg, coeff_even hn]

end HT.Br
#print axioms HT.Br.mem_even_iff
#print axioms HT.Br.coeff_even
#print axioms HT.Br.triangle_even
