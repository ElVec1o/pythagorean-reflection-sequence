/-
M3Port/EvalZeta.lean
====================
Evaluation `t ↦ ζ` of the affine model, for `ζ ∈ ℂ` transcendental with `‖ζ‖ = 1`.

* `genC ζ` : the three reflections of `ℂ`, written as in the paper:
  `x z = conj z`, `y z = -conj z`, `h z = ζ⁻¹ conj z + 1 - ζ⁻¹`.
* `ev_gen` : this is the evaluation of RJPhi's `Rx, Ry, Rh` (`ev (gen i p) = genC ζ i (ev p)`),
  i.e. RJPhi's convention `Rh = (1, σ, -1, 1 - t⁻¹)` matches the paper's `h`.
* `affC ζ g` : the evaluation of `Phi g`, `z ↦ ε ζ^k conj^δ z + (ζ - 1) Σ d_j ζ^j`.
* `affC_step` : the `ℂ`-intertwining `affC (s_i g) = affC g ∘ genC i`.
* `affC_inj` : `affC ζ g = affC ζ h → SameElt g h` (transcendence of `ζ`).

No sorry, no native_decide, no axioms.
-/
import M3Port.CayleyLength

namespace M3Port.EvalZeta

open EltBridge EltBridge.Elt RJPhi LaurentPolynomial M3Port.Cayley ComplexConjugate

variable (ζ : ℂ)

/-! ### Basic facts about `ζ` -/

theorem ne_zero_of_norm {ζ : ℂ} (hn : ‖ζ‖ = 1) : ζ ≠ 0 := by
  intro h; rw [h, norm_zero] at hn; exact zero_ne_one hn

theorem conj_eq_inv {ζ : ℂ} (hn : ‖ζ‖ = 1) : conj ζ = ζ⁻¹ := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hn]; simp

theorem ne_one_of_transc {ζ : ℂ} (ht : Transcendental ℤ ζ) : ζ ≠ 1 := by
  intro h; exact ht (h ▸ isAlgebraic_one)

/-! ### Evaluation of Laurent polynomials -/

/-- Evaluation `t ↦ ζ`. -/
noncomputable def ev (hz : ζ ≠ 0) : L →+* ℂ :=
  LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (Units.mk0 ζ hz)

theorem ev_C_mul_T {ζ : ℂ} (hz : ζ ≠ 0) (a n : ℤ) : ev ζ hz (C a * T n) = (a : ℂ) * ζ ^ n := by
  simp [ev, Units.val_zpow_eq_zpow_val]

/-- **Transcendence**: evaluation at `ζ` has trivial kernel. -/
theorem ev_eq_zero {ζ : ℂ} (hz : ζ ≠ 0) (ht : Transcendental ℤ ζ) (p : L)
    (hp : ev ζ hz p = 0) : p = 0 := by
  obtain ⟨n, f', hf⟩ := p.exists_T_pow
  have h0 : ev ζ hz (Polynomial.toLaurent f') = 0 := by rw [hf, map_mul, hp, zero_mul]
  have hf0 : f' = 0 := by
    by_contra hne
    refine ht ⟨f', hne, ?_⟩
    rw [Polynomial.aeval_def, algebraMap_int_eq]
    simpa [ev] using h0
  rw [hf0, map_zero] at hf
  have : p = p * T (n : ℤ) * T (-(n : ℤ)) := by
    rw [mul_assoc, ← T_add, add_neg_cancel, T_zero, mul_one]
  rw [this, ← hf, zero_mul]

/-- `ev ∘ σ = conj ∘ ev` on `|ζ| = 1`. -/
theorem ev_invert {ζ : ℂ} (hn : ‖ζ‖ = 1) (p : L) :
    ev ζ (ne_zero_of_norm hn) (invert p) = conj (ev ζ (ne_zero_of_norm hn) p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T n a =>
    rw [map_mul, invert_C, invert_T, ev_C_mul_T, ev_C_mul_T, map_mul, map_zpow₀,
      conj_eq_inv hn, inv_zpow', map_intCast]

/-! ### The three reflections of `ℂ` -/

/-- `conj^δ`. -/
noncomputable def cj : Bool → ℂ → ℂ
  | true, z => conj z
  | false, z => z

/-- The generators over `ℂ`, as in the paper. -/
noncomputable def genC : G3 → ℂ → ℂ
  | .x => fun z => conj z
  | .y => fun z => -conj z
  | .h => fun z => ζ⁻¹ * conj z + 1 - ζ⁻¹

/-- **Convention check**: `genC` is the evaluation of RJPhi's `Rx, Ry, Rh`. -/
theorem ev_gen {ζ : ℂ} (hn : ‖ζ‖ = 1) (i : G3) (p : L) :
    ev ζ (ne_zero_of_norm hn) (gen i p) = genC ζ i (ev ζ (ne_zero_of_norm hn) p) := by
  have hz := ne_zero_of_norm hn
  have h1 : ev ζ hz (T (-1)) = ζ⁻¹ := by
    simpa using ev_C_mul_T hz 1 (-1)
  cases i
  · simp [gen, genC, Aff.act, Rx, sig, ev_invert hn]
  · simp [gen, genC, Aff.act, Ry, sig, ev_invert hn]
  · simp [gen, genC, Aff.act, Rh, sig, ev_invert hn, h1]; ring

/-! ### The evaluated model -/

/-- `D_g(ζ)`. -/
noncomputable def Dz (g : Elt) : ℂ := ∑ j ∈ g.supp, (g.d j : ℂ) * ζ ^ j

theorem Dz_eq_ev {ζ : ℂ} (hz : ζ ≠ 0) (g : Elt) : Dz ζ g = ev ζ hz (D g) := by
  unfold Dz D
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => (ev_C_mul_T hz _ _).symm

/-- The evaluation of `Phi g`. -/
noncomputable def affC (g : Elt) : ℂ → ℂ :=
  fun z => (g.eps : ℂ) * ζ ^ g.kstar * cj g.delta z + (ζ - 1) * Dz ζ g

theorem affC_congr {ζ : ℂ} (hz : ζ ≠ 0) {g h : Elt} (H : SameElt g h) : affC ζ g = affC ζ h := by
  have hD : D g = D h := cf_ext fun i => by rw [D_apply, D_apply, H.2.2.2]
  funext z
  simp only [affC, Dz_eq_ev hz, hD, H.1, H.2.1, H.2.2.1]

theorem affC_one : affC ζ one = id := by
  funext z
  simp [affC, Dz, one, cj]

theorem affC_s1 (g : Elt) : affC ζ (s1 g) = affC ζ g ∘ genC ζ .x := by
  funext z
  cases h : g.delta <;> simp [affC, Dz, genC, s1, cj, h]

theorem affC_s2 (g : Elt) : affC ζ (s2 g) = affC ζ g ∘ genC ζ .y := by
  funext z
  cases h : g.delta <;> simp [affC, Dz, genC, s2, cj, h]

theorem affC_s3 {ζ : ℂ} (hn : ‖ζ‖ = 1) (g : Elt) : affC ζ (s3 g) = affC ζ g ∘ genC ζ .h := by
  have hz := ne_zero_of_norm hn
  have hc := conj_eq_inv hn
  have hi : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hz
  funext z
  cases h : g.delta
  · have hk : (s3 g).kstar = g.kstar - 1 := by simp [s3, h]
    have he : (s3 g).eps = g.eps := by simp [s3, h]
    have hd : (s3 g).delta = true := by simp [s3, h]
    have hD : Dz ζ (s3 g) = Dz ζ g + g.eps * ζ ^ (g.kstar - 1) := by
      rw [Dz_eq_ev hz, Dz_eq_ev hz, D_s3_false g h, map_add, ev_C_mul_T]
    simp only [affC, Function.comp_apply, genC, hk, he, hd, h, cj, hD, zpow_sub_one₀ hz]
    linear_combination ((g.eps : ℂ) * ζ ^ g.kstar) * hi
  · have hk : (s3 g).kstar = g.kstar + 1 := by simp [s3, h]
    have he : (s3 g).eps = g.eps := by simp [s3, h]
    have hd : (s3 g).delta = false := by simp [s3, h]
    have hD : Dz ζ (s3 g) = Dz ζ g - g.eps * ζ ^ g.kstar := by
      rw [Dz_eq_ev hz, Dz_eq_ev hz, D_s3_true g h, map_sub, ev_C_mul_T]
    have hci : conj ζ⁻¹ = ζ := by rw [map_inv₀, hc, inv_inv]
    simp only [affC, Function.comp_apply, genC, hk, he, hd, h, cj, hD, zpow_add_one₀ hz,
      map_add, map_sub, map_mul, map_one, hci, Complex.conj_conj]
    ring

/-- **The `ℂ`-intertwining.** -/
theorem affC_step {ζ : ℂ} (hn : ‖ζ‖ = 1) (i : G3) (g : Elt) :
    affC ζ (step i g) = affC ζ g ∘ genC ζ i := by
  cases i
  · exact affC_s1 ζ g
  · exact affC_s2 ζ g
  · exact affC_s3 hn g

/-- `ζ^m = 1` with `m ≠ 0` contradicts transcendence. -/
theorem zpow_ne_one {ζ : ℂ} (ht : Transcendental ℤ ζ) {m : ℤ} (hm : m ≠ 0) : ζ ^ m ≠ 1 := by
  intro h
  have hpow : ζ ^ m.natAbs = 1 := by
    rcases Int.natAbs_eq m with e | e
    · rw [e, zpow_natCast] at h; exact h
    · rw [e, zpow_neg, zpow_natCast, inv_eq_one] at h; exact h
  have hpos : 0 < m.natAbs := Int.natAbs_pos.2 hm
  have halg : IsAlgebraic ℤ (ζ ^ m.natAbs) := hpow ▸ isAlgebraic_one
  exact ht (halg.of_pow hpos)

/-- **Injectivity of the evaluated model** (transcendence of `ζ`). -/
theorem affC_inj {ζ : ℂ} (hn : ‖ζ‖ = 1) (ht : Transcendental ℤ ζ) {g h : Elt}
    (H : affC ζ g = affC ζ h) : SameElt g h := by
  have hz := ne_zero_of_norm hn
  have h0 := congrFun H 0
  have h1 := congrFun H 1
  have hI := congrFun H Complex.I
  have cj0 : ∀ δ, cj δ 0 = 0 := by intro δ; cases δ <;> simp [cj]
  have cj1 : ∀ δ, cj δ 1 = 1 := by intro δ; cases δ <;> simp [cj]
  simp only [affC, cj0, cj1, mul_zero, zero_add, mul_one] at h0 h1 hI
  have hζ1 : ζ - 1 ≠ 0 := sub_ne_zero.2 (ne_one_of_transc ht)
  have hDz : Dz ζ g = Dz ζ h := mul_left_cancel₀ hζ1 h0
  rw [h0, add_left_inj] at h1
  -- h1 : ε ζ^k = ε' ζ^k'
  have hsq : ∀ e : Elt, ((e.eps : ℂ) * ζ ^ e.kstar) ^ 2 = ζ ^ (2 * e.kstar) := by
    intro e
    have he2 : (e.eps : ℂ) ^ 2 = 1 := by
      rcases e.heps with he | he <;> rw [he] <;> norm_num
    rw [mul_pow, he2, one_mul, ← zpow_natCast, ← zpow_mul]
    congr 1; push_cast; ring
  have hk : g.kstar = h.kstar := by
    by_contra hne
    have e2 : ζ ^ (2 * g.kstar) = ζ ^ (2 * h.kstar) := by rw [← hsq, ← hsq, h1]
    have : ζ ^ (2 * g.kstar - 2 * h.kstar) = 1 := by
      rw [zpow_sub₀ hz, e2, div_self (zpow_ne_zero _ hz)]
    exact zpow_ne_one ht (by omega) this
  have hzk : ζ ^ g.kstar ≠ 0 := zpow_ne_zero _ hz
  have he : g.eps = h.eps := by
    rw [hk] at h1
    have := mul_right_cancel₀ (hk ▸ hzk) h1
    exact_mod_cast this
  have hdel : g.delta = h.delta := by
    rw [h0, add_left_inj, he, hk] at hI
    have hne : (h.eps : ℂ) * ζ ^ h.kstar ≠ 0 :=
      mul_ne_zero (by rcases h.heps with e | e <;> rw [e] <;> norm_num) (hk ▸ hzk)
    have := mul_left_cancel₀ hne hI
    have hIc : conj Complex.I ≠ Complex.I := by
      rw [Complex.conj_I]; intro e
      have := congrArg Complex.im e; norm_num at this
    cases hg : g.delta <;> cases hh : h.delta
    · rfl
    · rw [hg, hh] at this; exact absurd this.symm hIc
    · rw [hg, hh] at this; exact absurd this hIc
    · rfl
  have hD : D g = D h := by
    rw [Dz_eq_ev hz, Dz_eq_ev hz] at hDz
    have := ev_eq_zero hz ht (D g - D h) (by rw [map_sub, hDz, sub_self])
    exact sub_eq_zero.1 this
  exact ⟨hk, he, hdel, funext fun i => by rw [← D_apply g i, ← D_apply h i, hD]⟩

end M3Port.EvalZeta

#print axioms M3Port.EvalZeta.ev_eq_zero
#print axioms M3Port.EvalZeta.ev_invert
#print axioms M3Port.EvalZeta.ev_gen
#print axioms M3Port.EvalZeta.affC_step
#print axioms M3Port.EvalZeta.affC_inj
