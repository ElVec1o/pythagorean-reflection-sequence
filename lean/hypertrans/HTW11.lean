import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Analysis.Complex.Basic

/-!
# HTW11: three lemmas on polynomials `P ∈ ℂ[q][Y₀, Y₁, …]`

* `tendsto_eval₂`: `P(q, y)` is continuous in `(q, y)`.
* `eval₂_congr_vars`: `P(q, y)` depends only on the coordinates of `y` in `P.vars`.
* `line_root_imp`: if `z ↦ P(w, b + z eₙ)` has a zero in every annulus `ε/2 ≤ ‖z‖ ≤ 3ε/2`, then
  `(∂P/∂Yₙ)(w, b) = 0`.  (The polynomial in `z` has infinitely many zeros, so it is zero; take its derivative.)
  This replaces the Taylor formula, the Laurent coefficient extraction and the two-constants lemma of the hand write-up
  (Lemmas 2.4(c), 5.1, 5.2, 5.3).
-/

namespace HT.W

open Filter Topology Polynomial

noncomputable section

theorem tendsto_eval₂ {ι : Type*} {l : Filter ι} (P : MvPolynomial ℕ ℂ[X]) {q : ι → ℂ} {q0 : ℂ}
    (hq : Tendsto q l (𝓝 q0)) {y : ι → ℕ → ℂ} {y0 : ℕ → ℂ}
    (hy : ∀ j, Tendsto (fun i => y i j) l (𝓝 (y0 j))) :
    Tendsto (fun i => MvPolynomial.eval₂ (Polynomial.evalRingHom (q i)) (y i) P) l
      (𝓝 (MvPolynomial.eval₂ (Polynomial.evalRingHom q0) y0 P)) := by
  induction P using MvPolynomial.induction_on with
  | C p =>
    simp only [MvPolynomial.eval₂_C, Polynomial.coe_evalRingHom]
    exact (p.continuous.tendsto q0).comp hq
  | add p p' hp hp' =>
    simp only [MvPolynomial.eval₂_add]
    exact hp.add hp'
  | mul_X p n hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    exact hp.mul (hy n)

theorem eval₂_congr_vars (f : ℂ[X] →+* ℂ) (P : MvPolynomial ℕ ℂ[X]) {g₁ g₂ : ℕ → ℂ}
    (h : ∀ j ∈ P.vars, g₁ j = g₂ j) : MvPolynomial.eval₂ f g₁ P = MvPolynomial.eval₂ f g₂ P :=
  MvPolynomial.eval₂_congr f g₁ g₂ fun hi hc =>
    h _ ((MvPolynomial.mem_vars_iff_mem_support _).2 ⟨_, MvPolynomial.mem_support_iff.2 hc, hi⟩)

/-- `P ↦ P(w, b + z eₙ)` as a polynomial in `z`. -/
def lineHom (w : ℂ) (b : ℕ → ℂ) (n : ℕ) : MvPolynomial ℕ ℂ[X] →+* ℂ[X] :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (Polynomial.evalRingHom w))
    (fun j => Polynomial.C (b j) + if j = n then Polynomial.X else 0)

theorem eval_lineHom (w : ℂ) (b : ℕ → ℂ) (n : ℕ) (z : ℂ) (P : MvPolynomial ℕ ℂ[X]) :
    (lineHom w b n P).eval z =
      MvPolynomial.eval₂ (Polynomial.evalRingHom w) (fun j => b j + if j = n then z else 0) P := by
  induction P using MvPolynomial.induction_on with
  | C p => simp [lineHom]
  | add p p' hp hp' => rw [map_add, Polynomial.eval_add, hp, hp', MvPolynomial.eval₂_add]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, hp, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    congr 1
    simp only [lineHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
    split_ifs <;> simp

theorem derivative_lineHom (w : ℂ) (b : ℕ → ℂ) (n : ℕ) (P : MvPolynomial ℕ ℂ[X]) :
    Polynomial.derivative (lineHom w b n P) = lineHom w b n (MvPolynomial.pderiv n P) := by
  induction P using MvPolynomial.induction_on with
  | C p => simp [lineHom]
  | add p p' hp hp' => rw [map_add, map_add, map_add, map_add, hp, hp']
  | mul_X p i hp =>
    have hX : lineHom w b n (MvPolynomial.X i) =
        Polynomial.C (b i) + if i = n then Polynomial.X else 0 := by
      simp [lineHom]
    rw [map_mul, Polynomial.derivative_mul, hp, Derivation.leibniz, MvPolynomial.pderiv_X, hX]
    simp only [smul_eq_mul, map_add, map_mul, hX]
    by_cases h : i = n
    · subst h
      simp
      ring
    · simp [h]
      ring

theorem line_root_imp (w : ℂ) (b : ℕ → ℂ) (n : ℕ) (P : MvPolynomial ℕ ℂ[X])
    (h : ∀ ε : ℝ, 0 < ε → ∃ z : ℂ, ε / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 3 * ε / 2 ∧
      MvPolynomial.eval₂ (Polynomial.evalRingHom w) (fun j => b j + if j = n then z else 0) P = 0) :
    MvPolynomial.eval₂ (Polynomial.evalRingHom w) b (MvPolynomial.pderiv n P) = 0 := by
  have hpos : ∀ l : ℕ, (0 : ℝ) < (1 / 4) ^ l := fun l => by positivity
  choose z hz1 hz2 hz3 using fun l : ℕ => h ((1 / 4) ^ l) (hpos l)
  have hinj : Function.Injective z := by
    apply Function.Injective.of_lt_imp_ne
    intro l l' hll heq
    have h1 := hz1 l
    have h2 := hz2 l'
    rw [heq] at h1
    have h3 : (1 / 4 : ℝ) ^ l' ≤ (1 / 4) ^ (l + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hll
    have h4 : (1 / 4 : ℝ) ^ (l + 1) = (1 / 4) ^ l * (1 / 4) := pow_succ _ _
    have := hpos l
    nlinarith
  have hroot : ∀ l, z l ∈ {x | (lineHom w b n P).IsRoot x} := by
    intro l
    show (lineHom w b n P).eval (z l) = 0
    rw [eval_lineHom]
    exact hz3 l
  have hzero : lineHom w b n P = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot _ (Set.infinite_of_injective_forall_mem hinj hroot)
  have h1 := derivative_lineHom w b n P
  rw [hzero, Polynomial.derivative_zero] at h1
  have h2 := eval_lineHom w b n 0 (MvPolynomial.pderiv n P)
  rw [← h1, Polynomial.eval_zero] at h2
  rw [h2]
  congr 1
  funext j
  split_ifs <;> simp

end

end HT.W

#print axioms HT.W.line_root_imp
#print axioms HT.W.tendsto_eval₂
#print axioms HT.W.eval₂_congr_vars
