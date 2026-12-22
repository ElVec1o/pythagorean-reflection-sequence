import HTGeoWord
import Mathlib.Tactic.FieldSimp

/-!
# HTGeoRel: the relation that makes some words `W r` not geodesic (Lemma C)

With `R = hx` and `S = yRy`: `S^p R^(p+q) S^q = R^q S^(p+q) R^p`.  The right side, written out, has two letters `y` less.
Hence `W r` is not geodesic if `r 2 = r 1 + r 3` or `r 4 = r 3 + r 5`.
-/

namespace HTGeo

open M3Port.Cayley M3Port.EvalZeta ComplexConjugate

theorem evalG_append (s : G3 → ℂ → ℂ) (u v : List G3) (z : ℂ) : evalG s (u ++ v) z = evalG s u (evalG s v z) := by
  induction u with
  | nil => rfl
  | cons i u ih => simp only [List.cons_append, evalG, Function.comp_apply, ih]

theorem evalG_R (ζ : ℂ) (n : ℕ) (z : ℂ) : evalG (genC ζ) (R n) z = ζ⁻¹ ^ n * (z - 1) + 1 := by
  induction n with
  | zero => simp [R, evalG]
  | succ n ih =>
    simp only [R, evalG, Function.comp_apply, ih, genC, Complex.conj_conj]
    ring

theorem evalG_y (ζ : ℂ) (w : List G3) (z : ℂ) : evalG (genC ζ) (.y :: w) z = -conj (evalG (genC ζ) w z) := rfl

/-- **Lemma C**, the relation. -/
theorem relation {ζ : ℂ} (hn : ‖ζ‖ = 1) (p q : ℕ) (rest : List G3) :
    evalG (genC ζ) (.y :: (R p ++ .y :: (R (p + q) ++ .y :: (R q ++ .y :: rest)))) =
      evalG (genC ζ) (R q ++ .y :: (R (p + q) ++ .y :: (R p ++ rest))) := by
  have hz := ne_zero_of_norm hn
  have hc := conj_eq_inv hn
  funext z
  simp only [evalG_append, evalG_y, evalG_R, map_add, map_sub, map_mul, map_neg, map_pow, map_inv₀, map_one, hc, inv_inv,
    Complex.conj_conj]
  generalize evalG (genC ζ) rest z = Z
  have hp : ζ ^ p ≠ 0 := pow_ne_zero _ hz
  have hq : ζ ^ q ≠ 0 := pow_ne_zero _ hz
  simp only [inv_pow, pow_add]
  generalize ζ ^ p = a at *
  generalize ζ ^ q = b at *
  field_simp
  ring

theorem not_geod {ζ : ℂ} (hn : ‖ζ‖ = 1) (p q : ℕ) (pre rest : List G3) :
    ¬ IsGeod (genC ζ) (pre ++ .y :: (R p ++ .y :: (R (p + q) ++ .y :: (R q ++ .y :: rest)))) := by
  intro h
  have := h (pre ++ (R q ++ .y :: (R (p + q) ++ .y :: (R p ++ rest)))) (by
    funext z; rw [evalG_append _ pre, evalG_append _ pre, relation hn])
  simp only [List.length_append, List.length_cons, length_R] at this
  omega

theorem not_geod_W {ζ : ℂ} (hn : ‖ζ‖ = 1) (r : ℕ → ℕ) (hr : r 2 = r 1 + r 3 ∨ r 4 = r 3 + r 5) :
    ¬ IsGeod (genC ζ) (W r) := by
  rcases hr with h | h
  · have := not_geod hn (r 1) (r 3) (R (r 0)) (tailW 2 4 r)
    rwa [← h] at this
  · have := not_geod hn (r 3) (r 5) (R (r 0) ++ .y :: (R (r 1) ++ .y :: R (r 2))) (tailW 0 6 r)
    rw [← h] at this
    simpa [W, tailW] using this

end HTGeo

#print axioms HTGeo.relation
#print axioms HTGeo.not_geod_W
