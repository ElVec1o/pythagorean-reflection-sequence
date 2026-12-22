import HTWreathLim
import HTField
import HTParity

/-!
# Theorem 5.11 (`thm:UU`) for the closed form

`UUcl κ` is `𝒳(ρ(κ), ρ(κ/x); κ, x)`, the right side of Theorem 5.5.
-/

namespace HT

/-- The even part of the closed form is hypertranscendental, for every good parameter, in particular every
integer `κ` with `|κ| ≥ 2`. -/
theorem wreath_even_hypertranscendental {L : Type} [Field L] [CharZero L] (κ : L) (hκ : GoodParam κ) :
    Hypertranscendental (evenPart (UUcl κ)) := by
  refine of_places (fun {R} _ a => evenPart (UUcl a)) (fun i a => ?_) (fun {W} _ _ _ _ B l h0 h1 => ?_) κ hκ
  · beta_reduce
    rw [← map_UUcl]
    ext n
    simp [evenPart]
  · have hex : ∃ m, ¬ B.π ^ (m + 1) ∣ l := by
      by_contra hcon
      push Not at hcon
      refine h0 (B.hsep _ fun n => ?_)
      rcases n with _ | n
      · simp
      · exact hcon n
    obtain ⟨m, hm⟩ := hex
    obtain ⟨e, -, u, hu, he⟩ := B.exists_pow_unit hm
    refine wreath_place B he hu ?_ h0
    by_contra h
    rw [show e = 0 by omega, pow_zero, one_mul] at he
    exact h1 (he ▸ hu)

/-- **Theorem 5.11** for the closed form: `𝒳(ρ(κ), ρ(κ/x); κ, x)` satisfies no algebraic differential
equation over `L[x]`. -/
theorem wreath_hypertranscendental {L : Type} [Field L] [CharZero L] (κ : L) (hκ : GoodParam κ) :
    Hypertranscendental (UUcl κ) := (wreath_even_hypertranscendental κ hκ).of_evenPart

/-- The case of a finite group of order `n ≥ 2`. -/
theorem wreath_nat (n : ℕ) (hn : 2 ≤ n) : Hypertranscendental (UUcl (n : ℂ)) := by
  have := wreath_hypertranscendental ((n : ℤ) : ℂ) (goodParam_int n (by omega) (by omega) (by omega))
  simpa using this

end HT
#print axioms HT.wreath_nat
#print axioms HT.wreath_even_hypertranscendental
