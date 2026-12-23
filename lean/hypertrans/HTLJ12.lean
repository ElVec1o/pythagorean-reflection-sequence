import HTLJ11
import HTIndepTransfer

/-!
# HTLJ12: the capstone over a field of characteristic zero
-/

namespace HT.LJ

open Polynomial HT

noncomputable section

/-- **Weighted Lambert series are differentially independent.**  For a prime `p`, `j ≥ 0` and pairwise
distinct rationals `b_i` with `v_p(b_i) ≥ 1` (for `p = 2`, no two with `b_{i'} = -b_i`), the series
`∑ k^j b_i^k q^k/(1-q^k)` are differentially independent over `ℂ(q)`, indeed over any characteristic-zero
field `L`. -/
theorem lambertJ_block_indep_aux (p : ℕ) [hp : Fact p.Prime] (k : Type) [Field k] [CharP k p]
    [IsAlgClosed k] (j r : ℕ) (b : Fin r → ℚ)
    (hinj : Function.Injective b) (hval : ∀ i, 1 ≤ padicValRat p (b i))
    (hsign : p = 2 → ∀ i i', b i' ≠ -b i) {L : Type*} [Field L] [CharZero L] :
    DiffIndep fun i => HT.UN.lambertJ j (((b i : ℚ)) : L) := by
  classical
  have : CharZero (WittVector p k) := witt_charZero p k
  have : CharZero (FractionRing (WittVector p k)) := charZero_of_injective_algebraMap
    (IsFractionRing.injective (WittVector p k) (FractionRing (WittVector p k)))
  choose w u c hw hu hbc hual hper using fun i => elem_data p k (b i) (hval i)
  let x : Fin r → (WittVector p k) := fun i => (p : (WittVector p k)) ^ w i * u i
  have hdist : ∀ i i', i ≠ i' → w i = w i' → u i ^ p ≠ u i' ^ p := by
    intro i i' hne hww heq
    have h1 : (c i) ^ p = (c i') ^ p := by
      have h2 := congrArg (algebraMap (WittVector p k) (FractionRing (WittVector p k))) heq
      rw [map_pow, map_pow, hual, hual] at h2
      exact_mod_cast h2
    have h3 : (b i) ^ p = (b i') ^ p := by
      rw [hbc i, hbc i', mul_pow, mul_pow, h1, hww]
    rcases hp.out.eq_two_or_odd' with h2 | hodd
    · subst h2
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h4 | h4
      · exact hne (hinj h4)
      · exact hsign rfl i' i h4
    · exact hne (hinj (hodd.strictMono_pow.injective h3))
  have hW := lj_W (plWitt p k) p hp.out rfl j x u w (fun i => rfl) hw (fun i => (hu i).ne_zero) hdist
    (fun M => ⟨2 * (Nat.totient (p ^ M) * p ^ M), by
      have := Nat.totient_pos.2 (pow_pos hp.out.pos M)
      exact Nat.mul_pos (by norm_num) (Nat.mul_pos this (pow_pos hp.out.pos M)),
      ⟨2 * Nat.totient (p ^ M), by ring⟩, fun i => hper i M⟩)
    (fun N hN hN1 => witt_roots p k N hN hN1) (fun n hn => witt_isUnit_natCast p k hn)
  have h3 := DiffIndep.transfer (O := (WittVector p k)) (K := FractionRing (WittVector p k)) (F := ℚ) (L := L)
    (f := fun i => HT.UN.lambertJ j (x i)) (f₀ := fun i => HT.UN.lambertJ j (b i))
    (fun i => by
      rw [HT.UN.map_lambertJ, HT.UN.map_lambertJ]
      congr 1
      simp only [x, map_mul, map_pow, map_natCast, hual]
      rw [hbc i]
      simp)
    hW
  simpa [HT.UN.map_lambertJ] using h3

theorem lambertJ_block_indep (p : ℕ) [hp : Fact p.Prime] (j r : ℕ) (b : Fin r → ℚ)
    (hinj : Function.Injective b) (hval : ∀ i, 1 ≤ padicValRat p (b i))
    (hsign : p = 2 → ∀ i i', b i' ≠ -b i) {L : Type*} [Field L] [CharZero L] :
    DiffIndep fun i => HT.UN.lambertJ j (((b i : ℚ)) : L) :=
  lambertJ_block_indep_aux p (AlgebraicClosure (ZMod p)) j r b hinj hval hsign

end

end HT.LJ
#print axioms HT.LJ.lambertJ_block_indep
