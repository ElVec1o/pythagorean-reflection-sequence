import HTLJ10
import HTLambert
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# HTLJ11: rational data for the bridge
-/

namespace HT.LJ

open Polynomial HT

noncomputable section

lemma int_pow_period (p : ℕ) [hp : Fact p.Prime] (M : ℕ) (m : ℤ) (hm : ¬ (p : ℤ) ∣ m) :
    ((p : ℤ) ^ M) ∣ m ^ (2 * (Nat.totient (p ^ M) * p ^ M)) - 1 := by
  have hcop : Nat.Coprime m.natAbs (p ^ M) := by
    refine Nat.Coprime.pow_right _ ?_
    rw [Nat.coprime_comm, hp.out.coprime_iff_not_dvd]
    exact fun h => hm (Int.natCast_dvd.2 h)
  have h1 := Nat.ModEq.pow_totient hcop
  have h2 : m.natAbs ^ (Nat.totient (p ^ M) * (2 * p ^ M)) ≡ 1 [MOD p ^ M] := by
    rw [pow_mul]; simpa using h1.pow (2 * p ^ M)
  have h3 := Nat.modEq_iff_dvd.1 h2
  have h4 : m ^ (2 * (Nat.totient (p ^ M) * p ^ M)) =
      ((m.natAbs ^ (Nat.totient (p ^ M) * (2 * p ^ M)) : ℕ) : ℤ) := by
    rw [pow_mul, ← Int.natAbs_sq, Int.natCast_pow, ← pow_mul]
    congr 1; ring
  rw [h4]
  have : ((p : ℤ) ^ M) = ((p ^ M : ℕ) : ℤ) := by push_cast; rfl
  rw [this]
  simpa using (dvd_neg.2 h3)

lemma rat_decomp (p : ℕ) [hp : Fact p.Prime] (b : ℚ) (hb : 1 ≤ padicValRat p b) :
    ∃ (w : ℕ) (n : ℤ), 1 ≤ w ∧ ¬ (p : ℤ) ∣ n ∧ ¬ p ∣ b.den ∧
      b = (p : ℚ) ^ w * (n : ℚ) / (b.den : ℚ) := by
  have hb0 : b ≠ 0 := by rintro rfl; simp [padicValRat] at hb
  have hnum : b.num ≠ 0 := Rat.num_ne_zero.2 hb0
  have hden : ¬ p ∣ b.den := by
    intro h
    have hnp : ¬ (p : ℤ) ∣ b.num := fun h' => by
      have := Nat.dvd_gcd (Int.natCast_dvd.1 h') h
      rw [b.reduced] at this
      exact hp.out.one_lt.ne' (Nat.dvd_one.1 this)
    have h1 : padicValInt p b.num = 0 := padicValInt.eq_zero_of_not_dvd hnp
    have h2 : 1 ≤ padicValNat p b.den := one_le_padicValNat_of_dvd b.den_nz h
    unfold padicValRat at hb
    omega
  have hpn : (p : ℤ) ∣ b.num := by
    by_contra hnp
    have h1 : padicValInt p b.num = 0 := padicValInt.eq_zero_of_not_dvd hnp
    have h2 : padicValNat p b.den = 0 := padicValNat.eq_zero_of_not_dvd hden
    unfold padicValRat at hb
    omega
  obtain ⟨e, n', hn', he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.2 hnum) p
    hp.out.ne_one
  have hsign : b.num.sign * (b.num.natAbs : ℤ) = b.num := Int.sign_mul_natAbs _
  have hsign1 : b.num.sign.natAbs = 1 := Int.natAbs_sign_of_ne_zero hnum
  refine ⟨e, b.num.sign * n', ?_, ?_, hden, ?_⟩
  · by_contra h0
    have : e = 0 := by omega
    rw [this, pow_zero, one_mul] at he
    exact hn' (he ▸ Int.natCast_dvd.1 hpn)
  · intro hd
    have := Int.natCast_dvd.1 hd
    rw [Int.natAbs_mul, hsign1, one_mul, Int.natAbs_natCast] at this
    exact hn' this
  · have h1 : (b.num : ℚ) = (p : ℚ) ^ e * ((b.num.sign * n' : ℤ) : ℚ) := by
      have : b.num = (p : ℤ) ^ e * (b.num.sign * n') := by
        have h5 : (b.num.natAbs : ℤ) = (p : ℤ) ^ e * n' := by rw [he]; push_cast; ring
        calc b.num = b.num.sign * (b.num.natAbs : ℤ) := hsign.symm
          _ = _ := by rw [h5]; ring
      exact_mod_cast this
    conv_lhs => rw [← Rat.num_div_den b]
    rw [h1]

section Elem

variable (p : ℕ) [hp : Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]

lemma elem_data [CharZero (FractionRing (WittVector p k))] (b : ℚ) (hb : 1 ≤ padicValRat p b) :
    ∃ (w : ℕ) (u : WittVector p k) (c : ℚ), 1 ≤ w ∧ IsUnit u ∧ b = (p : ℚ) ^ w * c ∧
      algebraMap (WittVector p k) (FractionRing (WittVector p k)) u =
        (c : FractionRing (WittVector p k)) ∧
      ∀ M, (p : WittVector p k) ^ M ∣ u ^ (2 * (Nat.totient (p ^ M) * p ^ M)) - 1 := by
  obtain ⟨w, n, hw, hn, hden, hb'⟩ := rat_decomp p b hb
  have hdenU : IsUnit ((b.den : ℕ) : WittVector p k) := witt_isUnit_natCast p k hden
  obtain ⟨d, hd⟩ := hdenU
  have hnU : IsUnit ((n : ℤ) : WittVector p k) := by
    have h1 : IsUnit ((n.natAbs : ℕ) : WittVector p k) :=
      witt_isUnit_natCast p k (fun h => hn (Int.natCast_dvd.2 h))
    rcases Int.natAbs_eq n with h | h
    · rw [h]; simpa using h1
    · rw [h]; simpa using h1.neg
  refine ⟨w, (n : WittVector p k) * ↑d⁻¹, (n : ℚ) / (b.den : ℚ), hw, hnU.mul (Units.isUnit _), ?_, ?_, ?_⟩
  · rw [mul_div_assoc] at hb'; exact hb'
  · have h4 : (algebraMap (WittVector p k) (FractionRing (WittVector p k))) ((n : WittVector p k) * ↑d⁻¹) *
        (b.den : FractionRing (WittVector p k)) = n := by
      rw [← map_natCast (algebraMap (WittVector p k) (FractionRing (WittVector p k))), ← hd, ← map_mul,
        mul_assoc, Units.inv_mul, mul_one, map_intCast]
    have hne : (b.den : FractionRing (WittVector p k)) ≠ 0 := Nat.cast_ne_zero.2 b.den_nz
    have hc : (((n : ℚ) / (b.den : ℚ) : ℚ) : FractionRing (WittVector p k)) =
        (n : FractionRing (WittVector p k)) / (b.den : FractionRing (WittVector p k)) := by
      push_cast; rfl
    rw [hc]
    exact (eq_div_iff hne).2 h4
  · intro M
    set T := 2 * (Nat.totient (p ^ M) * p ^ M) with hT
    have h1 := int_pow_period p M n hn
    have h2 := int_pow_period p M (b.den : ℤ) (fun h => hden (Int.natCast_dvd_natCast.1 h))
    have h3 : (p : WittVector p k) ^ M ∣ (n : WittVector p k) ^ T - (b.den : WittVector p k) ^ T := by
      have := map_dvd (Int.castRingHom (WittVector p k)) (dvd_sub h1 h2)
      simpa using this
    have h5 : ((n : WittVector p k) * ↑d⁻¹) ^ T - 1 =
        ((n : WittVector p k) ^ T - (b.den : WittVector p k) ^ T) * ((↑d⁻¹ : WittVector p k)) ^ T := by
      have e : ((d : WittVector p k)) ^ T * ((↑d⁻¹ : WittVector p k)) ^ T = 1 := by
        rw [← mul_pow, Units.mul_inv, one_pow]
      rw [mul_pow, sub_mul, ← hd, e]
    rw [h5]
    exact Dvd.dvd.mul_right h3 _

end Elem

end

end HT.LJ
