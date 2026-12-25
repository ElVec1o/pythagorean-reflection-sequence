import PW6_Inner
import HTR7b

/-!
# PW8a: `theoremA` applied to `gS c`

`gS_hyperT`: `κ = 2`, `N = Nlat c`, `Np τ = Nlat c (-τ)`, `H = Hf c`, for any odd `c ≠ 0`.
Also the odd function `ca a m x = a^x - a^{-x}` on `ZMod m`.
-/

namespace HT.R.PW

open Complex HT.W HT.R
open scoped Real

noncomputable section

section TheoremA

variable {m : ℕ} [NeZero m] (c : ZMod m → ℂ)

/-- `g = N + h|0` on the upper half-plane. -/
theorem per_gN (hc : Function.Odd c) {τ : ℂ} (hτ : 0 < τ.im) :
    ev (eT τ) (gS c) = Nlat c τ + slash 2 m (Hf c) τ := by
  have h1 := outer c hc hτ
  have h2 : slash 2 m (Hf c) τ = -(1 / (4 * (π : ℂ) ^ 2)) * (Sfun c (-τ) - Sfun c τ) := inner c hc hτ
  rw [h1, h2]
  unfold Nlat
  ring

/-- `Np = g + h|0` on the upper half-plane, `Np τ = N(-τ)`. -/
theorem per_gNp (hc : Function.Odd c) {τ : ℂ} (hτ : 0 < τ.im) :
    Nlat c (-τ) = ev (eT τ) (gS c) + slash 2 m (Hf c) τ := by
  have h1 := outer c hc hτ
  have h2 : slash 2 m (Hf c) τ = -(1 / (4 * (π : ℂ) ^ 2)) * (Sfun c (-τ) - Sfun c τ) := inner c hc hτ
  rw [h1, h2]
  unfold Nlat
  rw [neg_sq]
  ring

/-- **The odd weight-2 case**: `∑_{k,l≥1} c(k) l q^{kl}` for `c` odd, `c ≠ 0`. -/
theorem gS_hyperT (hc : Function.Odd c) (hc0 : c ≠ 0) : HyperT (gS c) := by
  have hNp : DifferentiableOn ℂ (fun τ : ℂ => Nlat c (-τ)) {τ : ℂ | -τ ∈ Complex.slitPlane} :=
    (Nlat_diff c hc).comp differentiable_neg.differentiableOn fun τ hτ => hτ
  exact theoremA (pb_gS c) (κ := 2) (m := m) one_le_two (Nat.pos_of_ne_zero (NeZero.ne m))
    (Hf_analytic c) (Hf_zero c) (Hf_ne c hc0) (Nlat_diff c hc) (Nlat_bounds c hc) hNp
    (fun τ hτ => per_gN c hc hτ) (fun τ hτ => per_gNp c hc hτ)

end TheoremA

/-! ### The odd function `ζ^k - ζ^{-k}` -/

/-- `x ↦ a^x - a^{-x}` on `ZMod m`. -/
def ca (a : ℂ) (m : ℕ) (x : ZMod m) : ℂ := a ^ x.val - a⁻¹ ^ x.val

theorem ca_nat {a : ℂ} {m : ℕ} (h : a ^ m = 1) (k : ℕ) :
    ca a m ((k : ℕ) : ZMod m) = a ^ k - a⁻¹ ^ k := by
  have h' : a⁻¹ ^ m = 1 := by rw [inv_pow, h, inv_one]
  unfold ca
  rw [ZMod.val_natCast, ← pow_eq_pow_mod k h, ← pow_eq_pow_mod k h']

theorem pow_flip {b : ℂ} {m k : ℕ} (h : b ^ m = 1) (hk : k ≤ m) : b ^ (m - k) = b⁻¹ ^ k := by
  have h1 : b ^ (m - k) * b ^ k = 1 := by rw [← pow_add, Nat.sub_add_cancel hk, h]
  rw [inv_pow]
  exact eq_inv_of_mul_eq_one_left h1

theorem ca_odd {a : ℂ} {m : ℕ} [NeZero m] (h : a ^ m = 1) : Function.Odd (ca a m) := by
  intro x
  have h' : a⁻¹ ^ m = 1 := by rw [inv_pow, h, inv_one]
  have hx : x.val ≤ m := (ZMod.val_lt x).le
  have e : -x = ((m - x.val : ℕ) : ZMod m) := by
    rw [Nat.cast_sub hx, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
  rw [e, ca_nat h, pow_flip h hx, pow_flip h' hx, inv_inv]
  unfold ca
  ring

end

end HT.R.PW

#print axioms HT.R.PW.gS_hyperT
