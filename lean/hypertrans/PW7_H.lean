import PW4_Lip
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
import Mathlib.LinearAlgebra.Vandermonde

/-!
# PW7: the series `g` and `H`

`dS f = ∑_{k,l≥1} f k l q^{kl}` (as a power series; the same body as `HT.UN.dsum`).
* `pb_dS`, `ev_dS`: polynomially bounded coefficients, and `ev q (dS f)` as an absolutely convergent double sum,
  when `‖f k l‖ ≤ B l`;
* `gS c = ∑ c(k) l q^{kl}`, `hS c = ∑ l ĉ(l) q^{nl}`, `Hf c Y = m⁻² ev Y (hS c)`;
* `Hf_analytic`, `Hf_zero`, `Hf_ne`: the hypotheses of `theoremA` on `H` (`Hf_ne` by a Vandermonde determinant).
-/

namespace HT.R.PW

open Complex Filter Topology Metric HT.W HT.R
open scoped Real

noncomputable section

/-! ### Double series -/

/-- `∑_{k,l≥1} f k l q^{kl}`. -/
def dS (f : ℕ → ℕ → ℂ) : PowerSeries ℂ := PowerSeries.mk fun N => ∑ k ∈ N.divisors, f k (N / k)

theorem coeff_dS (f : ℕ → ℕ → ℂ) (N : ℕ) :
    PowerSeries.coeff N (dS f) = ∑ k ∈ N.divisors, f k (N / k) := by
  unfold dS
  rw [PowerSeries.coeff_mk]

theorem coeff_dS_zero (f : ℕ → ℕ → ℂ) : PowerSeries.coeff 0 (dS f) = 0 := by
  rw [coeff_dS, Nat.divisors_zero, Finset.sum_empty]

/-- The double-sum term with both indices shifted to start at `0`. -/
def dT (f : ℕ → ℕ → ℂ) (q : ℂ) (p : ℕ × ℕ) : ℂ :=
  f (p.1 + 1) (p.2 + 1) * q ^ ((p.1 + 1) * (p.2 + 1))

section Double

variable {f : ℕ → ℕ → ℂ} {B : ℝ}

theorem pb_dS (hB : 0 ≤ B) (h : ∀ k l, ‖f k l‖ ≤ B * (l : ℝ)) : PB (dS f) := by
  refine ⟨B, 2, fun n => ?_⟩
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [coeff_dS]
  calc ‖∑ k ∈ n.divisors, f k (n / k)‖ ≤ ∑ k ∈ n.divisors, ‖f k (n / k)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ n.divisors, B * (n : ℝ) := by
        refine Finset.sum_le_sum fun k _ => (h k (n / k)).trans ?_
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Nat.div_le_self n k)) hB
    _ = (n.divisors.card : ℝ) * (B * (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * (B * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.card_divisors_le_self n)) (mul_nonneg hB hn)
    _ ≤ B * ((n : ℝ) + 1) ^ 2 := by nlinarith [mul_nonneg hB hn]

theorem dP_summable (h : ∀ k l, ‖f k l‖ ≤ B * (l : ℝ)) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun p : ℕ+ × ℕ+ => f (p.1 : ℕ) (p.2 : ℕ) * q ^ ((p.1 : ℕ) * (p.2 : ℕ)) := by
  have hr : ‖(‖q‖ : ℝ)‖ < 1 := by rwa [norm_norm]
  have h0 := (summable_prod_mul_pow (𝕜 := ℝ) 1 hr).mul_left B
  refine Summable.of_norm_bounded h0 fun p => ?_
  rw [norm_mul, norm_pow, pow_one, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h _ _) (pow_nonneg (norm_nonneg _) _)

/-- `ℕ × ℕ ≃ ℕ+ × ℕ+`, `(a,b) ↦ (a+1,b+1)`. -/
def e2 : ℕ × ℕ ≃ ℕ+ × ℕ+ := Equiv.prodCongr Equiv.pnatEquivNat.symm Equiv.pnatEquivNat.symm

theorem dT_summable (h : ∀ k l, ‖f k l‖ ≤ B * (l : ℝ)) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun p : ℕ × ℕ => dT f q p :=
  (Equiv.summable_iff (f := fun p : ℕ+ × ℕ+ => f (p.1 : ℕ) (p.2 : ℕ) * q ^ ((p.1 : ℕ) * (p.2 : ℕ))) e2).2
    (dP_summable h hq)

theorem ev_dS (hB : 0 ≤ B) (h : ∀ k l, ‖f k l‖ ≤ B * (l : ℝ)) {q : ℂ} (hq : ‖q‖ < 1) :
    ev q (dS f) = ∑' p : ℕ × ℕ, dT f q p := by
  have hF := dP_summable h hq
  set F : ℕ+ × ℕ+ → ℂ := fun p => f (p.1 : ℕ) (p.2 : ℕ) * q ^ ((p.1 : ℕ) * (p.2 : ℕ)) with hFdef
  have h1 : HasSum (F ∘ sigmaAntidiagonalEquivProd) (∑' p, F p) :=
    (Equiv.hasSum_iff sigmaAntidiagonalEquivProd).2 hF.hasSum
  have h2 : HasSum (fun n : ℕ+ => ∑ x : Nat.divisorsAntidiagonal (n : ℕ),
      (F ∘ sigmaAntidiagonalEquivProd) ⟨n, x⟩) (∑' p, F p) :=
    h1.sigma fun n => hasSum_fintype _
  have h3 : ∀ n : ℕ+, ∑ x : Nat.divisorsAntidiagonal (n : ℕ), (F ∘ sigmaAntidiagonalEquivProd) ⟨n, x⟩
      = PowerSeries.coeff (n : ℕ) (dS f) * q ^ (n : ℕ) := by
    intro n
    have a1 : ∀ x : Nat.divisorsAntidiagonal (n : ℕ), (F ∘ sigmaAntidiagonalEquivProd) ⟨n, x⟩
        = (fun y : ℕ × ℕ => f y.1 y.2 * q ^ (n : ℕ)) x.1 := by
      intro x
      show f x.1.1 x.1.2 * q ^ (x.1.1 * x.1.2) = f x.1.1 x.1.2 * q ^ (n : ℕ)
      rw [(Nat.mem_divisorsAntidiagonal.1 x.2).1]
    have a2 : ∑ x : Nat.divisorsAntidiagonal (n : ℕ), (fun y : ℕ × ℕ => f y.1 y.2 * q ^ (n : ℕ)) x.1
        = ∑ y ∈ Nat.divisorsAntidiagonal (n : ℕ), f y.1 y.2 * q ^ (n : ℕ) :=
      Finset.sum_coe_sort (Nat.divisorsAntidiagonal (n : ℕ)) (fun y : ℕ × ℕ => f y.1 y.2 * q ^ (n : ℕ))
    have a3 : ∑ y ∈ Nat.divisorsAntidiagonal (n : ℕ), f y.1 y.2
        = ∑ k ∈ (n : ℕ).divisors, f k ((n : ℕ) / k) := Nat.sum_divisorsAntidiagonal f
    rw [Finset.sum_congr rfl fun x _ => a1 x, a2, ← Finset.sum_mul, a3, coeff_dS]
  have h4 : HasSum (fun n : ℕ+ => PowerSeries.coeff (n : ℕ) (dS f) * q ^ (n : ℕ)) (∑' p, F p) := by
    have h5 : (fun n : ℕ+ => ∑ x : Nat.divisorsAntidiagonal (n : ℕ),
        (F ∘ sigmaAntidiagonalEquivProd) ⟨n, x⟩)
        = fun n : ℕ+ => PowerSeries.coeff (n : ℕ) (dS f) * q ^ (n : ℕ) := funext h3
    rwa [h5] at h2
  have hs : Summable fun n : ℕ => PowerSeries.coeff n (dS f) * q ^ n := (pb_dS hB h).summable hq
  have h6 : PowerSeries.coeff 0 (dS f) * q ^ 0
      + ∑' n : ℕ+, PowerSeries.coeff (n : ℕ) (dS f) * q ^ (n : ℕ) = ev q (dS f) :=
    tsum_zero_pnat_eq_tsum_nat hs
  rw [← h6, coeff_dS_zero, zero_mul, zero_add, h4.tsum_eq]
  exact (e2.tsum_eq F).symm

end Double

/-! ### `g` and `H` -/

section GH

variable {m : ℕ} [NeZero m] (c : ZMod m → ℂ)

/-- The coefficients of `g`. -/
def gF (k l : ℕ) : ℂ := c ((k : ℕ) : ZMod m) * (l : ℂ)

/-- The coefficients of `m² H`. -/
def hF (_n l : ℕ) : ℂ := (l : ℂ) * chat c l

/-- `g = ∑_{k,l≥1} c(k) l q^{kl}`. -/
def gS : PowerSeries ℂ := dS (gF c)

/-- `∑_{n,l≥1} l ĉ(l) q^{nl}`. -/
def hS : PowerSeries ℂ := dS (hF c)

theorem gF_le (k l : ℕ) : ‖gF c k l‖ ≤ (∑ y : ZMod m, ‖c y‖) * (l : ℝ) := by
  unfold gF
  rw [norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right (norm_c_le c _) (Nat.cast_nonneg l)

theorem sum_norm_nonneg : 0 ≤ ∑ y : ZMod m, ‖c y‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem norm_eT_real (x : ℝ) : ‖eT (x : ℂ)‖ = 1 := by
  rw [norm_eT, Complex.ofReal_im, mul_zero, Real.exp_zero]

theorem norm_chat_le (l : ℕ) : ‖chat c l‖ ≤ ∑ y : ZMod m, ‖c y‖ := by
  unfold chat
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  rw [← sum_range_zmod (fun y : ZMod m => ‖c y‖)]
  refine Finset.sum_congr rfl fun r _ => ?_
  have e : (r : ℂ) * (l : ℂ) / (m : ℂ) = (((r : ℝ) * (l : ℝ) / (m : ℝ) : ℝ) : ℂ) := by simp
  rw [norm_mul, e, norm_eT_real, mul_one]

theorem hF_le (n l : ℕ) : ‖hF c n l‖ ≤ (∑ y : ZMod m, ‖c y‖) * (l : ℝ) := by
  unfold hF
  rw [norm_mul, Complex.norm_natCast, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_chat_le c l) (Nat.cast_nonneg l)

theorem pb_gS : PB (gS c) := pb_dS (sum_norm_nonneg c) (gF_le c)

theorem pb_hS : PB (hS c) := pb_dS (sum_norm_nonneg c) (hF_le c)

/-- `H(Y) = m⁻² ∑_{n,l≥1} l ĉ(l) Y^{nl}`. -/
def Hf (Y : ℂ) : ℂ := ((m : ℂ) ^ 2)⁻¹ * ev Y (hS c)

theorem Hf_analytic : AnalyticOnNhd ℂ (Hf c) (ball 0 1) := by
  have h : DifferentiableOn ℂ (Hf c) (ball 0 1) :=
    (differentiableOn_ev (pb_hS c)).const_mul (((m : ℂ) ^ 2)⁻¹)
  exact h.analyticOnNhd isOpen_ball

theorem Hf_zero : Hf c 0 = 0 := by
  unfold Hf hS
  rw [ev_zero_arg, coeff_dS_zero, mul_zero]

theorem eT_div_inj {r s : ℕ} (hr : r < m) (hs : s < m)
    (h : eT ((r : ℂ) / (m : ℂ)) = eT ((s : ℂ) / (m : ℂ))) : r = s := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  unfold eT at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h2 : (r : ℂ) / (m : ℂ) = (s : ℂ) / (m : ℂ) + (n : ℂ) := by
    apply mul_left_cancel₀ Complex.two_pi_I_ne_zero
    linear_combination hn
  have h3 : (r : ℂ) = (s : ℂ) + (n : ℂ) * (m : ℂ) := by
    field_simp at h2
    linear_combination h2
  have h4 : (r : ℤ) = (s : ℤ) + n * (m : ℤ) := by exact_mod_cast h3
  have h5 : ((r : ℤ)) % (m : ℤ) = ((s : ℤ)) % (m : ℤ) := by
    rw [h4, Int.add_mul_emod_self_right]
  have h6 : r % m = s % m := by exact_mod_cast h5
  rwa [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs] at h6

/-- If `ĉ(l) = 0` for all `l ≥ 1`, then `c = 0` (Vandermonde). -/
theorem c_zero_of_chat (h : ∀ N : ℕ, 0 < N → chat c N = 0) : c = 0 := by
  let v : Fin m → ℂ := fun r => eT (((r : ℕ) : ℂ) / (m : ℂ))
  let w : Fin m → ℂ := fun r => c (((r : ℕ) : ℕ) : ZMod m) * v r
  have hv : Function.Injective v := fun a b hab => Fin.ext (eT_div_inj a.2 b.2 hab)
  have hw : w = 0 := by
    refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hv fun i => ?_
    have h1 := h ((i : ℕ) + 1) (Nat.succ_pos _)
    unfold chat at h1
    rw [Finset.sum_range] at h1
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h1
    show c (((j : ℕ) : ℕ) : ZMod m) * eT (((j : ℕ) : ℂ) / (m : ℂ)) * eT (((j : ℕ) : ℂ) / (m : ℂ)) ^ (i : ℕ) = _
    rw [mul_assoc, ← pow_succ', eT_pow]
    congr 2
    ring
  funext x
  have h2 : w ⟨x.val, ZMod.val_lt x⟩ = 0 := congrFun hw _
  have h3 : c ((x.val : ℕ) : ZMod m) * eT ((x.val : ℂ) / (m : ℂ)) = 0 := h2
  rw [ZMod.natCast_zmod_val] at h3
  exact (mul_eq_zero.1 h3).resolve_right (Complex.exp_ne_zero _)

theorem chat_zero_of_hS (h : hS c = 0) : ∀ N : ℕ, 0 < N → chat c N = 0 := by
  have h1 : ∀ N : ℕ, ∑ d ∈ N.divisors, (d : ℂ) * chat c d = 0 := by
    intro N
    have h2 : ∑ k ∈ N.divisors, ((N / k : ℕ) : ℂ) * chat c (N / k) = 0 := by
      have h3 := coeff_dS (hF c) N
      have h4 : dS (hF c) = 0 := h
      rw [h4, map_zero] at h3
      exact h3.symm
    rwa [Nat.sum_div_divisors N (fun d : ℕ => (d : ℂ) * chat c d)] at h2
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have h3 := h1 N
    have hz : ∑ d ∈ N.properDivisors, (d : ℂ) * chat c d = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      obtain ⟨hdN, hlt⟩ := Nat.mem_properDivisors.1 hd
      rw [ih d hlt (Nat.pos_of_dvd_of_pos hdN hN), mul_zero]
    rw [← Nat.insert_self_properDivisors hN.ne', Finset.sum_insert Nat.self_notMem_properDivisors,
      hz, add_zero] at h3
    exact (mul_eq_zero.1 h3).resolve_left (Nat.cast_ne_zero.2 hN.ne')

theorem hS_ne (hc0 : c ≠ 0) : hS c ≠ 0 := by
  intro h
  have hz := chat_zero_of_hS c h
  exact hc0 (c_zero_of_chat c hz)

theorem Hf_ne (hc0 : c ≠ 0) : ∃ Y ∈ ball (0 : ℂ) 1, Hf c Y ≠ 0 := by
  by_contra h
  push Not at h
  refine hS_ne c hc0 (eq_zero_of_ev (pb_hS c) fun q hq => ?_)
  have h1 : ((m : ℂ) ^ 2)⁻¹ * ev q (hS c) = 0 := h q (mem_ball_zero_iff.2 hq)
  exact (mul_eq_zero.1 h1).resolve_left
    (inv_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.2 (NeZero.ne m))))

/-! ### The values of `g` and `H` as double sums -/

theorem ev_gS {q : ℂ} (hq : ‖q‖ < 1) : ev q (gS c) = ∑' p : ℕ × ℕ, dT (gF c) q p :=
  ev_dS (sum_norm_nonneg c) (gF_le c) hq

theorem ev_hS {q : ℂ} (hq : ‖q‖ < 1) : ev q (hS c) = ∑' p : ℕ × ℕ, dT (hF c) q p :=
  ev_dS (sum_norm_nonneg c) (hF_le c) hq

theorem gT_summable {q : ℂ} (hq : ‖q‖ < 1) : Summable fun p : ℕ × ℕ => dT (gF c) q p :=
  dT_summable (gF_le c) hq

theorem hT_summable {q : ℂ} (hq : ‖q‖ < 1) : Summable fun p : ℕ × ℕ => dT (hF c) q p :=
  dT_summable (hF_le c) hq

end GH

end

end HT.R.PW

#print axioms HT.R.PW.ev_dS
#print axioms HT.R.PW.Hf_ne
