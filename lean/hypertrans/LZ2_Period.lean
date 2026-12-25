import LZ2a_Series
import LZ2b_Nm
import ZP9z_Final

/-!
# LZ2: `∑_{e d = m} μ(e) d G(q^d)` is differentially transcendental

Theorem A (`HTR7b`) with `κ = 1`, cusp width `m`, `N_m τ = ∑_{e d = m} μ(e) d Nexp (d τ)`,
`H_m Y = ∑_{e d = m} μ(e) G(Y^e)` and `Np_m τ = conj (N_m (-conj τ))`.  The period relation is the one of
`G = divSeries` (ZP6e, ZP9) at `d τ`; no new analysis is used.
-/

namespace HT.R.LZ

open Complex Filter Topology Metric HT.W HT.R HT.R.ZP8 Set ComplexConjugate

noncomputable section

/-! ### The period relation -/

/-- The period relation of `∑ d(n) qⁿ` with the explicit `Nexp`. -/
theorem per_div {τ : ℂ} (hτ : 0 < τ.im) :
    ev (eT τ) divSeries = Nexp τ + τ⁻¹ * ev (eT (-1 / τ)) divSeries :=
  HT.R.ZP9.period_of_interval one_pos one_lt_two
    (fun _ hy _ => HT.R.ZP6.period_imag (one_pos.trans hy)) τ hτ

theorem eT_pow (τ : ℂ) (d : ℕ) : eT τ ^ d = eT ((d : ℂ) * τ) := by
  unfold eT
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

theorem natMul_im {d : ℕ} (hd : 0 < d) {τ : ℂ} (hτ : 0 < τ.im) : 0 < ((d : ℂ) * τ).im := by
  rw [← Complex.ofReal_natCast, Complex.im_ofReal_mul]
  exact mul_pos (by exact_mod_cast hd) hτ

theorem ev_fS (m : ℕ) {τ : ℂ} (hτ : 0 < τ.im) :
    ev (eT τ) (fS m) = ∑ x ∈ m.divisorsAntidiagonal,
      (ArithmeticFunction.moebius x.1 : ℂ) * (x.2 : ℂ) * ev (eT ((x.2 : ℂ) * τ)) divSeries := by
  rw [fS, (pb_ev_sum _ _ _ fun _ hx => snd_pos hx).2 _ (norm_eT_lt_one hτ)]
  exact Finset.sum_congr rfl fun x _ => by rw [eT_pow]

theorem slash_Hm (m : ℕ) {τ : ℂ} (hτ : 0 < τ.im) :
    slash 1 m (Hm m) τ = ∑ x ∈ m.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℂ) * (x.2 : ℂ) *
      (((x.2 : ℂ) * τ)⁻¹ * ev (eT (-1 / ((x.2 : ℂ) * τ))) divSeries) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [slash, Hm, Hs, ev]
  have h0 : τ ≠ 0 := fun e => by simp [e] at hτ
  have hY : 0 < (-1 / ((m : ℂ) * τ)).im := HT.R.ZP9.inv_mem_UH (natMul_im hm hτ)
  have e1 : slash 1 m (Hm m) τ = τ⁻¹ * ev (eT (-1 / ((m : ℂ) * τ))) (Hs m) := by simp [slash, Hm]
  rw [e1, Hs, (pb_ev_sum _ _ _ fun _ hx => fst_pos hx).2 _ (norm_eT_lt_one hY), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h1 : (x.1 : ℂ) ≠ 0 := by exact_mod_cast (fst_pos hx).ne'
  have h2 : (x.2 : ℂ) ≠ 0 := by exact_mod_cast (snd_pos hx).ne'
  have hxm : (m : ℂ) = (x.1 : ℂ) * (x.2 : ℂ) := by
    exact_mod_cast (Nat.mem_divisorsAntidiagonal.1 hx).1.symm
  have e2 : (x.1 : ℂ) * (-1 / ((m : ℂ) * τ)) = -1 / ((x.2 : ℂ) * τ) := by
    rw [hxm]; field_simp
  rw [eT_pow, e2]
  field_simp

theorem per_Nm (m : ℕ) {τ : ℂ} (hτ : 0 < τ.im) :
    ev (eT τ) (fS m) = Nm m τ + slash 1 m (Hm m) τ := by
  rw [ev_fS m hτ, slash_Hm m hτ, Nm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [per_div (natMul_im (snd_pos hx) hτ)]
  ring

theorem per_Np (m : ℕ) {τ : ℂ} (hτ : 0 < τ.im) :
    conj (Nm m (-conj τ)) = ev (eT τ) (fS m) + slash 1 m (Hm m) τ := by
  rw [ev_fS m hτ, slash_Hm m hτ, Nm, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  have e : (x.2 : ℂ) * -conj τ = -conj ((x.2 : ℂ) * τ) := by
    rw [map_mul, Complex.conj_natCast]; ring
  rw [map_mul, map_mul, Complex.conj_natCast, map_intCast, e,
    refl_eq (fun _ h => per_div h) (natMul_im (snd_pos hx) hτ)]
  ring

/-- **LZ2.**  `∑_{e d = m} μ(e) d G(q^d)` satisfies no algebraic differential equation, `m ≥ 1`. -/
theorem fS_hyperT {m : ℕ} (hm : 1 ≤ m) : HyperT (fS m) := by
  obtain ⟨C, hC, hb⟩ := Nm_sector m
  exact theoremA (pb_fS m) le_rfl hm (Hm_analytic m) (Hm_zero m) (Hm_ne hm) (Nm_diff m)
    (bounds_of_sector (Nm_diff m) hC hb) (refl_diff (Nm_diff m))
    (fun _ hτ => per_Nm m hτ) (fun _ hτ => per_Np m hτ)

end

end HT.R.LZ

#print axioms HT.R.LZ.fS_hyperT
