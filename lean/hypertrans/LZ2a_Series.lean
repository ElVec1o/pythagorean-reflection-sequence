import LZ1_Primitive
import HTR8

/-!
# LZ2a: values of `G(q^d)` and the function `H_m Y = ∑_{e d = m} μ(e) G(Y^e)`
-/

namespace HT.R.LZ

open Complex Filter Topology Metric HT.W HT.R Set

noncomputable section

/-! ### Values of `G(q^d)` -/

theorem pb_exG (d : ℕ) : PB (exG d) := ⟨1, 1, fun n => by
  rw [coeff_exG, one_mul, pow_one]
  split_ifs
  · rw [Complex.norm_natCast]
    have h : (n / d).divisors.card ≤ n := (Nat.card_divisors_le_self _).trans (Nat.div_le_self n d)
    have h' : (((n / d).divisors.card : ℕ) : ℝ) ≤ n := by exact_mod_cast h
    linarith
  · rw [norm_zero]; positivity⟩

theorem ev_exG {d : ℕ} (hd : 0 < d) (q : ℂ) : ev q (exG d) = ev (q ^ d) divSeries := by
  have hinj : Function.Injective fun n : ℕ => d * n := fun a b h => Nat.eq_of_mul_eq_mul_left hd h
  unfold ev
  rw [← hinj.tsum_eq (f := fun n => PowerSeries.coeff n (exG d) * q ^ n)]
  · refine tsum_congr fun n => ?_
    rw [coeff_exG, if_pos (dvd_mul_right d n), Nat.mul_div_cancel_left n hd, coeff_divSeries, pow_mul]
  · intro n hn
    by_contra h
    refine hn ?_
    have : ¬ d ∣ n := fun ⟨c, hc⟩ => h ⟨c, hc.symm⟩
    simp only []
    rw [coeff_exG, if_neg this, zero_mul]

theorem pb_ev_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (d : ι → ℕ) (hd : ∀ i ∈ s, 0 < d i) :
    PB (∑ i ∈ s, PowerSeries.C (c i) * exG (d i)) ∧ ∀ q : ℂ, ‖q‖ < 1 →
      ev q (∑ i ∈ s, PowerSeries.C (c i) * exG (d i)) = ∑ i ∈ s, c i * ev (q ^ d i) divSeries := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, fun q _ => by simp [ev]⟩
    have := PB.coe 0
    simpa using this
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => hd i (Finset.mem_insert_of_mem hi)
    have hda := hd a (Finset.mem_insert_self a s)
    have hC : PB (PowerSeries.C (c a)) := by
      have := PB.coe (Polynomial.C (c a))
      rwa [Polynomial.coe_C] at this
    have ha' := hC.mul (pb_exG (d a))
    refine ⟨by rw [Finset.sum_insert ha]; exact ha'.add h1, fun q hq => ?_⟩
    have hCe : ev q (PowerSeries.C (c a)) = c a := by
      have := ev_coe (Polynomial.C (c a)) q
      rwa [Polynomial.coe_C, Polynomial.eval_C] at this
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ev_add ha' h1 hq, h2 q hq,
      ev_mul hC (pb_exG (d a)) hq, hCe, ev_exG hda]

theorem fst_pos {m : ℕ} {x : ℕ × ℕ} (hx : x ∈ m.divisorsAntidiagonal) : 0 < x.1 :=
  Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hx)

theorem pb_fS (m : ℕ) : PB (fS m) := (pb_ev_sum _ _ _ fun _ hx => snd_pos hx).1

/-! ### The function `H_m` -/

/-- `∑_{e d = m} μ(e) G(Y^e)` as a power series. -/
def Hs (m : ℕ) : PowerSeries ℂ :=
  ∑ x ∈ m.divisorsAntidiagonal, PowerSeries.C (ArithmeticFunction.moebius x.1 : ℂ) * exG x.1

theorem pb_Hs (m : ℕ) : PB (Hs m) := (pb_ev_sum _ _ _ fun _ hx => fst_pos hx).1

theorem coeff_one_Hs {m : ℕ} (hm : 0 < m) : PowerSeries.coeff 1 (Hs m) = 1 := by
  rw [Hs, map_sum, Finset.sum_eq_single (1, m)]
  · rw [PowerSeries.coeff_C_mul, coeff_exG]
    simp
  · intro x hx hne
    have : ¬ x.1 ∣ 1 := by
      intro h
      have h1 : x.1 = 1 := Nat.dvd_one.1 h
      have h2 := (Nat.mem_divisorsAntidiagonal.1 hx).1
      rw [h1, one_mul] at h2
      exact hne (Prod.ext h1 h2)
    rw [PowerSeries.coeff_C_mul, coeff_exG, if_neg this, mul_zero]
  · intro h
    exact absurd (Nat.mem_divisorsAntidiagonal.2 ⟨one_mul m, hm.ne'⟩) h

/-- `H_m`. -/
def Hm (m : ℕ) : ℂ → ℂ := fun Y => ev Y (Hs m)

theorem Hm_analytic (m : ℕ) : AnalyticOnNhd ℂ (Hm m) (ball 0 1) :=
  (differentiableOn_ev (pb_Hs m)).analyticOnNhd isOpen_ball

theorem Hm_zero (m : ℕ) : Hm m 0 = 0 := by
  rw [Hm, ev_zero_arg, Hs, map_sum]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [PowerSeries.coeff_C_mul, coeff_exG]
  simp

theorem Hm_ne {m : ℕ} (hm : 0 < m) : ∃ Y ∈ ball (0 : ℂ) 1, Hm m Y ≠ 0 := by
  by_contra h
  push Not at h
  have h0 := eq_zero_of_ev (pb_Hs m) fun q hq => h q (mem_ball_zero_iff.2 hq)
  have h1 := coeff_one_Hs hm
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

end

end HT.R.LZ

#print axioms HT.R.LZ.pb_ev_sum
#print axioms HT.R.LZ.Hm_ne
