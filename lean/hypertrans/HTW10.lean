import HTW7

/-!
# HTW10: the terms on a radius through a root of unity; positivity

`TR κ j k x = ∑ₙ tcN κ j k n · xⁿ` (`0 ≤ x < 1`) is the `j`-th derivative of `x^k/(1-x^k)^(κ+1)`: a power series
with coefficients in `ℕ`.  Used instead of the explicit polar parts of the hand write-up (Lemmas 4.2, 4.3):
* `twist`: if `ζ^k = 1` then `ζ^j · (j-th derivative of the k-th term at xζ) = TR κ j k x`;
* `TR_le_of_dvd`: `TR κ j k x ≤ TR κ j N x` if `N ∣ k` (sub-series with smaller coefficients);
* `TR_le_add`: `TR j x ≤ TR j x₀ + (x - x₀) · TR (j+1) x` for `x₀ ≤ x`;
* `TR_unbounded`, `continuousOn_TR`, `TR_zero_arg`;
* `polar_bounds`: for `‖a‖^N ≤ 1/3`, `∑_{N ∣ k} aᵏ T k` has modulus between `(1/2)‖a‖^N T N` and `(3/2)‖a‖^N T N`.
-/

namespace HT.W

open PowerSeries Filter Topology

noncomputable section

/-- The coefficients of the `j`-th derivative of `tser κ k`, as natural numbers. -/
def tcN (κ j k n : ℕ) : ℕ :=
  (if k ∣ n + j ∧ n + j ≠ 0 then wt κ ((n + j) / k) else 0) * (n + j).descFactorial j

theorem coeff_eq_tcN (κ j k n : ℕ) :
    coeff n ((PowerSeries.derivative ℂ)^[j] (tser κ k)) = ((tcN κ j k n : ℕ) : ℂ) := by
  rw [coeff_iterate_deriv, coeff_tser, tcN]
  split_ifs <;> simp

/-- `(d/dx)^j [x^k/(1-x^k)^(κ+1)]` for real `0 ≤ x < 1`, as a series with nonnegative terms. -/
def TR (κ j k : ℕ) (x : ℝ) : ℝ := ∑' n, (tcN κ j k n : ℝ) * x ^ n

theorem summable_TR (κ j k : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    Summable fun n => (tcN κ j k n : ℝ) * x ^ n := by
  have hq : ‖(x : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
  refine (((PB_tser κ k).iterate j).summable_norm hq).congr fun n => ?_
  rw [coeff_eq_tcN, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg h0]

theorem ofReal_TR (κ j k : ℕ) (x : ℝ) :
    ((TR κ j k x : ℝ) : ℂ) = ev (x : ℂ) ((PowerSeries.derivative ℂ)^[j] (tser κ k)) := by
  unfold TR ev
  rw [Complex.ofReal_tsum]
  exact tsum_congr fun n => by rw [coeff_eq_tcN]; push_cast; ring

theorem TR_nonneg (κ j k : ℕ) {x : ℝ} (h0 : 0 ≤ x) : 0 ≤ TR κ j k x :=
  tsum_nonneg fun n => by positivity

theorem tcN_le_of_dvd (κ j : ℕ) {N k : ℕ} (h : N ∣ k) (n : ℕ) : tcN κ j k n ≤ tcN κ j N n := by
  unfold tcN
  refine Nat.mul_le_mul_right _ ?_
  by_cases hk : k ∣ n + j ∧ n + j ≠ 0
  · have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hk.1 (Nat.pos_of_ne_zero hk.2)
    have hNpos : 0 < N := Nat.pos_of_dvd_of_pos h hkpos
    rw [if_pos hk, if_pos ⟨h.trans hk.1, hk.2⟩]
    exact wt_mono κ (Nat.div_le_div_left (Nat.le_of_dvd hkpos h) hNpos)
  · rw [if_neg hk]
    exact Nat.zero_le _

theorem TR_le_of_dvd (κ j : ℕ) {N k : ℕ} (h : N ∣ k) {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    TR κ j k x ≤ TR κ j N x := by
  refine (summable_TR κ j k h0 h1).tsum_le_tsum (fun n => ?_) (summable_TR κ j N h0 h1)
  have : (tcN κ j k n : ℝ) ≤ tcN κ j N n := by exact_mod_cast tcN_le_of_dvd κ j h n
  exact mul_le_mul_of_nonneg_right this (by positivity)

theorem TR_mono (κ j k : ℕ) {x y : ℝ} (h0 : 0 ≤ x) (hxy : x ≤ y) (h1 : y < 1) :
    TR κ j k x ≤ TR κ j k y := by
  refine (summable_TR κ j k h0 (hxy.trans_lt h1)).tsum_le_tsum (fun n => ?_)
    (summable_TR κ j k (h0.trans hxy) h1)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hxy n) (by positivity)

theorem twist (κ j : ℕ) {k : ℕ} {ζ : ℂ} (hζ : ζ ^ k = 1) (x : ℝ) :
    ζ ^ j * ev ((x : ℂ) * ζ) ((PowerSeries.derivative ℂ)^[j] (tser κ k)) = ((TR κ j k x : ℝ) : ℂ) := by
  rw [ofReal_TR]
  unfold ev
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [coeff_eq_tcN]
  by_cases h : k ∣ n + j
  · obtain ⟨m, hm⟩ := h
    have h1 : ζ ^ j * ζ ^ n = 1 := by rw [← pow_add, add_comm, hm, pow_mul, hζ, one_pow]
    calc ζ ^ j * (((tcN κ j k n : ℕ) : ℂ) * ((x : ℂ) * ζ) ^ n)
        = ((tcN κ j k n : ℕ) : ℂ) * (x : ℂ) ^ n * (ζ ^ j * ζ ^ n) := by rw [mul_pow]; ring
      _ = ((tcN κ j k n : ℕ) : ℂ) * (x : ℂ) ^ n := by rw [h1, mul_one]
  · have : tcN κ j k n = 0 := by
      unfold tcN
      rw [if_neg (fun hh => h hh.1), zero_mul]
    rw [this]
    simp

theorem tcN_succ (κ j k m : ℕ) : tcN κ (j + 1) k m = (m + 1) * tcN κ j k (m + 1) := by
  unfold tcN
  have e : m + (j + 1) = m + 1 + j := by omega
  rw [e, Nat.descFactorial_succ]
  have e2 : m + 1 + j - j = m + 1 := by omega
  rw [e2]
  ring

theorem pow_succ_sub_le {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) (m : ℕ) :
    x ^ (m + 1) - y ^ (m + 1) ≤ (m + 1) * (x - y) * x ^ m := by
  have hx : 0 ≤ x := hy.trans hxy
  induction m with
  | zero => simp
  | succ m ih =>
    have e : x ^ (m + 1 + 1) - y ^ (m + 1 + 1) = x * (x ^ (m + 1) - y ^ (m + 1)) + (x - y) * y ^ (m + 1) := by
      ring
    have h1 : x * (x ^ (m + 1) - y ^ (m + 1)) ≤ x * ((m + 1) * (x - y) * x ^ m) :=
      mul_le_mul_of_nonneg_left ih hx
    have h2 : (x - y) * y ^ (m + 1) ≤ (x - y) * x ^ (m + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hxy _) (by linarith)
    rw [e]
    push_cast
    have e3 : x * ((m + 1) * (x - y) * x ^ m) + (x - y) * x ^ (m + 1) =
        ((m : ℝ) + 1 + 1) * (x - y) * x ^ (m + 1) := by ring
    linarith

theorem TR_le_add (κ j k : ℕ) {x0 x : ℝ} (h0 : 0 ≤ x0) (hx : x0 ≤ x) (h1 : x < 1) :
    TR κ j k x ≤ TR κ j k x0 + (x - x0) * TR κ (j + 1) k x := by
  have hx0 : 0 ≤ x := h0.trans hx
  have s1 := summable_TR κ j k hx0 h1
  have s0 := summable_TR κ j k h0 (hx.trans_lt h1)
  have s2 := summable_TR κ (j + 1) k hx0 h1
  have hsub : TR κ j k x - TR κ j k x0 = ∑' n, (tcN κ j k n : ℝ) * (x ^ n - x0 ^ n) := by
    unfold TR
    rw [← s1.tsum_sub s0]
    exact tsum_congr fun n => by ring
  have ssub : Summable fun n => (tcN κ j k n : ℝ) * (x ^ n - x0 ^ n) :=
    (s1.sub s0).congr fun n => by ring
  have hshift : ∑' n, (tcN κ j k n : ℝ) * (x ^ n - x0 ^ n) =
      ∑' m, (tcN κ j k (m + 1) : ℝ) * (x ^ (m + 1) - x0 ^ (m + 1)) := by
    rw [ssub.tsum_eq_zero_add]
    simp
  have hle : ∑' m, (tcN κ j k (m + 1) : ℝ) * (x ^ (m + 1) - x0 ^ (m + 1)) ≤
      ∑' m, (x - x0) * ((tcN κ (j + 1) k m : ℝ) * x ^ m) := by
    refine ((summable_nat_add_iff 1).2 ssub).tsum_le_tsum (fun m => ?_) (s2.mul_left _)
    rw [tcN_succ]
    push_cast
    have := pow_succ_sub_le h0 hx m
    have hc : (0 : ℝ) ≤ tcN κ j k (m + 1) := Nat.cast_nonneg _
    calc (tcN κ j k (m + 1) : ℝ) * (x ^ (m + 1) - x0 ^ (m + 1))
        ≤ (tcN κ j k (m + 1) : ℝ) * ((m + 1) * (x - x0) * x ^ m) := mul_le_mul_of_nonneg_left this hc
      _ = (x - x0) * (((m : ℝ) + 1) * (tcN κ j k (m + 1) : ℝ) * x ^ m) := by ring
  rw [tsum_mul_left] at hle
  have : TR κ (j + 1) k x = ∑' m, (tcN κ (j + 1) k m : ℝ) * x ^ m := rfl
  rw [← this] at hle
  linarith

theorem continuousOn_TR (κ j k : ℕ) : ContinuousOn (TR κ j k) (Set.Ico 0 1) := by
  have h1 : ContinuousOn (fun x : ℝ => (ev (x : ℂ) ((PowerSeries.derivative ℂ)^[j] (tser κ k))).re)
      (Set.Ico 0 1) := by
    refine Complex.continuous_re.comp_continuousOn
      ((differentiableOn_ev ((PB_tser κ k).iterate j)).continuousOn.comp
        Complex.continuous_ofReal.continuousOn fun x hx => ?_)
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2
  refine h1.congr fun x _ => ?_
  show TR κ j k x = _
  rw [← ofReal_TR, Complex.ofReal_re]

theorem TR_zero_arg (κ : ℕ) {j k : ℕ} (h : j < k) : TR κ j k 0 = 0 := by
  unfold TR
  rw [tsum_eq_single 0 (fun n hn => by simp [hn])]
  have : tcN κ j k 0 = 0 := by
    unfold tcN
    rw [if_neg, zero_mul]
    rintro ⟨h1, h2⟩
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero h2) h1
    omega
  simp [this]

theorem TR_unbounded (κ : ℕ) {j k : ℕ} (hk : j < k) (M : ℝ) :
    ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ M < TR κ j k x := by
  obtain ⟨L, hL⟩ := exists_nat_gt (2 * |M| + 1)
  have hM := abs_nonneg M
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hLn : 1 ≤ L := by exact_mod_cast hL1
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hkL : (1 : ℝ) ≤ (k : ℝ) * L := by nlinarith
  set x : ℝ := 1 - 1 / (2 * ((k : ℝ) * L)) with hx
  have hy : 0 < 1 / (2 * ((k : ℝ) * L)) := by positivity
  have hy2 : 1 / (2 * ((k : ℝ) * L)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hx0 : 0 ≤ x := by rw [hx]; linarith
  have hx1 : x < 1 := by rw [hx]; linarith
  have hpow : 1 / 2 ≤ x ^ (k * L) := by
    have h := one_add_mul_le_pow (a := -(1 / (2 * ((k : ℝ) * L)))) (by linarith) (k * L)
    have e : 1 + ((k * L : ℕ) : ℝ) * -(1 / (2 * ((k : ℝ) * L))) = 1 / 2 := by
      push_cast
      field_simp
      ring
    rw [e] at h
    have e2 : 1 + -(1 / (2 * ((k : ℝ) * L))) = x := by rw [hx]; ring
    rwa [e2] at h
  have hsum := summable_TR κ j k hx0 hx1
  have hinj : ∀ l ∈ Finset.range L, ∀ l' ∈ Finset.range L,
      k * (l + 1) - j = k * (l' + 1) - j → l = l' := by
    intro l _ l' _ h
    have h1 : j ≤ k * (l + 1) := by nlinarith
    have h2 : j ≤ k * (l' + 1) := by nlinarith
    have h3 : k * (l + 1) = k * (l' + 1) := by omega
    have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) h3
    omega
  have h1 : ∑ l ∈ Finset.range L, (tcN κ j k (k * (l + 1) - j) : ℝ) * x ^ (k * (l + 1) - j) ≤
      TR κ j k x := by
    have e := Finset.sum_image (f := fun n => (tcN κ j k n : ℝ) * x ^ n) hinj
    rw [← e]
    exact hsum.sum_le_tsum _ fun i _ => by positivity
  have h2 : ∀ l ∈ Finset.range L, 1 / 2 ≤ (tcN κ j k (k * (l + 1) - j) : ℝ) * x ^ (k * (l + 1) - j) := by
    intro l hl
    have hl' : l + 1 ≤ L := by simpa using hl
    have hj : j ≤ k * (l + 1) := by nlinarith
    have hc : 1 ≤ tcN κ j k (k * (l + 1) - j) := by
      unfold tcN
      rw [Nat.sub_add_cancel hj, if_pos ⟨Dvd.intro _ rfl, Nat.mul_ne_zero (by omega) (by omega)⟩]
      have hd : 1 ≤ (k * (l + 1)).descFactorial j :=
        Nat.pos_of_ne_zero fun h0 => by
          rw [Nat.descFactorial_eq_zero_iff_lt] at h0
          omega
      exact Nat.mul_le_mul (wt_pos κ _) hd
    have hc' : (1 : ℝ) ≤ tcN κ j k (k * (l + 1) - j) := by exact_mod_cast hc
    have he : k * (l + 1) - j ≤ k * L := (Nat.sub_le _ _).trans (Nat.mul_le_mul_left k hl')
    have hp : x ^ (k * L) ≤ x ^ (k * (l + 1) - j) := pow_le_pow_of_le_one hx0 hx1.le he
    have hp0 : 0 ≤ x ^ (k * (l + 1) - j) := by positivity
    nlinarith
  have h3 := Finset.sum_le_sum h2
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
  refine ⟨x, hx0, hx1, ?_⟩
  have := le_abs_self M
  linarith

theorem polar_bounds {N : ℕ} (hN : 1 ≤ N) {a : ℂ} (haN : ‖a‖ ^ N ≤ 1 / 3) {T : ℕ → ℝ}
    (hT0 : ∀ k, 0 ≤ T k) (hT : ∀ k, N ∣ k → T k ≤ T N) (hT00 : T 0 = 0) :
    Summable (fun k => if N ∣ k then a ^ k * (T k : ℂ) else 0) ∧
    ‖∑' k, (if N ∣ k then a ^ k * (T k : ℂ) else 0)‖ ≤ 3 / 2 * ‖a‖ ^ N * T N ∧
    1 / 2 * ‖a‖ ^ N * T N ≤ ‖∑' k, (if N ∣ k then a ^ k * (T k : ℂ) else 0)‖ := by
  classical
  set r : ℝ := ‖a‖ ^ N with hr
  have hr0 : 0 ≤ r := by positivity
  set u : ℕ → ℂ := fun k => if N ∣ k then a ^ k * (T k : ℂ) else 0 with hu
  set v : ℕ → ℝ := fun k => if N ∣ k ∧ k ≠ 0 then ‖a‖ ^ k else 0 with hv
  have hinj : Function.Injective fun m : ℕ => N * (m + 1) := fun m m' h => by
    have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < N) h
    omega
  have hvsum : HasSum v (r * (1 - r)⁻¹) := by
    have h1 : HasSum (fun m : ℕ => r * r ^ m) (r * (1 - r)⁻¹) :=
      (hasSum_geometric_of_lt_one hr0 (by linarith)).mul_left r
    have e : (v ∘ fun m : ℕ => N * (m + 1)) = fun m : ℕ => r * r ^ m := by
      funext m
      simp only [Function.comp, hv]
      rw [if_pos ⟨Dvd.intro _ rfl, Nat.mul_ne_zero (by omega) (by omega)⟩, hr, pow_mul, pow_succ]
      ring
    refine (hinj.hasSum_iff ?_).1 (e ▸ h1)
    intro k hk
    simp only [hv]
    rw [if_neg]
    rintro ⟨⟨c, rfl⟩, h0⟩
    have hc : c ≠ 0 := by rintro rfl; simp at h0
    exact hk ⟨c - 1, by show N * (c - 1 + 1) = N * c; rw [Nat.sub_add_cancel (by omega)]⟩
  have hTN : 0 ≤ T N := hT0 N
  have hle : ∀ k, ‖u k‖ ≤ v k * T N := by
    intro k
    simp only [hu, hv]
    by_cases hk : N ∣ k
    · rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp [hT00]
      · rw [if_pos hk, if_pos ⟨hk, by omega⟩, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hT0 k)]
        exact mul_le_mul_of_nonneg_left (hT k hk) (by positivity)
    · rw [if_neg hk, if_neg (fun h => hk h.1), norm_zero, zero_mul]
  have hun : Summable fun k => ‖u k‖ :=
    (hvsum.summable.mul_right (T N)).of_nonneg_of_le (fun _ => norm_nonneg _) hle
  have hus : Summable u := hun.of_norm
  have hS : ∑' k, ‖u k‖ ≤ r * (1 - r)⁻¹ * T N := by
    rw [← hvsum.tsum_eq, ← tsum_mul_right]
    exact hun.tsum_le_tsum hle (hvsum.summable.mul_right (T N))
  have hr1 : r * (1 - r)⁻¹ ≤ 3 / 2 * r := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    nlinarith
  have hS2 : ∑' k, ‖u k‖ ≤ 3 / 2 * r * T N := hS.trans (mul_le_mul_of_nonneg_right hr1 hTN)
  have huN : ‖u N‖ = r * T N := by
    simp only [hu]
    rw [if_pos (dvd_refl N), norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hTN]
  refine ⟨hus, (norm_tsum_le_tsum_norm hun).trans hS2, ?_⟩
  have h1 := hus.tsum_eq_add_tsum_ite N
  have h2 := hun.tsum_eq_add_tsum_ite N
  have h3 : ‖∑' k, ite (k = N) 0 (u k)‖ ≤ ∑' k, ite (k = N) 0 ‖u k‖ := by
    have hsm : Summable fun k => ‖ite (k = N) 0 (u k)‖ := by
      refine hun.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
      split_ifs
      · rw [norm_zero]; exact norm_nonneg _
      · exact le_rfl
    refine (norm_tsum_le_tsum_norm hsm).trans (le_of_eq (tsum_congr fun k => ?_))
    split_ifs <;> simp
  have h4 : ‖u N‖ ≤ ‖∑' k, u k‖ + ‖∑' k, ite (k = N) 0 (u k)‖ := by
    have e : u N = (∑' k, u k) - ∑' k, ite (k = N) 0 (u k) := by rw [h1]; ring
    rw [e]
    exact norm_sub_le _ _
  rw [huN] at h4 h2
  nlinarith

end

end HT.W

#print axioms HT.W.polar_bounds
#print axioms HT.W.TR_unbounded
#print axioms HT.W.TR_le_add
#print axioms HT.W.twist
