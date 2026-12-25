import PW1_Abel
import ZP8c
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# PW2: the double sum over the cone `k, n ≥ 1`

`Tk c τ (k,n) = C(k+1) [((k+1)τ+n+1)⁻² - ((k+2)τ+n+1)⁻²]` and `Sfun c τ = ∑ Tk c τ p`.
With `mfun τ = kfun τ ² min(1,‖τ‖)`:
* `cone_nat`: `mfun τ · max(a,b) ≤ ‖a τ + b‖` on the slit plane, for naturals `a`, `b > 0`;
* `Tk_le`: `‖Tk c τ (k,n)‖ ≤ 2 B ‖τ‖ / mfun τ ³ · (k+1)^{-3/2} (n+1)^{-3/2}`;
* `Tk_summable`, `Sfun_diff`: absolute convergence and holomorphy on the slit plane;
* `Sfun_sector`: `‖Sfun c w‖ ≤ C/‖w‖²` for `Re w ≥ -‖w‖/2`, `0 < ‖w‖ ≤ 2`.
-/

namespace HT.R.PW

open Complex Filter Topology HT.R.ZP8

noncomputable section

/-! ### The lower bound on the cone -/

theorem cone_lower {τ : ℂ} (hτ : τ ∈ slitPlane) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    kfun τ ^ 2 * b ≤ ‖(a : ℂ) * τ + (b : ℂ)‖ ∧ kfun τ ^ 2 * (‖τ‖ * a) ≤ ‖(a : ℂ) * τ + (b : ℂ)‖ := by
  set s : ℝ := Real.sqrt (a / b) with hs
  have hsr : s ^ 2 = a / b := Real.sq_sqrt (div_nonneg ha hb.le)
  have hbc : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
  have hsc : (b : ℂ) * (s : ℂ) ^ 2 = (a : ℂ) := by
    rw [← Complex.ofReal_pow, hsr, ← Complex.ofReal_mul, mul_div_cancel₀ a hb.ne']
  have e : (a : ℂ) * τ + (b : ℂ) = (b : ℂ) * (1 + τ * (s : ℂ) ^ 2) := by
    linear_combination (-τ) * hsc
  have hn : ‖(a : ℂ) * τ + (b : ℂ)‖ = b * ‖1 + τ * (s : ℂ) ^ 2‖ := by
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb]
  have h1 : kfun τ ^ 2 ≤ ‖1 + τ * (s : ℂ) ^ 2‖ := one_add_ge1 hτ s
  have h2 : kfun τ ^ 2 * (‖τ‖ * s ^ 2) ≤ ‖1 + τ * (s : ℂ) ^ 2‖ := one_add_ge2 hτ s
  have hba : b * s ^ 2 = a := by rw [hsr, mul_div_cancel₀ a hb.ne']
  rw [hn]
  constructor
  · calc kfun τ ^ 2 * b = b * kfun τ ^ 2 := mul_comm _ _
      _ ≤ b * ‖1 + τ * (s : ℂ) ^ 2‖ := mul_le_mul_of_nonneg_left h1 hb.le
  · calc kfun τ ^ 2 * (‖τ‖ * a) = b * (kfun τ ^ 2 * (‖τ‖ * s ^ 2)) := by rw [← hba]; ring
      _ ≤ b * ‖1 + τ * (s : ℂ) ^ 2‖ := mul_le_mul_of_nonneg_left h2 hb.le

/-- The constant of the cone bound. -/
def mfun (τ : ℂ) : ℝ := kfun τ ^ 2 * min 1 ‖τ‖

theorem mfun_pos {τ : ℂ} (hτ : τ ∈ slitPlane) : 0 < mfun τ :=
  mul_pos (pow_pos (kfun_pos hτ) 2) (lt_min one_pos (norm_pos_iff.2 (slitPlane_ne_zero hτ)))

theorem cone_max {τ : ℂ} (hτ : τ ∈ slitPlane) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    mfun τ * max a b ≤ ‖(a : ℂ) * τ + (b : ℂ)‖ := by
  obtain ⟨h1, h2⟩ := cone_lower hτ ha hb
  have hk : 0 ≤ kfun τ ^ 2 := sq_nonneg _
  unfold mfun
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    refine le_trans ?_ h1
    refine mul_le_mul_of_nonneg_right ?_ hb.le
    exact mul_le_of_le_one_right hk (min_le_left _ _)
  · rw [max_eq_left h, mul_assoc]
    refine le_trans ?_ h2
    refine mul_le_mul_of_nonneg_left ?_ hk
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) ha

theorem cone_nat {τ : ℂ} (hτ : τ ∈ slitPlane) (a : ℕ) {b : ℕ} (hb : 0 < b) :
    mfun τ * max (a : ℝ) (b : ℝ) ≤ ‖(a : ℂ) * τ + (b : ℂ)‖ := by
  have h := cone_max hτ (a := (a : ℝ)) (b := (b : ℝ)) (Nat.cast_nonneg a) (Nat.cast_pos.2 hb)
  rwa [Complex.ofReal_natCast, Complex.ofReal_natCast] at h

theorem cone_ne {τ : ℂ} (hτ : τ ∈ slitPlane) (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a : ℂ) * τ + (b : ℂ) ≠ 0 := by
  have h := cone_nat hτ a hb
  have hb' : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.2 hb
  have h0 : 0 < mfun τ * max (a : ℝ) (b : ℝ) :=
    mul_pos (mfun_pos hτ) (lt_of_lt_of_le hb' (le_max_right _ _))
  exact norm_pos_iff.1 (lt_of_lt_of_le h0 h)

/-! ### The difference of two inverse squares -/

theorem inv_sq_diff {u v t : ℂ} {L : ℝ} (hL : 0 < L) (hu : L ≤ ‖u‖) (hv : L ≤ ‖v‖) (h : v = u + t) :
    ‖1 / u ^ 2 - 1 / v ^ 2‖ ≤ 2 * ‖t‖ / L ^ 3 := by
  have hu0 : u ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le hL hu)
  have hv0 : v ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le hL hv)
  have ht : t = v - u := by rw [h]; ring
  have e : 1 / u ^ 2 - 1 / v ^ 2 = t * (1 / (u * v ^ 2) + 1 / (u ^ 2 * v)) := by
    rw [ht]
    field_simp <;> ring
  have h1 : 1 / (‖u‖ * ‖v‖ ^ 2) ≤ 1 / L ^ 3 := by
    refine one_div_le_one_div_of_le (pow_pos hL 3) ?_
    calc L ^ 3 = L * L ^ 2 := by ring
      _ ≤ ‖u‖ * ‖v‖ ^ 2 :=
          mul_le_mul hu (pow_le_pow_left₀ hL.le hv 2) (by positivity) (norm_nonneg _)
  have h2 : 1 / (‖u‖ ^ 2 * ‖v‖) ≤ 1 / L ^ 3 := by
    refine one_div_le_one_div_of_le (pow_pos hL 3) ?_
    calc L ^ 3 = L ^ 2 * L := by ring
      _ ≤ ‖u‖ ^ 2 * ‖v‖ :=
          mul_le_mul (pow_le_pow_left₀ hL.le hu 2) hv hL.le (by positivity)
  have n1 : ‖1 / (u * v ^ 2)‖ = 1 / (‖u‖ * ‖v‖ ^ 2) := by
    rw [norm_div, norm_one, norm_mul, norm_pow]
  have n2 : ‖1 / (u ^ 2 * v)‖ = 1 / (‖u‖ ^ 2 * ‖v‖) := by
    rw [norm_div, norm_one, norm_mul, norm_pow]
  rw [e, norm_mul]
  calc ‖t‖ * ‖1 / (u * v ^ 2) + 1 / (u ^ 2 * v)‖
      ≤ ‖t‖ * (1 / L ^ 3 + 1 / L ^ 3) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        refine (norm_add_le _ _).trans ?_
        rw [n1, n2]
        exact add_le_add h1 h2
    _ = 2 * ‖t‖ / L ^ 3 := by ring

/-! ### The terms and the sum -/

section Terms

variable {m : ℕ} [NeZero m] (c : ZMod m → ℂ)

/-- The Abel-summed term. -/
def Tk (τ : ℂ) (p : ℕ × ℕ) : ℂ :=
  cC c (p.1 + 1) * (1 / (((p.1 + 1 : ℕ) : ℂ) * τ + ((p.2 + 1 : ℕ) : ℂ)) ^ 2
    - 1 / (((p.1 + 2 : ℕ) : ℂ) * τ + ((p.2 + 1 : ℕ) : ℂ)) ^ 2)

/-- `S(τ)`: the absolutely convergent form of `∑_{n≥1} ∑_{k≥1} c(k)/(kτ+n)²`. -/
def Sfun (τ : ℂ) : ℂ := ∑' p : ℕ × ℕ, Tk c τ p

theorem Tk_le {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ K, ‖cC c K‖ ≤ B) {τ : ℂ} (hτ : τ ∈ slitPlane) (p : ℕ × ℕ) :
    ‖Tk c τ p‖ ≤ 2 * B * ‖τ‖ / mfun τ ^ 3 * (wt p.1 * wt p.2) := by
  obtain ⟨k, n⟩ := p
  have hm := mfun_pos hτ
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.2 n.succ_pos
  set M : ℝ := max ((k + 1 : ℕ) : ℝ) ((n + 1 : ℕ) : ℝ) with hM
  have hM0 : 0 < M := lt_of_lt_of_le hn1 (le_max_right _ _)
  have hu : mfun τ * M ≤ ‖((k + 1 : ℕ) : ℂ) * τ + ((n + 1 : ℕ) : ℂ)‖ := cone_nat hτ (k + 1) n.succ_pos
  have hv : mfun τ * M ≤ ‖((k + 2 : ℕ) : ℂ) * τ + ((n + 1 : ℕ) : ℂ)‖ := by
    refine le_trans ?_ (cone_nat hτ (k + 2) n.succ_pos)
    refine mul_le_mul_of_nonneg_left ?_ hm.le
    refine max_le_max ?_ le_rfl
    exact Nat.cast_le.2 (by omega)
  have hd : ((k + 2 : ℕ) : ℂ) * τ + ((n + 1 : ℕ) : ℂ)
      = (((k + 1 : ℕ) : ℂ) * τ + ((n + 1 : ℕ) : ℂ)) + τ := by
    push_cast
    ring
  have h1 := inv_sq_diff (mul_pos hm hM0) hu hv hd
  have h2 : 1 / M ^ 3 ≤ wt k * wt n := max_wt k n
  show ‖cC c (k + 1) * (1 / (((k + 1 : ℕ) : ℂ) * τ + ((n + 1 : ℕ) : ℂ)) ^ 2
    - 1 / (((k + 2 : ℕ) : ℂ) * τ + ((n + 1 : ℕ) : ℂ)) ^ 2)‖ ≤ 2 * B * ‖τ‖ / mfun τ ^ 3 * (wt k * wt n)
  rw [norm_mul]
  calc _ ≤ B * (2 * ‖τ‖ / (mfun τ * M) ^ 3) := mul_le_mul (hB _) h1 (norm_nonneg _) hB0
    _ = 2 * B * ‖τ‖ / mfun τ ^ 3 * (1 / M ^ 3) := by
        ring
    _ ≤ 2 * B * ‖τ‖ / mfun τ ^ 3 * (wt k * wt n) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

theorem Tk_summable (hc : Function.Odd c) {τ : ℂ} (hτ : τ ∈ slitPlane) :
    Summable fun p : ℕ × ℕ => Tk c τ p := by
  obtain ⟨B, hB0, hB⟩ := cC_bdd c hc
  exact Summable.of_norm_bounded (summable_wt2.mul_left (2 * B * ‖τ‖ / mfun τ ^ 3))
    fun p => Tk_le c hB0 hB hτ p

theorem inv_sq_diffAt (a b : ℂ) {τ : ℂ} (h : a * τ + b ≠ 0) :
    DifferentiableAt ℂ (fun z : ℂ => 1 / (a * z + b) ^ 2) τ :=
  (differentiableAt_const _).div (by fun_prop) (pow_ne_zero 2 h)

theorem Tk_diff (p : ℕ × ℕ) : DifferentiableOn ℂ (fun τ => Tk c τ p) slitPlane := by
  intro τ hτ
  have h1 := inv_sq_diffAt ((p.1 + 1 : ℕ) : ℂ) ((p.2 + 1 : ℕ) : ℂ) (cone_ne hτ (p.1 + 1) p.2.succ_pos)
  have h2 := inv_sq_diffAt ((p.1 + 2 : ℕ) : ℂ) ((p.2 + 1 : ℕ) : ℂ) (cone_ne hτ (p.1 + 2) p.2.succ_pos)
  have h3 : DifferentiableAt ℂ (fun τ => Tk c τ p) τ := (h1.sub h2).const_mul (cC c (p.1 + 1))
  exact h3.differentiableWithinAt

theorem kfun_continuousAt {z : ℂ} (hz : z ∈ slitPlane) : ContinuousAt kfun z := by
  have hv : ContinuousAt (fun w : ℂ => w ^ (1 / 2 : ℂ)) z := continuousAt_cpow_const hz
  have hre : ContinuousAt (fun w : ℂ => (w ^ (1 / 2 : ℂ)).re) z :=
    Complex.continuous_re.continuousAt.comp hv
  have hno : ContinuousAt (fun w : ℂ => ‖w ^ (1 / 2 : ℂ)‖) z :=
    continuous_norm.continuousAt.comp hv
  exact hre.div hno (sqrt_norm_pos hz).ne'

theorem mfun_continuousAt {z : ℂ} (hz : z ∈ slitPlane) : ContinuousAt mfun z := by
  have h1 : ContinuousAt (fun w : ℂ => min 1 ‖w‖) z :=
    continuousAt_const.min continuous_norm.continuousAt
  exact ((kfun_continuousAt hz).pow 2).mul h1

/-- `S` is holomorphic on the slit plane. -/
theorem Sfun_diff (hc : Function.Odd c) : DifferentiableOn ℂ (Sfun c) slitPlane := by
  intro z0 hz0
  obtain ⟨B, hB0, hB⟩ := cC_bdd c hc
  set M : ℂ → ℝ := fun z => 2 * B * ‖z‖ / mfun z ^ 3 with hMdef
  have hM : ContinuousAt M z0 :=
    (continuousAt_const.mul continuous_norm.continuousAt).div ((mfun_continuousAt hz0).pow 3)
      (pow_ne_zero 3 (mfun_pos hz0).ne')
  have hev : ∀ᶠ z in 𝓝 z0, M z < M z0 + 1 := hM.tendsto.eventually (gt_mem_nhds (lt_add_one (M z0)))
  have hsl : ∀ᶠ z in 𝓝 z0, z ∈ slitPlane := isOpen_slitPlane.mem_nhds hz0
  obtain ⟨U, hU, hUo, hzU⟩ := _root_.eventually_nhds_iff.1 (hev.and hsl)
  have hd : DifferentiableOn ℂ (fun w : ℂ => ∑' p : ℕ × ℕ, Tk c w p) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (u := fun p : ℕ × ℕ => (M z0 + 1) * (wt p.1 * wt p.2)) (F := fun (p : ℕ × ℕ) (w : ℂ) => Tk c w p)
      (summable_wt2.mul_left (M z0 + 1)) (fun p => (Tk_diff c p).mono fun z hz => (hU z hz).2) hUo ?_
    intro p z hz
    refine (Tk_le c hB0 hB (hU z hz).2 p).trans ?_
    exact mul_le_mul_of_nonneg_right (hU z hz).1.le (mul_nonneg (wt_nonneg _) (wt_nonneg _))
  exact (hd.differentiableAt (hUo.mem_nhds hzU)).differentiableWithinAt

theorem norm_Sfun_le {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ K, ‖cC c K‖ ≤ B) {τ : ℂ} (hτ : τ ∈ slitPlane) :
    ‖Sfun c τ‖ ≤ 2 * B * ‖τ‖ / mfun τ ^ 3 * ∑' p : ℕ × ℕ, wt p.1 * wt p.2 :=
  tsum_of_norm_bounded (summable_wt2.hasSum.mul_left (2 * B * ‖τ‖ / mfun τ ^ 3))
    fun p => Tk_le c hB0 hB hτ p

theorem mfun_sector {w : ℂ} (hw0 : w ≠ 0) (hs : -‖w‖ / 2 ≤ w.re) (h2 : ‖w‖ ≤ 2) : ‖w‖ / 8 ≤ mfun w := by
  have hw := sector_mem hw0 hs
  have hsec := sector_re hw hs
  have hρ := sqrt_norm_pos hw
  have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hk : 1 / 2 ≤ kfun w := by
    unfold kfun
    rw [le_div_iff₀ hρ]
    linarith
  have hk2 : 1 / 4 ≤ kfun w ^ 2 := by nlinarith
  have hm : ‖w‖ / 2 ≤ min 1 ‖w‖ := le_min (by linarith) (by linarith)
  unfold mfun
  calc ‖w‖ / 8 = 1 / 4 * (‖w‖ / 2) := by ring
    _ ≤ kfun w ^ 2 * min 1 ‖w‖ := mul_le_mul hk2 hm (by positivity) (sq_nonneg _)

/-- The bound for `S` on the sector `Re w ≥ -‖w‖/2`. -/
theorem Sfun_sector (hc : Function.Odd c) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, w ≠ 0 → -‖w‖ / 2 ≤ w.re →
    ‖w‖ ≤ 2 → ‖Sfun c w‖ ≤ C / ‖w‖ ^ 2 := by
  obtain ⟨B, hB0, hB⟩ := cC_bdd c hc
  set W : ℝ := ∑' p : ℕ × ℕ, wt p.1 * wt p.2 with hW
  have hW0 : 0 ≤ W := tsum_nonneg fun p => mul_nonneg (wt_nonneg _) (wt_nonneg _)
  refine ⟨1024 * B * W, by positivity, fun w hw0 hs h2 => ?_⟩
  have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have h1 := norm_Sfun_le c hB0 hB (sector_mem hw0 hs)
  have h3 := mfun_sector hw0 hs h2
  have h8 : 0 < ‖w‖ / 8 := by positivity
  have hwne : ‖w‖ ≠ 0 := hwpos.ne'
  refine h1.trans ?_
  calc 2 * B * ‖w‖ / mfun w ^ 3 * W ≤ 2 * B * ‖w‖ / (‖w‖ / 8) ^ 3 * W := by
        refine mul_le_mul_of_nonneg_right ?_ hW0
        exact div_le_div_of_nonneg_left (by positivity) (pow_pos h8 3) (pow_le_pow_left₀ h8.le h3 3)
    _ = 1024 * B * W / ‖w‖ ^ 2 := by
        field_simp <;> ring

end Terms

end

end HT.R.PW

#print axioms HT.R.PW.Tk_le
#print axioms HT.R.PW.Sfun_diff
#print axioms HT.R.PW.Sfun_sector
