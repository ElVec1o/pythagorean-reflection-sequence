/-
BodartRatAlg.lean  --  Mathlib-free (Lean core v4.13.0).  Imports BodartRationalSeries.

Algebra of rational power series over Z (coefficient sequences Nat → Int), as needed for
step (ii) of Theorem thm:B of lamplighter_q35.tex ("a regular language with letter weights
gives a rational series").  Degrees are tracked (`IsRatDeg f D`), so every bound is an
explicit, computable function of the data.

Proved:
  * closure of `IsRatDeg` under +, −, scalars, Cauchy product, shift x^{-1} (when f(0)=0),
    and polynomials; monotonicity in the degree bound;
  * `solve`     : a·f = e with a, e rational and a(0) ≠ 0  ⇒  f rational;
  * `linsys`    : a finite linear system  Σ_{j<k} A_ij · F_j = E_i  (i < k) whose coefficient
    series are rational, with A_ij(0) = 0 for i ≠ j and A_ii(0) ≠ 0, has rational solutions
    F_0, …, F_{k-1}, of degree ≤ `bnd k D` (Gaussian elimination, pivoting on the last unknown;
    no field, no inverses, no determinants).
-/
import BodartRationalSeries

namespace BodartRatAlg
open BodartRational

/-! ## Finite sums and convolution -/

/-- the monomial x^m -/
def mono (m : Nat) : Nat → Int := fun n => if n = m then 1 else 0

theorem fsum_single (m : Nat) (c : Int) : ∀ N, fsum (fun i => if i = m then c else 0) N =
    if m < N then c else 0
  | 0 => by simp [fsum]
  | N + 1 => by
    show fsum _ N + (if N = m then c else 0) = _
    rw [fsum_single m c N]
    by_cases h1 : m < N
    · have : N ≠ m := by omega
      simp [h1, this, show m < N + 1 by omega]
    · by_cases h2 : m = N
      · subst h2; simp
      · have : N ≠ m := fun e => h2 e.symm
        simp [h1, this, show ¬ m < N + 1 by omega]

theorem conv_mono_left (m : Nat) (f : Nat → Int) (n : Nat) :
    conv (mono m) f n = if m ≤ n then f (n - m) else 0 := by
  unfold conv mono
  have : fsum (fun i => (if i = m then (1 : Int) else 0) * f (n - i)) (n + 1) =
      fsum (fun i => if i = m then f (n - m) else 0) (n + 1) := by
    apply fsum_congr
    intro i _
    by_cases h : i = m
    · subst h; simp
    · simp [h]
  rw [this, fsum_single]
  by_cases h : m ≤ n
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h]

theorem conv_one_left (f : Nat → Int) (n : Nat) : conv (mono 0) f n = f n := by
  rw [conv_mono_left]; simp

theorem conv_add_right (a f g : Nat → Int) (n : Nat) :
    conv a (fun m => f m + g m) n = conv a f n + conv a g n := by
  unfold conv
  rw [← fsum_add]
  apply fsum_congr
  intro k _
  rw [Int.mul_add]

theorem conv_sub_left (f g a : Nat → Int) (n : Nat) :
    conv (fun m => f m - g m) a n = conv f a n - conv g a n := by
  rw [conv_comm, conv_sub_right, conv_comm a f, conv_comm a g]

theorem conv_add_left (f g a : Nat → Int) (n : Nat) :
    conv (fun m => f m + g m) a n = conv f a n + conv g a n := by
  rw [conv_comm, conv_add_right, conv_comm a f, conv_comm a g]

theorem conv_zero_right (a : Nat → Int) (n : Nat) : conv a (fun _ => 0) n = 0 := by
  unfold conv
  apply fsum_zero
  intro k _
  simp

theorem conv_fsum_right (a : Nat → Int) (g : Nat → Nat → Int) : ∀ (k m : Nat),
    conv a (fun n => fsum (fun j => g j n) k) m = fsum (fun j => conv a (g j) m) k
  | 0, m => by simp only [fsum]; exact conv_zero_right a m
  | k + 1, m => by
    simp only [fsum]
    rw [conv_add_right, conv_fsum_right a g k m]

theorem fsum_split_last (g : Nat → Int) (k : Nat) : fsum g (k + 1) = fsum g k + g k := rfl

/-! ## Closure properties of `IsRatDeg` -/

theorem isRatDeg_le {f : Nat → Int} {D D' : Nat} (h : IsRatDeg f D) (hD : D ≤ D') :
    IsRatDeg f D' := by
  obtain ⟨U, V, h0, hU, hV, e⟩ := h
  exact ⟨U, V, h0, fun k hk => hU k (by omega), fun k hk => hV k (by omega), e⟩

theorem isRatDeg_poly (f : Nat → Int) (D : Nat) (hf : ∀ k, D < k → f k = 0) : IsRatDeg f D :=
  ⟨f, mono 0, by simp [mono], hf, fun k hk => by simp [mono]; omega,
    fun n => conv_one_left f n⟩

theorem isRatDeg_mono (m : Nat) : IsRatDeg (mono m) m :=
  isRatDeg_poly _ _ (fun k hk => by simp [mono]; omega)

theorem isRatDeg_zero : IsRatDeg (fun _ => 0) 0 := isRatDeg_poly _ _ (fun _ _ => rfl)

theorem isRatDeg_congr {f g : Nat → Int} {D : Nat} (h : IsRatDeg f D) (e : ∀ n, f n = g n) :
    IsRatDeg g D := by
  obtain ⟨U, V, h0, hU, hV, e'⟩ := h
  exact ⟨U, V, h0, hU, hV, fun n => by rw [← e' n]; exact conv_congr_right V (fun k => (e k).symm) n⟩

/-- V₁V₂ · f = V₂ U₁ when V₁ f = U₁ -/
theorem cross (V₁ V₂ f U₁ : Nat → Int) (e : ∀ n, conv V₁ f n = U₁ n) (n : Nat) :
    conv (conv V₁ V₂) f n = conv V₂ U₁ n := by
  rw [conv_congr_left f (fun k => conv_comm V₁ V₂ k), conv_assoc]
  exact conv_congr_right V₂ e n

theorem isRatDeg_add {f g : Nat → Int} {D₁ D₂ : Nat} (hf : IsRatDeg f D₁) (hg : IsRatDeg g D₂) :
    IsRatDeg (fun n => f n + g n) (D₁ + D₂) := by
  obtain ⟨U₁, V₁, hV₁, hU₁, hV₁d, e₁⟩ := hf
  obtain ⟨U₂, V₂, hV₂, hU₂, hV₂d, e₂⟩ := hg
  refine ⟨fun n => conv V₂ U₁ n + conv V₁ U₂ n, conv V₁ V₂, ?_, ?_, ?_, ?_⟩
  · rw [conv_zero_at]; exact Int.mul_ne_zero hV₁ hV₂
  · intro k hk
    simp only
    rw [conv_deg V₂ U₁ D₂ D₁ hV₂d hU₁ k (by omega), conv_deg V₁ U₂ D₁ D₂ hV₁d hU₂ k (by omega)]
    rfl
  · intro k hk; exact conv_deg V₁ V₂ D₁ D₂ hV₁d hV₂d k hk
  · intro n
    rw [conv_add_right, cross V₁ V₂ f U₁ e₁ n, conv_assoc]
    rw [conv_congr_right V₁ e₂ n]

theorem isRatDeg_smul (c : Int) {f : Nat → Int} {D : Nat} (hf : IsRatDeg f D) :
    IsRatDeg (fun n => c * f n) D := by
  obtain ⟨U, V, hV, hU, hVd, e⟩ := hf
  refine ⟨fun n => c * U n, V, hV, fun k hk => by simp only; rw [hU k hk, Int.mul_zero], hVd,
    fun n => ?_⟩
  rw [conv_smul_right, e]

theorem isRatDeg_neg {f : Nat → Int} {D : Nat} (hf : IsRatDeg f D) :
    IsRatDeg (fun n => - f n) D :=
  isRatDeg_congr (isRatDeg_smul (-1) hf) (fun n => by show -1 * f n = - f n; omega)

theorem isRatDeg_sub {f g : Nat → Int} {D₁ D₂ : Nat} (hf : IsRatDeg f D₁) (hg : IsRatDeg g D₂) :
    IsRatDeg (fun n => f n - g n) (D₁ + D₂) :=
  isRatDeg_congr (isRatDeg_add hf (isRatDeg_neg hg)) (fun n => by show f n + - g n = f n - g n; omega)

theorem isRatDeg_conv {f g : Nat → Int} {D₁ D₂ : Nat} (hf : IsRatDeg f D₁) (hg : IsRatDeg g D₂) :
    IsRatDeg (conv f g) (D₁ + D₂) := by
  obtain ⟨U₁, V₁, hV₁, hU₁, hV₁d, e₁⟩ := hf
  obtain ⟨U₂, V₂, hV₂, hU₂, hV₂d, e₂⟩ := hg
  refine ⟨conv U₁ U₂, conv V₁ V₂, ?_, fun k hk => conv_deg U₁ U₂ D₁ D₂ hU₁ hU₂ k hk,
    fun k hk => conv_deg V₁ V₂ D₁ D₂ hV₁d hV₂d k hk, fun n => ?_⟩
  · rw [conv_zero_at]; exact Int.mul_ne_zero hV₁ hV₂
  -- (V₁V₂)(fg) = V₁(V₂(fg)) = V₁((V₂f)g) = V₁((fV₂)g) = V₁(f(V₂g)) = (V₁f)(V₂g)
  rw [conv_assoc]
  have h1 : ∀ m, conv V₂ (conv f g) m = conv f U₂ m := by
    intro m
    rw [← conv_assoc, conv_congr_left g (fun k => conv_comm V₂ f k), conv_assoc]
    exact conv_congr_right f e₂ m
  rw [conv_congr_right V₁ h1 n, ← conv_assoc]
  exact conv_congr_left U₂ e₁ n

/-- division by x when f(0) = 0 -/
theorem isRatDeg_shift {g : Nat → Int} {D : Nat} (hg : IsRatDeg g D) (h0 : g 0 = 0) :
    IsRatDeg (fun n => g (n + 1)) D := by
  obtain ⟨U, V, hV, hU, hVd, e⟩ := hg
  refine ⟨fun n => U (n + 1), V, hV, fun k hk => hU (k + 1) (by omega), hVd, fun n => ?_⟩
  simp only
  rw [← e (n + 1)]
  unfold conv
  rw [fsum_split_last _ (n + 1)]
  simp only [Nat.sub_self, h0, Int.mul_zero, Int.add_zero]
  apply fsum_congr
  intro k hk
  rw [show n + 1 - k = n - k + 1 by omega]

/-- finite sums of rational series -/
theorem isRatDeg_fsum (g : Nat → Nat → Int) (S : Nat) : ∀ k : Nat, (∀ j, j < k → IsRatDeg (g j) S) →
    IsRatDeg (fun n => fsum (fun j => g j n) k) (k * S)
  | 0, _ => by rw [Nat.zero_mul]; exact isRatDeg_congr isRatDeg_zero (fun n => rfl)
  | k + 1, h => by
    have ih := isRatDeg_fsum g S k (fun j hj => h j (by omega))
    have := isRatDeg_add ih (h k (by omega))
    exact isRatDeg_le (isRatDeg_congr this (fun n => rfl)) (Nat.le_of_eq (Nat.succ_mul k S).symm)

/-! ## Division -/

/-- **solve**: if a·f = e with a, e rational and a(0) ≠ 0 then f is rational. -/
theorem solve {a e f : Nat → Int} {Da De : Nat} (ha : IsRatDeg a Da) (h0 : a 0 ≠ 0)
    (he : IsRatDeg e De) (hf : ∀ n, conv a f n = e n) : IsRatDeg f (Da + De) := by
  obtain ⟨Ua, Va, hVa, hUa, hVad, ea⟩ := ha
  obtain ⟨Ue, Ve, hVe, hUe, hVed, ee⟩ := he
  -- (Ve Ua) f = Ve (Va a) f = Va (Ve (a f)) = Va (Ve e) = Va Ue
  refine ⟨conv Va Ue, conv Ve Ua, ?_, fun k hk => conv_deg Va Ue Da De hVad hUe k (by omega),
    fun k hk => conv_deg Ve Ua De Da hVed hUa k (by omega), fun n => ?_⟩
  · rw [conv_zero_at]
    have : Ua 0 = Va 0 * a 0 := by rw [← ea 0, conv_zero_at]
    rw [this]
    exact Int.mul_ne_zero hVe (Int.mul_ne_zero hVa h0)
  · -- Ua = Va a
    have h1 : ∀ m, conv Ve Ua m = conv (conv Ve Va) a m := by
      intro m
      rw [conv_assoc]; exact conv_congr_right Ve (fun k => (ea k).symm) m
    rw [conv_congr_left f h1, conv_assoc, conv_congr_right (conv Ve Va) hf n,
      conv_congr_left e (fun k => conv_comm Ve Va k), conv_assoc]
    exact conv_congr_right Va ee n

/-! ## Linear systems -/

/-- degree bound for a k × k system with coefficient degrees ≤ D -/
def bnd : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, D => 2 * D + k * (D + bnd k (4 * D)) + bnd k (4 * D)

/-- **Linear systems.**  If Σ_{j<k} A_ij F_j = E_i for i < k, all A_ij, E_i rational of degree
    ≤ D, A_ij(0) = 0 for i ≠ j and A_ii(0) ≠ 0, then every F_i (i < k) is rational of degree
    ≤ bnd k D. -/
theorem linsys : ∀ (k D : Nat) (A : Nat → Nat → Nat → Int) (E F : Nat → Nat → Int),
    (∀ i j, i < k → j < k → IsRatDeg (A i j) D) → (∀ i, i < k → IsRatDeg (E i) D) →
    (∀ i j, i < k → j < k → i ≠ j → A i j 0 = 0) → (∀ i, i < k → A i i 0 ≠ 0) →
    (∀ i, i < k → ∀ n, fsum (fun j => conv (A i j) (F j) n) k = E i n) →
    ∀ i, i < k → IsRatDeg (F i) (bnd k D)
  | 0, _, _, _, _, _, _, _, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, D, A, E, F, hA, hE, hoff, hdiag, hsys, i, hi => by
    -- eliminate the unknown F k
    let A' : Nat → Nat → Nat → Int := fun i j n => conv (A k k) (A i j) n - conv (A i k) (A k j) n
    let E' : Nat → Nat → Int := fun i n => conv (A k k) (E i) n - conv (A i k) (E k) n
    have hA' : ∀ i j, i < k → j < k → IsRatDeg (A' i j) (4 * D) := by
      intro i j hi hj
      have := isRatDeg_sub (isRatDeg_conv (hA k k (by omega) (by omega)) (hA i j (by omega) (by omega)))
        (isRatDeg_conv (hA i k (by omega) (by omega)) (hA k j (by omega) (by omega)))
      exact isRatDeg_le this (by omega)
    have hE' : ∀ i, i < k → IsRatDeg (E' i) (4 * D) := by
      intro i hi
      have := isRatDeg_sub (isRatDeg_conv (hA k k (by omega) (by omega)) (hE i (by omega)))
        (isRatDeg_conv (hA i k (by omega) (by omega)) (hE k (by omega)))
      exact isRatDeg_le this (by omega)
    have hoff' : ∀ i j, i < k → j < k → i ≠ j → A' i j 0 = 0 := by
      intro i j hi hj hij
      show conv (A k k) (A i j) 0 - conv (A i k) (A k j) 0 = 0
      rw [conv_zero_at, conv_zero_at, hoff i j (by omega) (by omega) hij,
        hoff i k (by omega) (by omega) (by omega)]
      simp
    have hdiag' : ∀ i, i < k → A' i i 0 ≠ 0 := by
      intro i hi
      show conv (A k k) (A i i) 0 - conv (A i k) (A k i) 0 ≠ 0
      rw [conv_zero_at, conv_zero_at, hoff i k (by omega) (by omega) (by omega), Int.zero_mul,
        Int.sub_zero]
      exact Int.mul_ne_zero (hdiag k (by omega)) (hdiag i (by omega))
    -- the reduced equations
    have hrow : ∀ i, i < k + 1 → ∀ (c : Nat → Int) n, conv c (E i) n =
        fsum (fun j => conv (conv c (A i j)) (F j) n) (k + 1) := by
      intro i hi c n
      rw [← conv_congr_right c (fun m => hsys i hi m) n, conv_fsum_right]
      apply fsum_congr
      intro j _
      rw [conv_assoc]
    have hsys' : ∀ i, i < k → ∀ n, fsum (fun j => conv (A' i j) (F j) n) k = E' i n := by
      intro i hi n
      show _ = conv (A k k) (E i) n - conv (A i k) (E k) n
      rw [hrow i (by omega) (A k k) n, hrow k (by omega) (A i k) n, ← fsum_sub,
        fsum_split_last]
      have hlast : conv (conv (A k k) (A i k)) (F k) n - conv (conv (A i k) (A k k)) (F k) n = 0 := by
        rw [conv_congr_left (F k) (fun m => conv_comm (A k k) (A i k) m)]; omega
      rw [hlast, Int.add_zero]
      apply fsum_congr
      intro j _
      rw [conv_sub_left]
    have ih := linsys k (4 * D) A' E' F hA' hE' hoff' hdiag' hsys'
    by_cases hik : i < k
    · exact isRatDeg_le (ih i hik) (by simp only [bnd]; omega)
    · have hik : i = k := by omega
      subst hik
      -- A_ii F_i = E_i - Σ_{j<i} A_ij F_j
      have hsum := isRatDeg_fsum (fun j n => conv (A i j) (F j) n) (D + bnd i (4 * D)) i
        (fun j hj => isRatDeg_conv (hA i j (by omega) (by omega)) (ih j hj))
      have hrhs := isRatDeg_sub (hE i (by omega)) hsum
      have hFi := solve (f := F i) (hA i i (by omega) (by omega)) (hdiag i (by omega)) hrhs (fun n => by
        have := hsys i (by omega) n
        rw [fsum_split_last] at this
        simp only
        omega)
      exact isRatDeg_le hFi (by simp only [bnd]; omega)

end BodartRatAlg
