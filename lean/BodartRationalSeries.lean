/-
BodartRationalSeries.lean  --  Mathlib-free (Lean core v4.13.0).  No imports.

Rational power series over Z, as needed in lamplighter_q35.tex §5 (before Theorem thm:C):
  "For a rational power series f = U/V in lowest terms write deg f = max(deg U, deg V).
   Two rational series f, g which agree modulo x^N with N > deg f + deg g are equal."

A series is a function Nat → Int (its coefficient sequence).  `conv` is the Cauchy product.
`IsRatDeg f D`: f = U/V with U, V polynomials of degree ≤ D and V(0) ≠ 0, i.e. V·f = U.
(If f = U/V in lowest terms with max(deg U, deg V) ≤ D then `IsRatDeg f D`; so a statement
with hypothesis `IsRatDeg f D` covers the paper's hypothesis "deg f ≤ D".)  A series is
rational over Q iff it is `IsRat` (clear denominators).

Proved:
  * `conv_comm`, `conv_assoc`, `conv_sub_right`: the Cauchy product is commutative,
    associative and linear;
  * `rat_uniq` : IsRatDeg f D₁, IsRatDeg g D₂, f n = g n for n < N, N > D₁ + D₂  ⇒  f = g;
  * `isRat_sub`, `isRat_smul`: rational series are closed under subtraction and scalars.
-/

namespace BodartRational

/-- Σ_{k<n} g k -/
def fsum (g : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => fsum g n + g n

/-- Cauchy product: (a*b)(n) = Σ_{i=0}^{n} a(i) b(n-i) -/
def conv (a b : Nat → Int) (n : Nat) : Int := fsum (fun i => a i * b (n - i)) (n + 1)

theorem fsum_congr {g h : Nat → Int} : ∀ {n : Nat}, (∀ k, k < n → g k = h k) → fsum g n = fsum h n
  | 0, _ => rfl
  | n + 1, H => by
    simp only [fsum]
    rw [fsum_congr (fun k hk => H k (by omega)), H n (by omega)]

theorem fsum_add (g h : Nat → Int) : ∀ n, fsum (fun k => g k + h k) n = fsum g n + fsum h n
  | 0 => rfl
  | n + 1 => by simp only [fsum]; rw [fsum_add g h n]; omega

theorem fsum_sub (g h : Nat → Int) : ∀ n, fsum (fun k => g k - h k) n = fsum g n - fsum h n
  | 0 => rfl
  | n + 1 => by simp only [fsum]; rw [fsum_sub g h n]; omega

theorem fsum_mul_left (c : Int) (g : Nat → Int) : ∀ n, fsum (fun k => c * g k) n = c * fsum g n
  | 0 => by simp [fsum]
  | n + 1 => by simp only [fsum]; rw [fsum_mul_left c g n, Int.mul_add]

theorem fsum_mul_right (c : Int) (g : Nat → Int) : ∀ n, fsum (fun k => g k * c) n = fsum g n * c
  | 0 => by simp [fsum]
  | n + 1 => by simp only [fsum]; rw [fsum_mul_right c g n, Int.add_mul]

theorem fsum_zero (g : Nat → Int) : ∀ n, (∀ k, k < n → g k = 0) → fsum g n = 0
  | 0, _ => rfl
  | n + 1, H => by
    simp only [fsum]; rw [fsum_zero g n (fun k hk => H k (by omega)), H n (by omega)]; rfl

/-- peel the first term -/
theorem fsum_succ_left (g : Nat → Int) : ∀ n, fsum g (n + 1) = g 0 + fsum (fun i => g (i + 1)) n
  | 0 => by simp [fsum]
  | n + 1 => by
    show fsum g (n + 1) + g (n + 1) = _
    rw [fsum_succ_left g n]
    simp only [fsum]; omega

/-- reflection i ↦ n - i -/
theorem fsum_reflect (g : Nat → Int) : ∀ n, fsum g (n + 1) = fsum (fun i => g (n - i)) (n + 1)
  | 0 => by simp [fsum]
  | n + 1 => by
    rw [fsum_succ_left (fun i => g (n + 1 - i))]
    show fsum g (n + 1) + g (n + 1) = _
    rw [fsum_reflect g n]
    have : fsum (fun i => g (n - i)) (n + 1) = fsum (fun i => g (n + 1 - (i + 1))) (n + 1) :=
      fsum_congr (fun k _ => by rw [show n + 1 - (k + 1) = n - k by omega])
    rw [this]; simp only [Nat.sub_zero]; omega

theorem conv_congr_left {a b : Nat → Int} (c : Nat → Int) (h : ∀ k, a k = b k) (n : Nat) :
    conv a c n = conv b c n := by
  unfold conv; exact fsum_congr (fun k _ => by rw [h k])

theorem conv_congr_right (a : Nat → Int) {b c : Nat → Int} (h : ∀ k, b k = c k) (n : Nat) :
    conv a b n = conv a c n := by
  unfold conv; exact fsum_congr (fun k _ => by rw [h (n - k)])

theorem conv_comm (a b : Nat → Int) (n : Nat) : conv a b n = conv b a n := by
  unfold conv
  rw [fsum_reflect]
  apply fsum_congr
  intro k hk
  rw [Int.mul_comm, show n - (n - k) = k by omega]

/-- the triangle Σ_{j≤n} Σ_{i≤j} F i j = Σ_{i≤n} Σ_{k≤n-i} F i (i+k) -/
theorem triangle (F : Nat → Nat → Int) : ∀ n,
    fsum (fun j => fsum (fun i => F i j) (j + 1)) (n + 1) =
      fsum (fun i => fsum (fun k => F i (i + k)) (n + 1 - i)) (n + 1)
  | 0 => by simp [fsum]
  | n + 1 => by
    show fsum (fun j => fsum (fun i => F i j) (j + 1)) (n + 1) + fsum (fun i => F i (n + 1)) (n + 2) = _
    rw [triangle F n]
    have e : fsum (fun i => fsum (fun k => F i (i + k)) (n + 1 + 1 - i)) (n + 1 + 1) =
        fsum (fun i => fsum (fun k => F i (i + k)) (n + 1 - i) + F i (n + 1)) (n + 1) + F (n + 1) (n + 1) := by
      show fsum _ (n + 1) + fsum (fun k => F (n + 1) (n + 1 + k)) (n + 1 + 1 - (n + 1)) = _
      rw [show n + 1 + 1 - (n + 1) = 1 by omega]
      have : fsum (fun i => fsum (fun k => F i (i + k)) (n + 1 + 1 - i)) (n + 1) =
          fsum (fun i => fsum (fun k => F i (i + k)) (n + 1 - i) + F i (n + 1)) (n + 1) := by
        apply fsum_congr
        intro i hi
        rw [show n + 1 + 1 - i = (n + 1 - i) + 1 by omega]
        show fsum _ (n + 1 - i) + F i (i + (n + 1 - i)) = _
        rw [show i + (n + 1 - i) = n + 1 by omega]
      rw [this]; simp [fsum]
    rw [e, fsum_add]
    show _ = _ + (fsum (fun i => F i (n + 1)) (n + 1)) + F (n + 1) (n + 1)
    simp only [fsum]
    omega

theorem conv_assoc (a b c : Nat → Int) (n : Nat) :
    conv (conv a b) c n = conv a (conv b c) n := by
  unfold conv
  have h1 : fsum (fun j => fsum (fun i => a i * b (j - i)) (j + 1) * c (n - j)) (n + 1) =
      fsum (fun j => fsum (fun i => a i * b (j - i) * c (n - j)) (j + 1)) (n + 1) :=
    fsum_congr (fun j _ => (fsum_mul_right _ _ _).symm)
  rw [h1, triangle (fun i j => a i * b (j - i) * c (n - j)) n]
  apply fsum_congr
  intro i hi
  rw [← fsum_mul_left]
  rw [show n + 1 - i = (n - i) + 1 by omega]
  apply fsum_congr
  intro k hk
  rw [show i + k - i = k by omega, show n - (i + k) = n - i - k by omega, Int.mul_assoc]

theorem conv_sub_right (a f g : Nat → Int) (n : Nat) :
    conv a (fun m => f m - g m) n = conv a f n - conv a g n := by
  unfold conv
  rw [← fsum_sub]
  apply fsum_congr
  intro k _
  rw [Int.mul_sub]

theorem conv_smul_right (a f : Nat → Int) (c : Int) (n : Nat) :
    conv a (fun m => c * f m) n = c * conv a f n := by
  unfold conv
  rw [← fsum_mul_left]
  apply fsum_congr
  intro k _
  rw [← Int.mul_assoc, Int.mul_comm (a k) c, Int.mul_assoc]

theorem conv_zero_at (a b : Nat → Int) : conv a b 0 = a 0 * b 0 := by
  simp [conv, fsum]

/-- product of polynomials of degree ≤ D₁, ≤ D₂ has degree ≤ D₁ + D₂ -/
theorem conv_deg (a b : Nat → Int) (D₁ D₂ : Nat) (ha : ∀ k, D₁ < k → a k = 0)
    (hb : ∀ k, D₂ < k → b k = 0) (n : Nat) (hn : D₁ + D₂ < n) : conv a b n = 0 := by
  unfold conv
  apply fsum_zero
  intro i hi
  by_cases h : D₁ < i
  · rw [ha i h, Int.zero_mul]
  · rw [hb (n - i) (by omega), Int.mul_zero]

/-- if W(0) ≠ 0 and W·h = 0 then h = 0 -/
theorem conv_cancel (W h : Nat → Int) (hW : W 0 ≠ 0) (H : ∀ n, conv W h n = 0) : ∀ n, h n = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    have e := H n
    unfold conv at e
    rw [fsum_reflect] at e
    -- the reflected sum is Σ_{i ≤ n} W (n - i) h (n - (n - i)); its last term is W 0 · h n
    simp only [fsum] at e
    have hz : fsum (fun i => W (n - i) * h (n - (n - i))) n = 0 := by
      apply fsum_zero
      intro k hk
      rw [ih (n - (n - k)) (by omega), Int.mul_zero]
    rw [hz, Int.zero_add, Nat.sub_self, Nat.sub_zero] at e
    rcases Int.mul_eq_zero.1 e with h0 | h0
    · exact absurd h0 hW
    · exact h0

/-! ## Rational series -/

def IsRatDeg (f : Nat → Int) (D : Nat) : Prop :=
  ∃ U V : Nat → Int, V 0 ≠ 0 ∧ (∀ k, D < k → U k = 0) ∧ (∀ k, D < k → V k = 0) ∧
    ∀ n, conv V f n = U n

def IsRat (f : Nat → Int) : Prop := ∃ D, IsRatDeg f D

/-- **Uniqueness**: rational f, g of degrees ≤ D₁, D₂ agreeing below N > D₁ + D₂ are equal. -/
theorem rat_uniq (f g : Nat → Int) (D₁ D₂ N : Nat) (hf : IsRatDeg f D₁) (hg : IsRatDeg g D₂)
    (hagree : ∀ n, n < N → f n = g n) (hN : D₁ + D₂ < N) : ∀ n, f n = g n := by
  obtain ⟨U₁, V₁, hV₁, hU₁, hV₁d, e₁⟩ := hf
  obtain ⟨U₂, V₂, hV₂, hU₂, hV₂d, e₂⟩ := hg
  let W := conv V₁ V₂
  have hW : W 0 ≠ 0 := by
    show conv V₁ V₂ 0 ≠ 0
    rw [conv_zero_at]; exact Int.mul_ne_zero hV₁ hV₂
  have key : ∀ n, conv W (fun m => f m - g m) n = conv V₂ U₁ n - conv V₁ U₂ n := by
    intro n
    rw [conv_sub_right]
    have a1 : conv W f n = conv V₂ U₁ n := by
      show conv (conv V₁ V₂) f n = _
      rw [conv_congr_left f (fun k => conv_comm V₁ V₂ k), conv_assoc]
      exact conv_congr_right V₂ e₁ n
    have a2 : conv W g n = conv V₁ U₂ n := by
      show conv (conv V₁ V₂) g n = _
      rw [conv_assoc]
      exact conv_congr_right V₁ e₂ n
    rw [a1, a2]
  have hzero : ∀ n, conv W (fun m => f m - g m) n = 0 := by
    intro n
    by_cases hn : n < N
    · unfold conv
      apply fsum_zero
      intro k hk
      show W k * (f (n - k) - g (n - k)) = 0
      rw [hagree (n - k) (by omega), Int.sub_self, Int.mul_zero]
    · rw [key, conv_deg V₂ U₁ D₂ D₁ hV₂d hU₁ n (by omega),
        conv_deg V₁ U₂ D₁ D₂ hV₁d hU₂ n (by omega), Int.sub_self]
  intro n
  have := conv_cancel W (fun m => f m - g m) hW hzero n
  simp only at this
  omega

/-- closure under subtraction -/
theorem isRat_sub (f g : Nat → Int) (hf : IsRat f) (hg : IsRat g) : IsRat (fun n => f n - g n) := by
  obtain ⟨D₁, U₁, V₁, hV₁, hU₁, hV₁d, e₁⟩ := hf
  obtain ⟨D₂, U₂, V₂, hV₂, hU₂, hV₂d, e₂⟩ := hg
  refine ⟨D₁ + D₂, fun n => conv V₂ U₁ n - conv V₁ U₂ n, conv V₁ V₂, ?_, ?_, ?_, ?_⟩
  · rw [conv_zero_at]; exact Int.mul_ne_zero hV₁ hV₂
  · intro k hk
    simp only
    rw [conv_deg V₂ U₁ D₂ D₁ hV₂d hU₁ k (by omega), conv_deg V₁ U₂ D₁ D₂ hV₁d hU₂ k (by omega)]
    rfl
  · intro k hk; exact conv_deg V₁ V₂ D₁ D₂ hV₁d hV₂d k hk
  · intro n
    rw [conv_sub_right]
    have a1 : conv (conv V₁ V₂) f n = conv V₂ U₁ n := by
      rw [conv_congr_left f (fun k => conv_comm V₁ V₂ k), conv_assoc]
      exact conv_congr_right V₂ e₁ n
    have a2 : conv (conv V₁ V₂) g n = conv V₁ U₂ n := by
      rw [conv_assoc]
      exact conv_congr_right V₁ e₂ n
    rw [a1, a2]

/-- closure under scalars -/
theorem isRat_smul (c : Int) (f : Nat → Int) (hf : IsRat f) : IsRat (fun n => c * f n) := by
  obtain ⟨D, U, V, hV, hU, hVd, e⟩ := hf
  refine ⟨D, fun n => c * U n, V, hV, fun k hk => by simp only; rw [hU k hk, Int.mul_zero], hVd,
    fun n => ?_⟩
  rw [conv_smul_right, e]

end BodartRational
