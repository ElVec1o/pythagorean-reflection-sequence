/-
M3PS.lean  --  Mathlib-free (Lean core v4.13.0).  No imports.

A minimal formal-power-series kernel for the generating-function layer of (M3') (paper2b
app:M3prime).  A series is its coefficient function

    PS := ℕ → ℕ → ℤ,     f n m = [x^n y^m] f,

i.e. an element of Z[[x, y]].  The series of the paper live in Z[y][[x]] ⊂ Z[[x, y]], and an
identity between elements of Z[y][[x]] holds there iff it holds in Z[[x, y]]; so stating the
identities in Z[[x,y]] loses nothing.

Provided (only what the M3 files use):
  * `fsum f n = Σ_{i<n} f i` and its lemmas;
  * `mul` (the Cauchy product), `mono a c k` = k x^a y^c, and `mulMono a c k f` with
    `mul_mono : mul (mono a c k) f = mulMono a c k f` (so `mulMono` IS multiplication by a
    monomial);
  * summable families: `Summable F` (F k has x-order ≥ k), and `tsum F`, with `tsum_eq`:
    for every K ≥ n, [x^n y^m] tsum F = Σ_{k ≤ K} [x^n y^m] F k  (so `tsum` is the x-adic sum
    of the family: all omitted terms vanish at that coefficient).
-/
namespace M3

/-- Σ_{i<n} f i -/
def fsum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => fsum f n + f n

theorem fsum_succ (f : Nat → Int) (n : Nat) : fsum f (n + 1) = fsum f n + f n := rfl

theorem fsum_congr {f g : Nat → Int} : ∀ {n : Nat}, (∀ i, i < n → f i = g i) → fsum f n = fsum g n
  | 0, _ => rfl
  | n + 1, h => by rw [fsum_succ, fsum_succ, fsum_congr (fun i hi => h i (by omega)), h n (by omega)]

theorem fsum_zero_of {f : Nat → Int} : ∀ {n : Nat}, (∀ i, i < n → f i = 0) → fsum f n = 0
  | 0, _ => rfl
  | n + 1, h => by rw [fsum_succ, fsum_zero_of (fun i hi => h i (by omega)), h n (by omega)]; rfl

/-- extending the range by terms that vanish -/
theorem fsum_extend (f : Nat → Int) (n : Nat) : ∀ k, (∀ i, n ≤ i → i < n + k → f i = 0) →
    fsum f (n + k) = fsum f n
  | 0, _ => rfl
  | k + 1, h => by
    rw [show n + (k + 1) = (n + k) + 1 by omega, fsum_succ, fsum_extend f n k
      (fun i h1 h2 => h i h1 (by omega)), h (n + k) (by omega) (by omega)]; omega

theorem fsum_single (a : Nat) (v : Int) : ∀ n,
    fsum (fun i => if i = a then v else 0) n = if a < n then v else 0
  | 0 => by simp [fsum]
  | n + 1 => by
    rw [fsum_succ, fsum_single a v n]
    by_cases h : a = n
    · subst h; simp
    · have h' : ¬ n = a := fun e => h e.symm
      by_cases h2 : a < n
      · simp [h2, h', show a < n + 1 by omega]
      · simp [h2, h', show ¬ a < n + 1 by omega]

theorem fsum_add (f g : Nat → Int) : ∀ n, fsum (fun i => f i + g i) n = fsum f n + fsum g n
  | 0 => rfl
  | n + 1 => by rw [fsum_succ, fsum_succ, fsum_succ, fsum_add f g n]; omega

theorem fsum_mul_left (c : Int) (f : Nat → Int) : ∀ n, fsum (fun i => c * f i) n = c * fsum f n
  | 0 => by simp [fsum]
  | n + 1 => by rw [fsum_succ, fsum_succ, fsum_mul_left c f n, Int.mul_add]

/-- power series in x, y with integer coefficients: `f n m = [x^n y^m] f` -/
abbrev PS := Nat → Nat → Int

def add (f g : PS) : PS := fun n m => f n m + g n m

/-- Cauchy product -/
def mul (f g : PS) : PS := fun n m =>
  fsum (fun i => fsum (fun j => f i j * g (n - i) (m - j)) (m + 1)) (n + 1)

/-- the monomial k x^a y^c -/
def mono (a c : Nat) (k : Int) : PS := fun n m => if n = a ∧ m = c then k else 0

/-- k x^a y^c · f, written out -/
def mulMono (a c : Nat) (k : Int) (f : PS) : PS := fun n m =>
  if a ≤ n ∧ c ≤ m then k * f (n - a) (m - c) else 0

theorem mul_mono (a c : Nat) (k : Int) (f : PS) : mul (mono a c k) f = mulMono a c k f := by
  funext n m
  simp only [mul, mono, mulMono]
  have h1 : ∀ i, fsum (fun j => (if i = a ∧ j = c then k else 0) * f (n - i) (m - j)) (m + 1)
      = if i = a then (if c < m + 1 then k * f (n - a) (m - c) else 0) else 0 := by
    intro i
    by_cases hi : i = a
    · subst hi
      rw [if_pos rfl, ← fsum_single c (k * f (n - i) (m - c)) (m + 1)]
      apply fsum_congr; intro j _
      by_cases hj : j = c
      · subst hj; simp
      · simp [hj]
    · rw [fsum_zero_of (fun j _ => by simp [hi])]; simp [hi]
  rw [fsum_congr (fun i _ => h1 i), fsum_single]
  by_cases ha : a ≤ n
  · by_cases hc : c ≤ m
    · simp [show a < n + 1 by omega, show c < m + 1 by omega, ha, hc]
    · simp [show ¬ c < m + 1 by omega, hc]
  · simp [show ¬ a < n + 1 by omega, ha]

/-- x-order at least N -/
def OrdGe (f : PS) (N : Nat) : Prop := ∀ n m, n < N → f n m = 0

/-- a family whose k-th member has x-order ≥ k is summable -/
def Summable (F : Nat → PS) : Prop := ∀ k, OrdGe (F k) k

/-- x-adic sum of a summable family -/
def tsum (F : Nat → PS) : PS := fun n m => fsum (fun k => F k n m) (n + 1)

/-- `tsum` is the sum: every K ≥ n gives the same partial sum at x^n -/
theorem tsum_eq {F : Nat → PS} (hF : Summable F) (n m K : Nat) (hK : n ≤ K) :
    tsum F n m = fsum (fun k => F k n m) (K + 1) := by
  simp only [tsum]
  rw [show K + 1 = (n + 1) + (K - n) by omega]
  exact (fsum_extend _ (n + 1) (K - n) (fun i h1 _ => hF i n m (by omega))).symm

theorem mulMono_ord (a c : Nat) (k : Int) (f : PS) (N : Nat) (hf : OrdGe f N) :
    OrdGe (mulMono a c k f) (N + a) := by
  intro n m hn; simp only [mulMono]
  split
  · rw [hf (n - a) (m - c) (by omega)]; simp
  · rfl

theorem tsum_ord {F : Nat → PS} {N : Nat} (h : ∀ k, OrdGe (F k) N) : OrdGe (tsum F) N := by
  intro n m hn; simp only [tsum]; exact fsum_zero_of (fun k _ => h k n m hn)

end M3
