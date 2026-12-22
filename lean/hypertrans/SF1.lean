import SF2
import M3Port.Sec0

/-!
# SF1: transport of M3's coefficient arrays (`M3.PS`, series in `x, y`) to power series in `x`

`Tr A` is a rule `φ` sending `x` to `X` and `y` to a fixed `y ∈ A⟦X⟧`, with the properties used later.
`diagTr` is `y = x²`; `genTr` is `y` generic.
-/

namespace HT

open PowerSeries

noncomputable section

/-- A substitution `x ↦ X`, `y ↦ y`. -/
structure Tr (A : Type*) [CommRing A] where
  y : PowerSeries A
  φ : M3.PS → PowerSeries A
  add : ∀ f g, φ (M3.add f g) = φ f + φ g
  mul : ∀ f g, φ (M3.mul f g) = φ f * φ g
  mono : ∀ a c k, φ (M3.mono a c k) = (k : PowerSeries A) * X ^ a * y ^ c
  ord : ∀ f N, M3.OrdGe f N → X ^ N ∣ φ f

lemma fsum_eq (f : ℕ → ℤ) : ∀ n, M3.fsum f n = ∑ i ∈ Finset.range n, f i
  | 0 => rfl
  | n + 1 => by rw [M3.fsum_succ, fsum_eq f n, Finset.sum_range_succ]

namespace Tr
variable {A : Type*} [CommRing A] (T : Tr A)

lemma zero : T.φ M3.zeroPS = 0 := by
  have : M3.zeroPS = M3.mono 0 0 0 := by funext n m; simp [M3.zeroPS, M3.mono]
  rw [this, T.mono]; simp

lemma one : T.φ (M3.mono 0 0 1) = 1 := by rw [T.mono]; simp

lemma mulMono (a c : ℕ) (k : ℤ) (f : M3.PS) :
    T.φ (M3.mulMono a c k f) = (k : PowerSeries A) * X ^ a * T.y ^ c * T.φ f := by
  rw [← M3.mul_mono, T.mul, T.mono]

lemma dvd {F : ℕ → M3.PS} (hF : M3.Summable F) (k : ℕ) : X ^ k ∣ T.φ (F k) := T.ord _ _ (hF k)

lemma tsum {F : ℕ → M3.PS} (hF : M3.Summable F) : T.φ (M3.tsum F) = qsum fun k => T.φ (F k) := by
  refine qsum_unique (T.dvd hF) fun L => ?_
  have h1 : ∀ L, ∃ r : M3.PS, M3.OrdGe r L ∧ T.φ (M3.tsum F) - ∑ k ∈ Finset.range L, T.φ (F k) = T.φ r := by
    intro L
    have hp : ∑ k ∈ Finset.range L, T.φ (F k) = T.φ (fun n m => M3.fsum (fun k => F k n m) L) := by
      induction L with
      | zero => rw [Finset.sum_range_zero]; exact T.zero.symm
      | succ L ih => rw [Finset.sum_range_succ, ih, ← T.add]; rfl
    refine ⟨fun n m => M3.tsum F n m - M3.fsum (fun k => F k n m) L, fun n m hn => ?_, ?_⟩
    · beta_reduce
      rw [M3.tsum_eq hF n m (L - 1) (by omega), Nat.sub_add_cancel (by omega), sub_self]
    · rw [hp, sub_eq_iff_eq_add, ← T.add]
      congr 1
      funext n m
      simp [M3.add]
  obtain ⟨r, hr, h2⟩ := h1 L
  rw [h2]; exact T.ord _ _ hr

end Tr

/-- `F(x, x²)`. -/
def diagφ (A : Type*) [CommRing A] (F : M3.PS) : PowerSeries A :=
  PowerSeries.mk fun N => ((∑ m ∈ Finset.range (N / 2 + 1), F (N - 2 * m) m : ℤ) : A)

lemma diag_mul (A : Type*) [CommRing A] (f g : M3.PS) :
    diagφ A (M3.mul f g) = diagφ A f * diagφ A g := by
  ext N
  rw [PowerSeries.coeff_mul]
  simp only [diagφ, PowerSeries.coeff_mk, ← Int.cast_mul, ← Int.cast_sum]
  congr 1
  simp only [M3.mul, fsum_eq, Finset.sum_mul_sum]
  simp only [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p => ⟨(p.2.1 + 2 * p.2.2, N - (p.2.1 + 2 * p.2.2)), ⟨p.2.2, p.1 - p.2.2⟩⟩)
    (fun p => ⟨p.2.1 + p.2.2, ⟨p.1.1 - 2 * p.2.1, p.2.1⟩⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨M, i, j⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at h ⊢
    omega
  · rintro ⟨⟨a, b⟩, m, m'⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at h ⊢
    omega
  · rintro ⟨M, i, j⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h
    have e1 : j + (M - j) = M := by omega
    have e2 : i + 2 * j - 2 * j = i := by omega
    simp only [e1, e2]
  · rintro ⟨⟨a, b⟩, m, m'⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at h
    have e1 : a - 2 * m + 2 * m = a := by omega
    have e2 : N - a = b := by omega
    have e3 : m + m' - m = m' := by omega
    simp only [e1, e2, e3]
  · rintro ⟨M, i, j⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h
    simp only
    rw [show i + 2 * j - 2 * j = i by omega, show N - (i + 2 * j) - 2 * (M - j) = N - 2 * M - i by omega]

/-- The substitution `y = x²`. -/
def diagTr (A : Type*) [CommRing A] : Tr A where
  y := X ^ 2
  φ := diagφ A
  add f g := by
    ext N
    simp only [diagφ, M3.add, PowerSeries.coeff_mk, map_add, Finset.sum_add_distrib, Int.cast_add]
  mul := diag_mul A
  mono a c k := by
    ext N
    have h : ∀ m : ℕ, (if N - 2 * m = a ∧ m = c then k else 0) =
        if m = c then (if N - 2 * c = a then k else 0) else 0 := by
      intro m
      by_cases h : m = c
      · subst h; simp
      · simp [h]
    rw [mul_assoc, ← pow_mul, ← pow_add, ← map_intCast (PowerSeries.C (R := A)), PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow]
    simp only [diagφ, M3.mono, PowerSeries.coeff_mk, h, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs <;> first | omega | simp
  ord f N h := by
    rw [X_pow_dvd_iff]
    intro n hn
    simp only [diagφ, PowerSeries.coeff_mk]
    rw [Finset.sum_eq_zero fun m _ => h _ _ (by omega), Int.cast_zero]

/-- `y` generic: series in `x` over `A = B⟦y⟧`. -/
def genTr (B : Type*) [CommRing B] : Tr (PowerSeries B) where
  y := C X
  φ F := PowerSeries.mk fun n => PowerSeries.mk fun m => ((F n m : ℤ) : B)
  add f g := by ext n m; simp [M3.add]
  mul f g := by
    ext n m
    rw [PowerSeries.coeff_mul, map_sum, PowerSeries.coeff_mk, PowerSeries.coeff_mk, M3.mul, fsum_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, fsum_eq, Int.cast_sum]
    exact Finset.sum_congr rfl fun j _ => by simp
  mono a c k := by
    ext n m
    rw [← map_pow, mul_assoc, mul_comm (X ^ a) _, ← mul_assoc, PowerSeries.coeff_mul_X_pow',
      ← map_intCast (PowerSeries.C (R := PowerSeries B)), ← map_mul, PowerSeries.coeff_C,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk, M3.mono]
    have h : PowerSeries.coeff m ((k : PowerSeries B) * X ^ c) = if m = c then (k : B) else 0 := by
      rw [← map_intCast (PowerSeries.C (R := B)), PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      split_ifs <;> simp
    by_cases h1 : n = a
    · subst h1; simp [h]
    · rw [if_neg (by tauto)]
      split_ifs
      · omega
      · simp
      · simp
  ord f N h := by
    rw [X_pow_dvd_iff]
    intro n hn
    ext m
    simp [h n m hn]

end

end HT
#print axioms HT.Tr.tsum
#print axioms HT.diagTr
#print axioms HT.genTr
