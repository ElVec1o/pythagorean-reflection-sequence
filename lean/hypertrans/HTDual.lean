import HTExp
import HTRhoLoc
import HTFm

/-!
# Lemma 4.3 (`lem:Fm`): `F_m = 1 + 2 F'_m`, and `F'_m` at a root of unity of odd order `N = 2J-1`

Modulo `2^{2J-2}` one has `F'_m = a_m(s) + 2^{J-1} α_m(s)/s`.  Since `(2^{J-1}/s)² = 0` there, such expansions form
the image of the ring `W⟦s⟧[ε]`, `ε² = 0`.
-/

namespace HT

open LaurentSeries Filter Polynomial

noncomputable section

set_option linter.unusedSectionVars false

section Dual
variable {W : Type*} [CommRing W]

/-- `W⟦s⟧[ε]`, `ε² = 0`. -/
abbrev DN (W : Type*) [CommRing W] := QuadraticAlgebra (PowerSeries W) 0 0

/-- `u + v ε ↦ u(s) + p s^{-1} v(s)`, for `b ∣ p²`. -/
def thD (b p : W) (h : b ∣ p * p) : DN W →+* (Quo b)⸨X⸩ where
  toFun z := HahnSeries.ofPowerSeries ℤ _ (PowerSeries.map (mkQ b) z.re) +
    HahnSeries.single (-1) (mkQ b p) * HahnSeries.ofPowerSeries ℤ _ (PowerSeries.map (mkQ b) z.im)
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_zero' := by simp
  map_add' x y := by simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]; ring
  map_mul' x y := by
    have h2 : (HahnSeries.single (-1) (mkQ b p) : (Quo b)⸨X⸩) * HahnSeries.single (-1) (mkQ b p) = 0 := by
      rw [HahnSeries.single_mul_single, ← map_mul, mkQ_eq_zero h, map_zero]
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_add, map_mul, zero_mul, add_zero]
    linear_combination -(HahnSeries.ofPowerSeries ℤ _ (PowerSeries.map (mkQ b) x.im) *
      HahnSeries.ofPowerSeries ℤ _ (PowerSeries.map (mkQ b) y.im)) * h2

lemma thD_coeff (b p : W) (h : b ∣ p * p) (z : DN W) :
    (∀ j : ℕ, 1 < j → (thD b p h z).coeff (-(j : ℤ)) = 0) ∧
      (thD b p h z).coeff (-1) = mkQ b (p * PowerSeries.constantCoeff z.im) := by
  have h2 : ∀ (f : PowerSeries (Quo b)) (n : ℤ), n < 0 → (HahnSeries.ofPowerSeries ℤ _ f).coeff n = 0 := by
    intro f n hn
    rw [PowerSeries.coeff_coe, if_pos hn]
  have h3 : ∀ (f : PowerSeries (Quo b)) (n : ℤ), (HahnSeries.single (-1) (mkQ b p) *
      HahnSeries.ofPowerSeries ℤ _ f).coeff n = mkQ b p * (HahnSeries.ofPowerSeries ℤ _ f).coeff (n + 1) := by
    intro f n
    have := HahnSeries.coeff_single_mul_add (r := mkQ b p) (x := HahnSeries.ofPowerSeries ℤ _ f)
      (a := n + 1) (b := (-1 : ℤ))
    rwa [add_neg_cancel_right] at this
  change (∀ j : ℕ, 1 < j → (_ + _ : (Quo b)⸨X⸩).coeff _ = 0) ∧ (_ + _ : (Quo b)⸨X⸩).coeff _ = _
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [HahnSeries.coeff_add, h3, h2 _ _ (by omega), h2 _ _ (by omega), mul_zero, add_zero]
  · rw [HahnSeries.coeff_add, h3, h2 _ _ (by omega), zero_add, neg_add_cancel, PowerSeries.coeff_coe,
      if_neg (by omega), map_mul]
    simp

end Dual

section Fam
variable {R : Type*} [CommRing R]

/-- `F'_m`, `m = e - 1`: `F_m = 1 + 2 F'_m`. -/
def FP (R : Type*) [CommRing R] (e : ℕ) : PowerSeries R :=
  qsum fun l => PowerSeries.C (2 ^ l) * rF R ((e : ℤ) - 1) (l + 1)

lemma FF_eq (e : ℕ) : FF (2 : R) ((e : ℤ) - 1) = 1 + 2 * FP R e := by
  rw [FF, rF_zero, FP, map_ofNat]

lemma map_FP {S : Type*} [CommRing S] (i : R →+* S) (e : ℕ) : PowerSeries.map i (FP R e) = FP S e := by
  simp [FP, map_qsum, map_rF, map_ofNat]

lemma rF_shift (e k : ℕ) : rF R ((e : ℤ) - 1) k = PowerSeries.X ^ (e * k) * rF R ((0 : ℕ) - 1 : ℤ) k := by
  have h : ((k : ℤ) ^ 2 + ((e : ℤ) - 1) * k).toNat =
      e * k + ((k : ℤ) ^ 2 + (((0 : ℕ) : ℤ) - 1) * k).toNat := by
    have h1 : (0 : ℤ) ≤ (k : ℤ) ^ 2 + (((0 : ℕ) : ℤ) - 1) * k := by
      push_cast
      rcases k with _ | k
      · simp
      · push_cast; nlinarith
    have : (k : ℤ) ^ 2 + ((e : ℤ) - 1) * k = ((e * k : ℕ) : ℤ) + ((k : ℤ) ^ 2 + (((0 : ℕ) : ℤ) - 1) * k) := by
      push_cast; ring
    rw [this, Int.toNat_add (by positivity) h1, Int.toNat_natCast]
  rw [rF, rF, h, pow_add]; ring

/-- `(1 - q²) r_1 = -1` for `m = -1`. -/
lemma rF_one : (1 - PowerSeries.X ^ 2) * rF R ((0 : ℕ) - 1 : ℤ) 1 = -1 := by
  have h1 := qinv_succ (R := R) 1
  have h2 := qinv_succ (R := R) 0
  have h3 : qinv R 0 = 1 := by simp [qinv]
  rw [h3] at h2
  have h4 : (((1 : ℕ) : ℤ) ^ 2 + (((0 : ℕ) : ℤ) - 1) * ((1 : ℕ) : ℤ)).toNat = 0 := by simp
  rw [rF, h4]
  norm_num at h1 h2 ⊢
  linear_combination -(1 - PowerSeries.X) * h1 - h2

end Fam

section Place
variable {W : Type*} [CommRing W] [IsDomain W]

lemma pol_thD {b p : W} (h : b ∣ p * p) {c w : W} {g f : PowerSeries W} :
    (Pol (RingHom.id W) c 0 g f → Exp b c (PowerSeries.C w * g) (thD b p h ⟨PowerSeries.C w * f, 0⟩)) ∧
    (Pol (RingHom.id W) c 1 g f →
      Exp b c (PowerSeries.C (p * w) * g) (thD b p h ⟨0, PowerSeries.C w * f⟩)) := by
  have hS : ∀ f : PowerSeries W, (HahnSeries.ofPowerSeries ℤ W f).map (mkQ b) =
      HahnSeries.ofPowerSeries ℤ (Quo b) (PowerSeries.map (mkQ b) f) := by
    intro f
    ext i
    rw [HahnSeries.map_coeff, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
    split_ifs
    · exact map_zero _
    · rw [PowerSeries.coeff_map]
  constructor
  · intro H
    have h1 := (Exp.C (b := b) (c := c) w).mul (Exp.of_rel (b := b) H)
    convert h1 using 1
    simp only [Nat.cast_zero, neg_zero, HahnSeries.single_zero_one, one_mul, hS]
    change _ + _ * HahnSeries.ofPowerSeries ℤ _ (PowerSeries.map _ 0) = _
    simp
  · intro H
    have h1 := (Exp.C (b := b) (c := c) (p * w)).mul (Exp.of_rel (b := b) H)
    convert h1 using 1
    rw [map_mul_laurent, hS]
    have h5 : (HahnSeries.single (-((1 : ℕ) : ℤ)) (1 : W)).map (mkQ b) = HahnSeries.single (-1) 1 := by
      ext i
      rw [HahnSeries.map_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
      split_ifs <;> simp_all
    rw [h5]
    change HahnSeries.ofPowerSeries ℤ _ (PowerSeries.map _ 0) + _ * HahnSeries.ofPowerSeries ℤ _ _ = _
    rw [map_zero, map_zero, zero_add, map_mul, map_mul, PowerSeries.map_C, HahnSeries.ofPowerSeries_C,
      map_mul, ← mul_assoc, ← mul_assoc]
    congr 1
    rw [HahnSeries.C_apply, HahnSeries.C_apply, HahnSeries.single_mul_single, HahnSeries.single_mul_single]
    simp

lemma sum_even_rest (L : ℕ) (hL : 1 ≤ L) (z : ℕ → W) : ∃ y, ∑ k ∈ Finset.range L, 2 ^ k * z k = z 0 + 2 * y := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
  refine ⟨∑ k ∈ Finset.range L, 2 ^ k * z (k + 1), ?_⟩
  rw [Nat.succ_eq_add_one, Finset.sum_range_succ', Finset.mul_sum, pow_zero, one_mul, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **Lemma 4.3.**  Here `N = 2J - 1`, `J = n + 1`, `p = 2^n`. -/
theorem FP_place (B : RootPlace W W) (i n : ℕ) (hn : B.N i = 2 * n + 1) :
    ∃ (a α : ℕ → PowerSeries W) (g ρ : W), IsUnit ρ ∧ (1 - B.c i ^ 2) * g = -1 ∧
      (∀ e, Exp (2 ^ (2 * n)) (B.c i) (FP W e)
        (thD (2 ^ (2 * n)) (2 ^ n) (by rw [← pow_add, two_mul]) ⟨a e, α e⟩)) ∧
      (∀ e, ∃ z, PowerSeries.constantCoeff (a e) = B.c i ^ e * g + 2 * z) ∧
      ∀ e, ∃ z, PowerSeries.constantCoeff (α e) = (B.c i ^ (n + 1)) ^ e * ρ + 2 * z := by
  have hN := B.hN i
  set c := B.c i
  have H : ∀ k, ∃ g : PowerSeries W, k < B.N i → IsUnit g ∧
      Pol (RingHom.id W) c (if 2 * k < B.N i then 0 else 1) (HT.rF W ((0 : ℕ) - 1 : ℤ) k) g := by
    intro k
    by_cases hk : k < B.N i
    · obtain ⟨g, hg⟩ := B.rF ((0 : ℕ) - 1 : ℤ) i k hk
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose g hg using H
  let G : ℕ → ℕ → PowerSeries W := fun e k => (PowerSeries.C c + PowerSeries.X) ^ (e * k) * g k
  have hG : ∀ e k : ℕ, k < B.N i →
      Pol (RingHom.id W) c (if 2 * k < B.N i then 0 else 1) (HT.rF W ((e : ℤ) - 1) k) (G e k) := by
    intro e k hk
    have h1 := (Pol.poly (ψ := RingHom.id W) (c := c) (Polynomial.X ^ (e * k))).mul (hg k hk).2
    rw [zero_add, map_pow, xpandS_X, Polynomial.coe_pow, Polynomial.coe_X, ← rF_shift] at h1
    exact h1
  have hG0 : ∀ e k, PowerSeries.constantCoeff (G e k) = c ^ (e * k) * PowerSeries.constantCoeff (g k) := by
    intro e k; simp [G]
  have hpp : (2 : W) ^ (2 * n) ∣ 2 ^ n * 2 ^ n := by rw [← pow_add, two_mul]
  refine ⟨fun e => ∑ k ∈ Finset.range n, PowerSeries.C (2 ^ k) * G e (k + 1),
    fun e => ∑ k ∈ Finset.range n, PowerSeries.C (2 ^ k) * G e (n + k + 1),
    PowerSeries.constantCoeff (g 1), PowerSeries.constantCoeff (g (n + 1)), ((hg (n + 1) (by omega)).1).map _,
    ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · have h1 := (hg 1 (by omega)).2
    rw [if_pos (by omega)] at h1
    have h2 := (Pol.poly (ψ := RingHom.id W) (c := c) (1 - Polynomial.X ^ 2)).mul h1
    have h3 := Pol.poly (ψ := RingHom.id W) (c := c) (-1)
    rw [show ((1 - Polynomial.X ^ 2 : W[X]) : PowerSeries W) * HT.rF W ((0 : ℕ) - 1 : ℤ) 1 =
      ((-1 : W[X]) : PowerSeries W) by
        rw [Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_neg, Polynomial.coe_one]
        exact rF_one] at h2
    have h4 := Rel.unique h2 h3
    simp only [add_zero, Nat.cast_zero, neg_zero, HahnSeries.single_zero_one, one_mul] at h4
    have h5 := congrArg PowerSeries.constantCoeff (HahnSeries.ofPowerSeries_injective h4)
    simpa [xpandS_X] using h5
  · have h1 : PowerSeries.C ((2 : W) ^ (2 * n)) ∣ FP W e - ∑ k ∈ Finset.range (2 * n),
        PowerSeries.C (2 ^ k) * HT.rF W ((e : ℤ) - 1) (k + 1) :=
      qsum_C_dvd (rF_dvd (by omega)) 2 (2 * n)
    refine Exp.congr h1 ?_
    have h2 : (⟨∑ k ∈ Finset.range n, PowerSeries.C (2 ^ k) * G e (k + 1),
        ∑ k ∈ Finset.range n, PowerSeries.C (2 ^ k) * G e (n + k + 1)⟩ : DN W) =
        ∑ k ∈ Finset.range n, ⟨PowerSeries.C (2 ^ k) * G e (k + 1), 0⟩ +
        ∑ k ∈ Finset.range n, ⟨0, PowerSeries.C (2 ^ k) * G e (n + k + 1)⟩ := by
      have hr : ∀ (t : Finset ℕ) (f : ℕ → PowerSeries W),
          ∑ k ∈ t, (⟨f k, 0⟩ : DN W) = ⟨∑ k ∈ t, f k, 0⟩ ∧ ∑ k ∈ t, (⟨0, f k⟩ : DN W) = ⟨0, ∑ k ∈ t, f k⟩ := by
        classical
        intro t f
        induction t using Finset.induction_on with
        | empty => exact ⟨by simp; rfl, by simp; rfl⟩
        | insert k t hk ih =>
          rw [Finset.sum_insert hk, Finset.sum_insert hk, Finset.sum_insert hk, ih.1, ih.2]
          constructor <;> ext1 <;> simp
      rw [(hr _ _).1, (hr _ _).2]
      ext1 <;> simp
    have hsum : ∀ (t : Finset ℕ) (f : ℕ → PowerSeries W) (Y : ℕ → (Quo ((2 : W) ^ (2 * n)))⸨X⸩),
        (∀ k ∈ t, Exp (2 ^ (2 * n)) c (f k) (Y k)) →
        Exp (2 ^ (2 * n)) c (∑ k ∈ t, f k) (∑ k ∈ t, Y k) := by
      classical
      intro t f Y h
      induction t using Finset.induction_on with
      | empty => simpa using Exp.zero
      | insert k t hk ih =>
        rw [Finset.sum_insert hk, Finset.sum_insert hk]
        exact (h k (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [h2, map_add, map_sum, map_sum, show Finset.range (2 * n) = Finset.range (n + n) by rw [two_mul],
      Finset.sum_range_add]
    refine Exp.add (hsum _ _ _ fun k hk => ?_) (hsum _ _ _ fun k hk => ?_)
    · have hk := Finset.mem_range.1 hk
      have h3 := hG e (k + 1) (by omega)
      rw [if_pos (by omega)] at h3
      exact (pol_thD hpp).1 h3
    · have hk := Finset.mem_range.1 hk
      have h3 := hG e (n + k + 1) (by omega)
      rw [if_neg (by omega)] at h3
      rw [pow_add]
      exact (pol_thD hpp).2 h3
  · obtain ⟨y, hy⟩ := sum_even_rest n (by omega) fun k => PowerSeries.constantCoeff (G e (k + 1))
    refine ⟨y, ?_⟩
    rw [map_sum]
    simp only [map_mul, PowerSeries.constantCoeff_C]
    rw [hy, hG0]; simp
  · obtain ⟨y, hy⟩ := sum_even_rest n (by omega) fun k => PowerSeries.constantCoeff (G e (n + k + 1))
    refine ⟨y, ?_⟩
    rw [map_sum]
    simp only [map_mul, PowerSeries.constantCoeff_C]
    rw [hy, hG0, ← pow_mul, mul_comm e]

end Place

end

end HT
#print axioms HT.FP_place
