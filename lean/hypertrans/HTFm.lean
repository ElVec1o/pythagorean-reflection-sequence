import HTField

/-!
# The series `F_m = ∑_k (-2(1-q))^k q^{k²+mk}/(q;q)_{2k}`, `m ≥ -1` (Section 4, Corollary 4.4)

They are treated with a parameter `a` in place of `2`.
-/

namespace HT

open Polynomial Filter

noncomputable section

section Defs
variable {R : Type*} [CommRing R]

/-- `r_k = (-1)^k (1-q)^k q^{k²+mk}/(q;q)_{2k}`. -/
def rF (R : Type*) [CommRing R] (m : ℤ) (k : ℕ) : PowerSeries R :=
  (-1) ^ k * (1 - PowerSeries.X) ^ k * PowerSeries.X ^ ((k : ℤ) ^ 2 + m * k).toNat * qinv R (2 * k)

/-- `F_m = ∑_k a^k r_k` (`a = 2` in the paper); the terms `k ≥ 1` are summed as `k = l + 1` because
for `m = -1` the term `k = 1` has order `0`. -/
def FF (a : R) (m : ℤ) : PowerSeries R :=
  rF R m 0 + PowerSeries.C a * qsum fun l => PowerSeries.C (a ^ l) * rF R m (l + 1)

lemma rF_dvd {m : ℤ} (hm : -1 ≤ m) (l : ℕ) : PowerSeries.X ^ l ∣ rF R m (l + 1) := by
  have : l ≤ (((l + 1 : ℕ) : ℤ) ^ 2 + m * ((l + 1 : ℕ) : ℤ)).toNat := by
    rw [Int.le_toNat (by push_cast; nlinarith)]
    push_cast; nlinarith
  exact ((pow_dvd_pow _ this).mul_left _).mul_right _

lemma rF_zero (m : ℤ) : rF R m 0 = 1 := by simp [rF, qinv]

lemma FF_sum (a : R) (m : ℤ) (L : ℕ) : ∑ k ∈ Finset.range (L + 1), PowerSeries.C (a ^ k) * rF R m k =
    rF R m 0 + PowerSeries.C a * ∑ l ∈ Finset.range L, PowerSeries.C (a ^ l) * rF R m (l + 1) := by
  rw [Finset.sum_range_succ', pow_zero, map_one, one_mul, add_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pow_succ', map_mul, mul_assoc]

/-- `F_m` is the `q`-adic limit of the partial sums. -/
lemma FF_X_dvd (a : R) {m : ℤ} (hm : -1 ≤ m) (L : ℕ) :
    PowerSeries.X ^ L ∣ FF a m - ∑ k ∈ Finset.range (L + 1), PowerSeries.C (a ^ k) * rF R m k := by
  rw [FF_sum, FF, add_sub_add_left_eq_sub, ← mul_sub]
  exact (qsum_sub_dvd (fun k => (rF_dvd hm k).mul_left _) L).mul_left _

/-- ... and also the `a`-adic limit. -/
lemma FF_C_dvd (a : R) {m : ℤ} (hm : -1 ≤ m) (L : ℕ) :
    PowerSeries.C (a ^ L) ∣ FF a m - ∑ k ∈ Finset.range L, PowerSeries.C (a ^ k) * rF R m k := by
  rcases L with _ | L
  · simp
  · rw [FF_sum, FF, add_sub_add_left_eq_sub, ← mul_sub, pow_succ', map_mul]
    exact mul_dvd_mul_left _ (qsum_C_dvd (rF_dvd hm) a L)

lemma map_rF {S : Type*} [CommRing S] (i : R →+* S) (m : ℤ) (k : ℕ) :
    PowerSeries.map i (rF R m k) = rF S m k := by
  simp [rF, map_qinv]

lemma map_FF {S : Type*} [CommRing S] (i : R →+* S) (a : R) (m : ℤ) :
    PowerSeries.map i (FF a m) = FF (i a) m := by
  simp [FF, map_qsum, map_rF]

end Defs

section Place
variable {O V : Type*} [CommRing O] [CommRing V] [Algebra O V]

/-- `r_k` at a primitive `N`-th root of unity: regular for `2k < N`, a simple pole with unit residue
for `N ≤ 2k < 2N`. -/
lemma RootPlace.rF (B : RootPlace O V) (m : ℤ) (i k : ℕ) (hk : k < B.N i) :
    ∃ g : PowerSeries V, IsUnit g ∧
      Pol (algebraMap O V) (B.c i) (if 2 * k < B.N i then 0 else 1) (HT.rF O m k) g := by
  obtain ⟨g, hg, hp⟩ := B.qinv i (2 * k) (by omega)
  have h1 := (Pol.poly (ψ := algebraMap O V) (c := B.c i)
    ((-1) ^ k * (1 - Polynomial.X) ^ k * Polynomial.X ^ ((k : ℤ) ^ 2 + m * k).toNat)).mul hp
  rw [zero_add] at h1
  refine ⟨_, ?_, by simpa [HT.rF] using h1⟩
  refine IsUnit.mul ?_ hg
  simp only [xpandS_X]
  refine ((isUnit_one.neg.pow _).mul (IsUnit.pow _ ?_)).mul ((B.isUnit_x i).pow _)
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have := B.hcu i 1 (fun h => by have := Nat.dvd_one.1 h; have := B.hN i; omega)
  simpa using this

theorem FF_place [IsDomain O] [CharZero O] (B : RootPlace O V) (l u : O) (e' : ℕ) (hu : IsUnit u)
    (he' : 1 ≤ e') (hl : l = u * B.π ^ e') (m : ℤ) (hm : -1 ≤ m) : Hypertranscendental (FF l m) := by
  have hhalf : Tendsto (fun i => B.N i / 2) atTop atTop :=
    (Nat.tendsto_div_const_atTop two_ne_zero).comp B.tendsto_N
  have hN := B.hN
  refine propB B l u e' hu he' hl _ _ (FF_C_dvd l hm) 1 (fun i => (B.N i + 1) / 2) B.N
    (fun i => ?_) (tendsto_atTop_mono (fun i => ?_) hhalf)
    (tendsto_atTop_mono (fun i => ?_) hhalf) ?_ ?_
  · have := hN i; show (B.N i + 1) / 2 < B.N i; omega
  · show B.N i / 2 ≤ (B.N i + 1) / 2; omega
  · show B.N i / 2 ≤ B.N i - (B.N i + 1) / 2; omega
  · intro i k hk
    have h3 := hN i
    dsimp only at hk
    obtain ⟨g, -, hp⟩ := B.rF m i k (by omega)
    obtain ⟨t, ht⟩ := B.hodd i
    rw [if_pos (by omega)] at hp
    exact ⟨g, hp⟩
  · intro i k h1 h2
    dsimp only at h1
    obtain ⟨g, hg, hp⟩ := B.rF m i k h2
    rw [if_neg (by omega)] at hp
    refine ⟨g, hp, fun _ => ⟨0, one_pos, ?_⟩⟩
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact hg.map _

end Place

/-- `F_m` with any good parameter. -/
theorem FF_hypertranscendental {L : Type} [Field L] [CharZero L] (a : L) (ha : GoodParam a) (m : ℤ)
    (hm : -1 ≤ m) : Hypertranscendental (FF a m) := by
  refine of_places (fun {R} _ l => FF l m) (fun i l => map_FF i l m) ?_ a ha
  intro W _ _ _ _ B l h0 h1
  obtain ⟨u, e', hu, he', hl⟩ := B.exists_eq h0 h1
  exact FF_place B l u e' hu he' hl m hm

/-- **Corollary 4.4.**  For `m ≥ -1`, `F_m` satisfies no algebraic differential equation. -/
theorem Fm_hypertranscendental (L : Type) [Field L] [CharZero L] (m : ℤ) (hm : -1 ≤ m) :
    Hypertranscendental (FF (2 : L) m) := by
  have := goodParam_int (L := L) 2 (by simp) (by simp) (by simp)
  exact FF_hypertranscendental 2 (by simpa using this) m hm

end

end HT

#print axioms HT.FF_X_dvd
#print axioms HT.Fm_hypertranscendental
