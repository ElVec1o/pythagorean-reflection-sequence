import HTPlaces
import HTQinv
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Algebra.CharP.Algebra

/-!
# `∑ λ^k q^{e(k)}/(q;q)_k^m` and `∏ (1 - a q^n)` (Corollary 3.2, Theorem 3.5(ii), Corollary 3.6)
-/

namespace HT

open Polynomial LaurentSeries Filter

noncomputable section

/-! ### The series, over any ring -/

section Defs
variable {R : Type*} [CommRing R]

/-- `Φ = ∑_{k≥0} λ^k q^{e(k)} / (q;q)_k^m`. -/
def phi (l : R) (m : ℕ) (e : ℕ → ℕ) : PowerSeries R :=
  qsum fun k => PowerSeries.C (l ^ k) * (PowerSeries.X ^ e k * qinv R k ^ m)

/-- `∏_{n≥1} (1 - a q^n)`: the coefficient of `q^n` is that of `∏_{i=1}^{n} (1 - a q^i)`. -/
def prodS (a : R) : PowerSeries R :=
  PowerSeries.mk fun n => PowerSeries.coeff n
    (∏ i ∈ Finset.range n, (1 - PowerSeries.C a * PowerSeries.X ^ (i + 1)))

lemma eq_of_X_pow_dvd {f g : PowerSeries R} (h : ∀ L, PowerSeries.X ^ L ∣ f - g) : f = g := by
  ext n
  have := coeff_eq_zero_of_X_dvd (h (n + 1)) (Nat.lt_succ_self n)
  rwa [map_sub, sub_eq_zero] at this

/-- The partial products converge: `prodS a` is their `q`-adic limit. -/
lemma prodS_sub_dvd (a : R) (N : ℕ) : PowerSeries.X ^ (N + 1) ∣
    prodS a - ∏ i ∈ Finset.range N, (1 - PowerSeries.C a * PowerSeries.X ^ (i + 1)) := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro n hn
  rw [map_sub, prodS, PowerSeries.coeff_mk, sub_eq_zero]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 hn)
  clear hn
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [ih, ← add_assoc, Finset.prod_range_succ, mul_sub, mul_one, map_sub, eq_comm, sub_eq_self]
    refine coeff_eq_zero_of_X_dvd (k := n + d + 1) ?_ (by omega)
    exact ((dvd_refl _).mul_left _).mul_left _

lemma prodS_unique {a : R} {f : PowerSeries R} (h : ∀ N, PowerSeries.X ^ N ∣
    f - ∏ i ∈ Finset.range N, (1 - PowerSeries.C a * PowerSeries.X ^ (i + 1))) : f = prodS a :=
  eq_of_X_pow_dvd fun L => by
    have := (h L).sub ((pow_dvd_pow _ (Nat.le_succ L)).trans (prodS_sub_dvd a L))
    simpa using this

/-- The terms `(-a)^k q^{k(k-1)/2 + k(i+1)}/(q;q)_k`. -/
private def tt (a : R) (i k : ℕ) : PowerSeries R :=
  PowerSeries.C ((-a) ^ k) * (PowerSeries.X ^ (k * (k - 1) / 2 + k * (i + 1)) * qinv R k)

private lemma tt_dvd (a : R) (i k : ℕ) : PowerSeries.X ^ (k * (i + 1)) ∣ tt a i k :=
  ((pow_dvd_pow _ (Nat.le_add_left _ _)).mul_right _).mul_left _

private lemma tt_dvd' (a : R) (i k : ℕ) : PowerSeries.X ^ k ∣ tt a i k :=
  (pow_dvd_pow _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos i))).trans (tt_dvd a i k)

private lemma tri (k : ℕ) : (k + 1) * (k + 1 - 1) / 2 = k * (k - 1) / 2 + k := by
  have := Finset.sum_range_id_mul_two k
  have h2 := Finset.sum_range_id_mul_two (k + 1)
  rw [Finset.sum_range_succ] at h2
  omega

private lemma tt_step (a : R) (i k : ℕ) : tt a i (k + 1) - tt a (i + 1) (k + 1) =
    -(PowerSeries.C a * PowerSeries.X ^ (i + 1)) * tt a (i + 1) k := by
  unfold tt
  rw [← qinv_succ k, tri, pow_succ (-a), map_mul, map_neg]
  rw [show k * (k - 1) / 2 + k + (k + 1) * (i + 1) = (k * (k - 1) / 2 + k * (i + 1 + 1)) + (i + 1) by
    ring, show k * (k - 1) / 2 + k + (k + 1) * (i + 1 + 1) =
      (k * (k - 1) / 2 + k * (i + 1 + 1)) + (i + 1) + (k + 1) by ring,
    pow_add _ (_ + (i + 1)), pow_add _ _ (i + 1)]
  ring

private lemma TT_step (a : R) (i : ℕ) : qsum (tt a i) =
    (1 - PowerSeries.C a * PowerSeries.X ^ (i + 1)) * qsum (tt a (i + 1)) := by
  apply eq_of_X_pow_dvd
  intro L
  have h1 := (pow_dvd_pow _ (Nat.le_succ L)).trans (qsum_sub_dvd (tt_dvd' a i) (L + 1))
  have h2 := (pow_dvd_pow _ (Nat.le_succ L)).trans (qsum_sub_dvd (tt_dvd' a (i + 1)) (L + 1))
  have h3 := (qsum_sub_dvd (tt_dvd' a (i + 1)) L).mul_left (PowerSeries.C a * PowerSeries.X ^ (i + 1))
  have h4 : ∑ k ∈ Finset.range (L + 1), tt a i k - ∑ k ∈ Finset.range (L + 1), tt a (i + 1) k =
      -(PowerSeries.C a * PowerSeries.X ^ (i + 1)) * ∑ k ∈ Finset.range L, tt a (i + 1) k := by
    rw [← Finset.sum_sub_distrib, Finset.sum_range_succ', Finset.mul_sum]
    simp only [tt_step]
    simp [tt]
  have h5 := (h1.sub h2).add h3
  convert h5 using 1
  linear_combination h4

/-- Euler: `∏_{n≥1}(1-aq^n) = ∑_k (-a)^k q^{k(k+1)/2}/(q;q)_k`. -/
theorem prodS_eq_phi (a : R) : prodS a = phi (-a) 1 fun k => k * (k + 1) / 2 := by
  have h0 : (phi (-a) 1 fun k => k * (k + 1) / 2) = qsum (tt a 0) := by
    unfold phi tt
    congr 1
    funext k
    have := tri k
    rw [pow_one]
    congr 3
    simp only [zero_add, mul_one]
    rw [← this, mul_comm, Nat.add_sub_cancel]
  rw [h0, eq_comm]
  apply prodS_unique
  intro N
  have h1 : qsum (tt a 0) = (∏ i ∈ Finset.range N, (1 - PowerSeries.C a * PowerSeries.X ^ (i + 1))) *
      qsum (tt a N) := by
    induction N with
    | zero => simp
    | succ N ih => rw [ih, Finset.prod_range_succ, mul_assoc, ← TT_step]
  rw [h1, ← mul_sub_one]
  refine Dvd.dvd.mul_left ?_ _
  rw [PowerSeries.X_pow_dvd_iff]
  intro n hn
  rw [map_sub, qsum, PowerSeries.coeff_mk, Finset.sum_range_succ', map_add, map_sum,
    Finset.sum_eq_zero, zero_add]
  · simp [tt, qinv]
  · intro k _
    refine coeff_eq_zero_of_X_dvd (tt_dvd a N (k + 1)) ?_
    nlinarith

private def uu (a : R) (i k : ℕ) : PowerSeries R :=
  PowerSeries.C (a ^ k) * (PowerSeries.X ^ (k * (i + 1)) * qinv R k)

private lemma uu_dvd (a : R) (i k : ℕ) : PowerSeries.X ^ (k * (i + 1)) ∣ uu a i k :=
  ((dvd_refl _).mul_right _).mul_left _

private lemma uu_dvd' (a : R) (i k : ℕ) : PowerSeries.X ^ k ∣ uu a i k :=
  (pow_dvd_pow _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos i))).trans (uu_dvd a i k)

private lemma uu_step (a : R) (i k : ℕ) : uu a i (k + 1) - uu a (i + 1) (k + 1) =
    (PowerSeries.C a * PowerSeries.X ^ (i + 1)) * uu a i k := by
  unfold uu
  rw [← qinv_succ k, pow_succ a, map_mul,
    show (k + 1) * (i + 1 + 1) = k * (i + 1) + (i + 1) + (k + 1) by ring,
    show (k + 1) * (i + 1) = k * (i + 1) + (i + 1) by ring, pow_add _ (_ + (i + 1)),
    pow_add _ _ (i + 1)]
  ring

private lemma UU_step (a : R) (i : ℕ) : qsum (uu a (i + 1)) =
    (1 - PowerSeries.C a * PowerSeries.X ^ (i + 1)) * qsum (uu a i) := by
  apply eq_of_X_pow_dvd
  intro L
  have h1 := (pow_dvd_pow _ (Nat.le_succ L)).trans (qsum_sub_dvd (uu_dvd' a i) (L + 1))
  have h2 := (pow_dvd_pow _ (Nat.le_succ L)).trans (qsum_sub_dvd (uu_dvd' a (i + 1)) (L + 1))
  have h3 := (qsum_sub_dvd (uu_dvd' a i) L).mul_left (PowerSeries.C a * PowerSeries.X ^ (i + 1))
  have h4 : ∑ k ∈ Finset.range (L + 1), uu a i k - ∑ k ∈ Finset.range (L + 1), uu a (i + 1) k =
      (PowerSeries.C a * PowerSeries.X ^ (i + 1)) * ∑ k ∈ Finset.range L, uu a i k := by
    rw [← Finset.sum_sub_distrib, Finset.sum_range_succ', Finset.mul_sum]
    simp only [uu_step]
    simp [uu]
  have h5 := (h2.sub h1).add h3
  convert h5 using 1
  linear_combination -h4

/-- Euler: `∏_{n≥1}(1-aq^n) · ∑_k a^k q^k/(q;q)_k = 1`. -/
theorem prodS_mul_phi (a : R) : prodS a * phi a 1 id = 1 := by
  have h0 : phi a 1 id = qsum (uu a 0) := by
    unfold phi uu
    congr 1
    funext k
    simp
  rw [h0]
  apply eq_of_X_pow_dvd
  intro N
  have h1 : qsum (uu a N) = (∏ i ∈ Finset.range N, (1 - PowerSeries.C a * PowerSeries.X ^ (i + 1))) *
      qsum (uu a 0) := by
    induction N with
    | zero => simp
    | succ N ih => rw [UU_step, ih, Finset.prod_range_succ]; ring
  have h2 : PowerSeries.X ^ N ∣ qsum (uu a N) - 1 := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    rw [map_sub, qsum, PowerSeries.coeff_mk, Finset.sum_range_succ', map_add, map_sum,
      Finset.sum_eq_zero, zero_add]
    · simp [uu, qinv]
    · intro k _
      refine coeff_eq_zero_of_X_dvd (uu_dvd a N (k + 1)) ?_
      nlinarith
  have h3 := (((pow_dvd_pow _ (Nat.le_succ N)).trans (prodS_sub_dvd a N)).mul_right
    (qsum (uu a 0))).add h2
  convert h3 using 1
  rw [h1]; ring

lemma map_phi {S : Type*} [CommRing S] (i : R →+* S) (l : R) (m : ℕ) (e : ℕ → ℕ) :
    PowerSeries.map i (phi l m e) = phi (i l) m e := by
  rw [phi, map_qsum, phi]
  simp [map_qinv]

end Defs

/-! ### At a root place -/

section Place
variable {O V : Type*} [CommRing O] [CommRing V] [Algebra O V]

/-- Corollary 3.2 at a place: `λ = u π^e`, `e ≥ 1`. -/
theorem phi_place [IsDomain O] [CharZero O] (B : RootPlace O V) (l u : O) (e' : ℕ) (hu : IsUnit u)
    (he' : 1 ≤ e') (hl : l = u * B.π ^ e') (m : ℕ) (hm : 1 ≤ m) (e : ℕ → ℕ) (he : ∀ k, k ≤ e k) :
    Hypertranscendental (phi l m e) := by
  have key : ∀ i k, k < 2 * B.N i → ∃ g : PowerSeries V, IsUnit g ∧
      Pol (algebraMap O V) (B.c i) (m * if k < B.N i then 0 else 1)
        (PowerSeries.X ^ e k * qinv O k ^ m) g := by
    intro i k hk
    obtain ⟨g, hg, hp⟩ := B.qinv i k hk
    have h1 := (Pol.poly (ψ := algebraMap O V) (c := B.c i) (Polynomial.X ^ e k)).mul (hp.pow m)
    rw [zero_add, map_pow, xpandS_X, Polynomial.coe_pow, Polynomial.coe_X] at h1
    exact ⟨_, ((B.isUnit_x i).pow _).mul (hg.pow m), h1⟩
  refine propB B l u e' hu he' hl _ _
    (fun L => qsum_C_dvd (fun k => (pow_dvd_pow _ (he k)).mul_right _) l L) m B.N (fun i => 2 * B.N i)
    (fun i => ?_) B.tendsto_N (tendsto_atTop_mono (fun i => ?_) B.tendsto_N) ?_ ?_
  · have := B.hN i; show B.N i < 2 * B.N i; omega
  · show B.N i ≤ 2 * B.N i - B.N i; omega
  · intro i k hk
    obtain ⟨g, -, hp⟩ := key i k (by omega)
    rw [if_pos hk, mul_zero] at hp
    exact ⟨g, hp⟩
  · intro i k h1 h2
    obtain ⟨g, hg, hp⟩ := key i k h2
    rw [if_neg (by omega), mul_one] at hp
    refine ⟨g, hp, fun _ => ⟨0, hm, ?_⟩⟩
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact hg.map _

/-- The Lambert series `∑ a^k q^k/(1-q^k)` as a `q`-adic sum. -/
lemma lambert_eq_qsum {R : Type*} [CommRing R] (a : R) : lambert a =
    qsum fun k => PowerSeries.C (a ^ k) * (if k = 0 then 0 else PowerSeries.X ^ k * geom R k) := by
  ext n
  rw [lambert, PowerSeries.coeff_mk, qsum, PowerSeries.coeff_mk, map_sum]
  have h : ∀ k ∈ Finset.range (n + 1), PowerSeries.coeff n (PowerSeries.C (a ^ k) *
      (if k = 0 then 0 else PowerSeries.X ^ k * geom R k)) = if k ∈ n.divisors then a ^ k else 0 := by
    intro k _
    rw [PowerSeries.coeff_C_mul]
    by_cases h0 : k = 0
    · simp [h0]
    · have h1 : PowerSeries.X ^ k * geom R k = geomS R k := by
        rw [← one_sub_mul_geomS (by omega : 1 ≤ k), mul_right_comm, one_sub_mul_geom (by omega),
          one_mul]
      rw [if_neg h0, h1, geomS, PowerSeries.coeff_mk]
      split_ifs <;> simp
  rw [Finset.sum_congr rfl h, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext d
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => ⟨Nat.lt_succ_of_le (Nat.divisor_le h), h⟩, fun h => h.2⟩

/-- Corollary 3.6 at a place. -/
theorem lambert_place [IsDomain O] [CharZero O] (B : RootPlace O V) (l u : O) (e' : ℕ)
    (hu : IsUnit u) (he' : 1 ≤ e') (hl : l = u * B.π ^ e') : Hypertranscendental (lambert l) := by
  rw [lambert_eq_qsum]
  refine propB B l u e' hu he' hl _ _
    (fun L => qsum_C_dvd (fun k => ?_) l L) 1 B.N (fun i => 2 * B.N i)
    (fun i => ?_) B.tendsto_N (tendsto_atTop_mono (fun i => ?_) B.tendsto_N) ?_ ?_
  · split_ifs
    · exact dvd_zero _
    · exact dvd_mul_right _ _
  · have := B.hN i; show B.N i < 2 * B.N i; omega
  · show B.N i ≤ 2 * B.N i - B.N i; omega
  · intro i k hk
    by_cases h0 : k = 0
    · rw [if_pos h0]
      exact ⟨_, by simpa using Pol.poly (ψ := algebraMap O V) (c := B.c i) 0⟩
    · obtain ⟨g, -, hp⟩ := Pol.geom_reg (O := O) (ψ := algebraMap O V) (c := B.c i)
        (by omega : 1 ≤ k) (B.hcu i k fun h => by have := Nat.le_of_dvd (by omega) h; omega)
      have h1 := (Pol.poly (ψ := algebraMap O V) (c := B.c i) (Polynomial.X ^ k)).mul hp
      rw [Polynomial.coe_pow, Polynomial.coe_X] at h1
      rw [if_neg h0]
      exact ⟨_, h1⟩
  · intro i k h1 h2
    have hN := B.hN i
    rw [if_neg (by omega)]
    have hX := Pol.poly (ψ := algebraMap O V) (c := B.c i) (Polynomial.X ^ k)
    rw [Polynomial.coe_pow, Polynomial.coe_X, map_pow, xpandS_X] at hX
    by_cases h : k = B.N i
    · obtain ⟨g', hg', hp', -⟩ := Pol.geom_pole (O := O) (ψ := algebraMap O V) (c := B.c i)
        (by omega : 1 ≤ B.N i) (B.hc i) (B.hNu i)
      have h3 := hX.mul (h ▸ hp')
      rw [zero_add] at h3
      refine ⟨_, h3, fun _ => ⟨0, one_pos, ?_⟩⟩
      rw [PowerSeries.coeff_zero_eq_constantCoeff]
      exact (((B.isUnit_x i).pow _).mul hg').map _
    · obtain ⟨g, -, hp⟩ := Pol.geom_reg (O := O) (ψ := algebraMap O V) (c := B.c i)
        (by omega : 1 ≤ k) (B.hcu i k (by
          rintro ⟨t, ht⟩
          rcases t with _ | _ | t
          · omega
          · omega
          · nlinarith))
      have h3 := (hX.mul hp).weaken 1
      rw [zero_add, zero_add] at h3
      exact ⟨_, h3, fun h' => absurd h' h⟩

end Place

end

end HT

#print axioms HT.prodS_eq_phi
#print axioms HT.prodS_mul_phi
#print axioms HT.phi_place
#print axioms HT.lambert_place
