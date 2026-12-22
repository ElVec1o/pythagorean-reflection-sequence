import HKSLCluster

/-!
# The top cluster of a near relation between values of `p`

`no_relation`: if `∑ c k * p k` is bounded, `∑ |c k|` is bounded, `K` is the largest index with `c K < 0`, and `K` is large and
`Good`, there is a contradiction. The highest cluster of indices has `∑ c k lam ^ k = 0`, so its contribution is linear in
`K`; what remains is a sum of few values of `p` up to a bounded error, which `Good` excludes. This replaces the counting of
tuples of the hand proof by a condition on one index at a time.
-/

namespace HS

open Finset

/-- Sums of `n` values of `p` (`p 0 = 0`, so also of fewer). -/
def SS : ℕ → Set ℕ
  | 0 => {0}
  | n + 1 => {s | ∃ s' ∈ SS n, ∃ k, s = s' + p k}

lemma SS_succ {n s : ℕ} (h : s ∈ SS n) : s ∈ SS (n + 1) := ⟨s, h, 0, by rw [p_zero, add_zero]⟩

lemma SS_mono {m n s : ℕ} (hmn : m ≤ n) (h : s ∈ SS m) : s ∈ SS n := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact SS_succ ih

lemma SS_add {n s : ℕ} (h : s ∈ SS n) (m k : ℕ) : s + m * p k ∈ SS (n + m) := by
  induction m with
  | zero => simpa using h
  | succ m ih => exact ⟨_, ih, k, by ring⟩

lemma SS_sum (R : Finset ℕ) (e : ℕ → ℕ) : ∑ k ∈ R, e k * p k ∈ SS (∑ k ∈ R, e k) := by
  classical
  induction R using Finset.induction_on with
  | empty => exact rfl
  | insert k R hk ih => rw [sum_insert hk, sum_insert hk, add_comm (e k * p k), add_comm (e k)]; exact SS_add ih _ _

/-- No multiple `2 d K`, `1 ≤ d ≤ D`, is within `B` of 4 times a sum of `D` values of `p`. -/
def Good (D B K : ℕ) : Prop := ∀ d, 1 ≤ d → d ≤ D → ∀ s ∈ SS D, (B : ℤ) < |4 * (s : ℤ) - 2 * d * K|

lemma lin_lt_pow (a b j : ℕ) (h : a + b ≤ j) : (a * j + b : ℝ) < lam ^ j := by
  have h1 : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
  have h2 : a * j + b < 4 ^ j := by
    calc a * j + b < (j + 1) * (j + 1) := by nlinarith
      _ ≤ 2 ^ j * 2 ^ j := Nat.mul_le_mul h1 h1
      _ = 4 ^ j := by rw [← mul_pow]; norm_num
  have h3 : ((4 ^ j : ℕ) : ℝ) ≤ lam ^ j := by
    push_cast; exact pow_le_pow_left₀ (by norm_num) (by have := lam_lo; linarith) j
  have h4 : ((a * j + b : ℕ) : ℝ) < ((4 ^ j : ℕ) : ℝ) := by exact_mod_cast h2
  push_cast at h3 h4
  linarith

/-- The width of a gap. -/
def GG (D : ℕ) : ℕ := 8 * D * D
/-- The error. -/
def BB (D B L : ℕ) : ℕ := 4 * B + 2 * D * (D * GG D) + D + 4 * D * p L
/-- The threshold. -/
def KK (D B L : ℕ) : ℕ := L + D * GG D + 1 + (4 * D * D + 2 * D * (4 * B + 2 * D * (D * GG D) + 2 * D))

lemma top_zero {c : ℕ → ℤ} {T : Finset ℕ} {D B j : ℕ} (hD : ∑ k ∈ T, |c k| ≤ D) (hB : |∑ k ∈ T, c k * p k| ≤ B)
    (htop : ∀ t ∈ T, t ≤ j + D * GG D) (hgap : ∀ k ∈ T, k < j → k + GG D ≤ j) (hD0 : 0 < D)
    (hj : 4 * D * D + 2 * D * (4 * B + 2 * D * (D * GG D) + 2 * D) ≤ j) :
    ∑ k ∈ T.filter (j ≤ ·), (c k : ℝ) * lam ^ (k - j) = 0 := by
  classical
  by_contra hne
  set J := T.filter (j ≤ ·) with hJ
  set R := T.filter fun k => ¬ j ≤ k with hR
  have hl0 : (0 : ℝ) < lam := by have := lam_lo; linarith
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD0
  have hJD : ∑ k ∈ J, |c k| ≤ D := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _).trans hD
  have hRD : ∑ k ∈ R, |c k| ≤ D := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _).trans hD
  have h1 := cluster_ne hJD hne
  set Q := ∑ k ∈ J, (c k : ℝ) * lam ^ (k - j) with hQ
  -- the whole sum
  have h2 : |∑ k ∈ T, c k * w k| ≤ 4 * B + 2 * D * (j + D * GG D) + D := by
    have e : ∑ k ∈ T, c k * w k = 4 * ∑ k ∈ T, c k * p k - ∑ k ∈ T, c k * (2 * k - 1) := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by linear_combination (-c k) * p_eq k
    have h3 : |∑ k ∈ T, c k * (2 * (k : ℤ) - 1)| ≤ D * (2 * (j + D * GG D) + 1) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hD (by positivity))
      rw [sum_mul]
      refine sum_le_sum fun k hk => ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have := htop k hk
      rw [abs_le]
      constructor
      · have : (0 : ℤ) ≤ (D : ℤ) * GG D := by positivity
        omega
      · have : (k : ℤ) ≤ j + D * GG D := by exact_mod_cast this
        omega
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have : |(4 : ℤ)| = 4 := rfl
    rw [this]
    nlinarith
  have h2r : |∑ k ∈ T, (c k : ℝ) * w k| ≤ 4 * B + 2 * D * (j + D * GG D) + D := by exact_mod_cast h2
  -- the rest
  have h3 : 4 * D * |∑ k ∈ R, (c k : ℝ) * w k| ≤ lam ^ j := by
    have h4 : ∀ k ∈ R, 4 * (D : ℝ) * D * w k ≤ lam ^ j := by
      intro k hk
      rw [hR, mem_filter] at hk
      have h5 := hgap k hk.1 (by omega)
      have h6 : lam ^ k * lam ^ GG D ≤ lam ^ j := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by have := lam_lo; linarith) h5
      have h7 := lin_lt_pow 1 0 (GG D) (by
        rw [GG]; have := Nat.mul_pos hD0 hD0; nlinarith)
      have h8 : (GG D : ℝ) = 8 * D * D := by rw [GG]; push_cast; ring
      have h9 := w_le k
      have h10 : 0 < lam ^ k := pow_pos hl0 k
      have h11 : lam ^ k * (8 * D * D) ≤ lam ^ k * lam ^ GG D :=
        mul_le_mul_of_nonneg_left (by rw [← h8]; push_cast at h7; linarith) h10.le
      have h12 : (4 * (D : ℝ) * D) * w k ≤ (4 * (D : ℝ) * D) * (2 * lam ^ k) :=
        mul_le_mul_of_nonneg_left h9 (by positivity)
      linarith
    have h5 : |∑ k ∈ R, (c k : ℝ) * w k| * (4 * D * D) ≤ D * lam ^ j := by
      calc |∑ k ∈ R, (c k : ℝ) * w k| * (4 * D * D) ≤ (∑ k ∈ R, |(c k : ℝ) * w k|) * (4 * D * D) :=
            mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)
        _ = ∑ k ∈ R, |(c k : ℝ)| * (4 * D * D * w k) := by
            rw [sum_mul]; refine sum_congr rfl fun k _ => ?_
            have : (0 : ℝ) ≤ w k := by exact_mod_cast (le_trans (by norm_num) (wx_bd k).1 : (0 : ℤ) ≤ w k)
            rw [abs_mul, abs_of_nonneg this]; ring
        _ ≤ ∑ k ∈ R, |(c k : ℝ)| * lam ^ j := sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (h4 k hk) (abs_nonneg _)
        _ = (∑ k ∈ R, |(c k : ℝ)|) * lam ^ j := by rw [sum_mul]
        _ ≤ D * lam ^ j := mul_le_mul_of_nonneg_right (by exact_mod_cast hRD) (pow_pos hl0 j).le
    refine le_of_mul_le_mul_left ?_ hDr
    linarith
  -- the cluster
  have h4 : ∑ k ∈ J, (c k : ℝ) * w k = (1 / 2 + rt / 3) * (lam ^ j * Q) + (1 / 2 - rt / 3) * ∑ k ∈ J, (c k : ℝ) * mu ^ k := by
    rw [hQ, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    rw [hJ, mem_filter] at hk
    have : lam ^ k = lam ^ j * lam ^ (k - j) := by rw [← pow_add, Nat.add_sub_cancel' hk.2]
    rw [(wx_real k).1, this]; ring
  have h5 : |∑ k ∈ J, (c k : ℝ) * mu ^ k| ≤ D := by
    have h0 : ((∑ k ∈ J, |c k| : ℤ) : ℝ) ≤ D := by exact_mod_cast hJD
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ h0)
    push_cast
    refine sum_le_sum fun k _ => ?_
    rw [abs_mul, abs_of_pos (pow_pos mu_lo _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ mu_lo.le mu_hi.le)
  have h6 : ∑ k ∈ T, (c k : ℝ) * w k = ∑ k ∈ J, (c k : ℝ) * w k + ∑ k ∈ R, (c k : ℝ) * w k :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  have h7 : lam ^ j * |Q| ≤ |∑ k ∈ T, (c k : ℝ) * w k| + |∑ k ∈ R, (c k : ℝ) * w k| + D := by
    have a1 := rt_lo
    have a2 := rt_hi
    have e : (1 / 2 + rt / 3) * (lam ^ j * Q) = ∑ k ∈ T, (c k : ℝ) * w k - ∑ k ∈ R, (c k : ℝ) * w k -
        (1 / 2 - rt / 3) * ∑ k ∈ J, (c k : ℝ) * mu ^ k := by rw [h6, h4]; ring
    have e2 : |(1 / 2 - rt / 3) * ∑ k ∈ J, (c k : ℝ) * mu ^ k| ≤ D := by
      rw [abs_mul]
      have : |1 / 2 - rt / 3| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      calc _ ≤ 1 * (D : ℝ) := mul_le_mul this h5 (abs_nonneg _) (by norm_num)
        _ = D := one_mul _
    have e3 : lam ^ j * |Q| ≤ |(1 / 2 + rt / 3) * (lam ^ j * Q)| := by
      rw [abs_mul, abs_mul, abs_of_pos (pow_pos hl0 j), abs_of_pos (by linarith : 0 < 1 / 2 + rt / 3)]
      exact le_mul_of_one_le_left (mul_nonneg (pow_pos hl0 j).le (abs_nonneg _)) (by linarith)
    rw [e] at e3
    have e4 := abs_sub (∑ k ∈ T, (c k : ℝ) * w k - ∑ k ∈ R, (c k : ℝ) * w k)
      ((1 / 2 - rt / 3) * ∑ k ∈ J, (c k : ℝ) * mu ^ k)
    have e5 := abs_sub (∑ k ∈ T, (c k : ℝ) * w k) (∑ k ∈ R, (c k : ℝ) * w k)
    linarith
  -- comparison
  have h8 := lin_lt_pow _ _ _ hj
  have h9 : lam ^ j ≤ D * (lam ^ j * |Q|) := by
    have := mul_le_mul_of_nonneg_left h1 (pow_pos hl0 j).le
    linarith
  have h10 := mul_le_mul_of_nonneg_left h7 hDr.le
  have h11 := mul_le_mul_of_nonneg_left h2r hDr.le
  push_cast at h8
  have hX := pow_pos hl0 j
  linarith

/-- **No relation with a good largest negative index.** -/
theorem no_relation {c : ℕ → ℤ} {T : Finset ℕ} {D B L K : ℕ} (hD : ∑ k ∈ T, |c k| ≤ D) (hB : |∑ k ∈ T, c k * p k| ≤ B)
    (h0 : ∀ k ∈ T, c k ≠ 0) (hK : K ∈ T) (hneg : ∀ k ∈ T, c k < 0 → k = K ∨ k ≤ L) (hKL : KK D B L ≤ K)
    (hg : Good D (BB D B L) K) : False := by
  classical
  have hcard : T.card ≤ D := by
    have : ((T.card : ℕ) : ℤ) ≤ D := by
      refine le_trans ?_ hD
      rw [card_eq_sum_ones, Nat.cast_sum]
      exact sum_le_sum fun k hk => by have := Int.one_le_abs (h0 k hk); push_cast; exact this
    exact_mod_cast this
  have hD0 : 0 < D := lt_of_lt_of_le (card_pos.2 ⟨K, hK⟩) hcard
  obtain ⟨j, hjT, htop, hgap⟩ := exists_gap (GG D) D T ⟨K, hK⟩ hcard
  have hKj := htop K hK
  have hLj : L < j ∧ 4 * D * D + 2 * D * (4 * B + 2 * D * (D * GG D) + 2 * D) ≤ j := by
    rw [KK] at hKL; constructor <;> omega
  have hz := top_zero hD hB htop hgap hD0 hLj.2
  set J := T.filter (j ≤ ·) with hJ
  set R := T.filter fun k => ¬ j ≤ k with hR
  have hJm : ∀ k ∈ J, k ∈ T ∧ j ≤ k := fun k hk => mem_filter.1 hk
  have hjJ : j ∈ J := mem_filter.2 ⟨hjT, le_rfl⟩
  have hl0 : (0 : ℝ) < lam := by have := lam_lo; linarith
  -- the cluster contains `K` with a negative coefficient
  have hKJ : K ∈ J ∧ c K < 0 := by
    by_contra hcon
    have hpos : ∀ k ∈ J, 0 < (c k : ℝ) * lam ^ (k - j) := by
      intro k hk
      have h1 := hJm k hk
      have h2 : 0 < c k := by
        rcases lt_trichotomy (c k) 0 with h | h | h
        · rcases hneg k h1.1 h with rfl | h3
          · exact absurd ⟨hk, h⟩ hcon
          · omega
        · exact absurd h (h0 k h1.1)
        · exact h
      exact mul_pos (by exact_mod_cast h2) (pow_pos hl0 _)
    exact absurd hz (sum_pos hpos ⟨j, hjJ⟩).ne'
  obtain ⟨hs, hw⟩ := cluster_zero (fun k hk => (hJm k hk).2) hz hKJ.1 hKJ.2 (fun k hk hne => by
    by_contra hcon
    rcases hneg k (hJm k hk).1 (not_le.1 hcon) with h | h
    · exact hne h
    · have := (hJm k hk).2; omega)
  have hJD : ∑ k ∈ J, |c k| ≤ D := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _).trans hD
  have hRD : ∑ k ∈ R, |c k| ≤ D := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _).trans hD
  have hdD : -∑ k ∈ J, c k ≤ D := by
    refine le_trans ?_ hJD
    rw [← sum_neg_distrib]
    exact sum_le_sum fun k _ => neg_le_abs _
  -- the cluster is linear in `K`
  have h1 : |4 * ∑ k ∈ J, c k * p k - 2 * (∑ k ∈ J, c k) * K| ≤ 2 * D * (D * GG D) + D := by
    have e : 4 * ∑ k ∈ J, c k * p k - 2 * (∑ k ∈ J, c k) * K = ∑ k ∈ J, c k * (2 * ((k : ℤ) - K) - 1) := by
      have e1 : ∑ k ∈ J, c k * (2 * ((k : ℤ) - K) - 1) = 4 * ∑ k ∈ J, c k * p k - ∑ k ∈ J, c k * w k -
          2 * (∑ k ∈ J, c k) * K := by
        rw [mul_sum, mul_sum, sum_mul, ← sum_sub_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun k _ => by linear_combination (-c k) * p_eq k
      rw [e1, hw]; ring
    rw [e]
    have : (2 * D * (D * GG D) + D : ℤ) = D * (2 * (D * GG D) + 1) := by ring
    rw [this]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hJD (by positivity)))
    rw [sum_mul]
    refine sum_le_sum fun k hk => ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have a1 := (hJm k hk).2
    have a2 := htop k (hJm k hk).1
    have a3 := (hJm K hKJ.1).2
    have a2' : (k : ℤ) ≤ j + D * GG D := by exact_mod_cast a2
    have a4' : (K : ℤ) ≤ j + D * GG D := by exact_mod_cast hKj
    rw [abs_le]; constructor <;> omega
  -- the rest
  set e : ℕ → ℕ := fun k => (c k).toNat with he
  have h2 : ∑ k ∈ R, e k * p k ∈ SS D := by
    refine SS_mono ?_ (SS_sum R e)
    have : ((∑ k ∈ R, e k : ℕ) : ℤ) ≤ D := by
      refine le_trans ?_ hRD
      push_cast
      refine sum_le_sum fun k _ => ?_
      rw [he]; simp only [Int.toNat_eq_max, max_le_iff]
      exact ⟨le_abs_self _, abs_nonneg _⟩
    exact_mod_cast this
  have h3 : |∑ k ∈ R, c k * p k - ((∑ k ∈ R, e k * p k : ℕ) : ℤ)| ≤ D * p L := by
    push_cast
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hRD (by positivity)))
    rw [sum_mul]
    refine sum_le_sum fun k hk => ?_
    rw [hR, mem_filter] at hk
    rcases le_or_gt 0 (c k) with h | h
    · have : ((e k : ℕ) : ℤ) = c k := Int.toNat_of_nonneg h
      rw [this, sub_self, abs_zero]; positivity
    · have : e k = 0 := Int.toNat_of_nonpos h.le
      rw [this, Nat.cast_zero, zero_mul, sub_zero, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rcases hneg k hk.1 h with rfl | h4
      · exact absurd (hJm _ hKJ.1).2 hk.2
      · rw [Nat.abs_cast]; exact_mod_cast p_strictMono.monotone h4
  have h4 : ∑ k ∈ T, c k * p k = ∑ k ∈ J, c k * p k + ∑ k ∈ R, c k * p k :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = -∑ k ∈ J, c k := ⟨(-∑ k ∈ J, c k).toNat, Int.toNat_of_nonneg (by omega)⟩
  have h5 := hg d (by omega) (by omega) _ h2
  rw [h4] at hB
  rw [show ∑ k ∈ J, c k = -(d : ℤ) by omega] at h1
  rw [abs_le] at hB h1 h3
  rw [lt_abs, BB] at h5
  push_cast at h5 hB h1 h3
  rcases h5 with h5 | h5 <;> nlinarith

end HS

#print axioms HS.no_relation
