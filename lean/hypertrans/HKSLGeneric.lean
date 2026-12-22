import HKSLTop
import HKSLParity
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The values of `p` are generic

`exists_good`: every residue class contains arbitrarily large good indices, by counting (sums of `D` values of `p` have
at most logarithmic density). `generic_p`: the hypothesis of `parity_generic`. `ht_of_p`: a series over `ℤ` with odd
coefficients exactly at the `p k`, `k ≥ 1`, is hypertranscendental.
-/

namespace HS

open Finset Filter HT HK

/-- Sums of `n` values `p k`, `k ≤ M`. -/
def SF (M : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | n + 1 => image₂ (fun s k => s + p k) (SF M n) (range (M + 1))

lemma card_SF (M n : ℕ) : (SF M n).card ≤ (M + 1) ^ n := by
  induction n with
  | zero => simp [SF]
  | succ n ih =>
    refine (card_image₂_le _ _ _).trans ?_
    rw [card_range, pow_succ]; exact Nat.mul_le_mul_right _ ih

lemma mem_SF {M n s : ℕ} (hs : s ∈ SS n) (hM : s < 2 ^ M) : s ∈ SF M n := by
  induction n generalizing s with
  | zero => exact mem_singleton.2 hs
  | succ n ih =>
    obtain ⟨s', hs', k, rfl⟩ := hs
    refine mem_image₂.2 ⟨s', ih hs' (by omega), k, ?_, rfl⟩
    have h1 := p_lower k
    have h2 : 2 ^ k ≤ 2 ^ M := by omega
    have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 h2
    exact mem_range.2 (by omega)

lemma exists_big (A c D : ℕ) : ∃ m, A * (m + c + 1) ^ D < 2 ^ m := by
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt D (one_lt_two (α := ℝ))
  have h2 : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ D / 2 ^ n < 1 / ((A + 1) * 2 ^ (c + 1)) :=
    h1.eventually (gt_mem_nhds (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.1 h2
  refine ⟨N, ?_⟩
  have h3 := hN (N + c + 1) (by omega)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h3
  have h4 : ((A + 1) * (N + c + 1) ^ D * 2 ^ (c + 1) : ℝ) < 2 ^ N * 2 ^ (c + 1) := by
    rw [← pow_add, ← add_assoc]; push_cast at h3; linarith
  have h5 : ((A + 1) * (N + c + 1) ^ D : ℝ) < 2 ^ N := lt_of_mul_lt_mul_right h4 (by positivity)
  have h6 : (A + 1) * (N + c + 1) ^ D < 2 ^ N := by exact_mod_cast h5
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) h6

/-- Good indices in a progression. -/
theorem exists_good (D B a t : ℕ) (ht : 0 < t) : ∃ i, Good D B (a + t * i) := by
  classical
  by_contra hcon
  push Not at hcon
  have hbad : ∀ i, ∃ d s, 1 ≤ d ∧ d ≤ D ∧ s ∈ SS D ∧ |4 * (s : ℤ) - 2 * d * (a + t * i : ℕ)| ≤ B := by
    intro i
    have := hcon i
    rw [Good] at this
    push Not at this
    obtain ⟨d, h1, h2, s, h3, h4⟩ := this
    exact ⟨d, s, h1, h2, h3, h4⟩
  choose d s h1 h2 h3 h4 using hbad
  set c := B + 2 * D * (a + t) + 1 with hc
  obtain ⟨m, hm⟩ := exists_big (D * (2 * B + 1)) c D
  let f : ℕ → ℕ × ℕ × ℕ := fun i => (d i - 1, (4 * (s i : ℤ) - 2 * d i * (a + t * i : ℕ) + B).toNat, s i)
  have hmap : ∀ i ∈ range (2 ^ m), f i ∈ range D ×ˢ range (2 * B + 1) ×ˢ SF (m + c) D := by
    intro i hi
    rw [mem_range] at hi
    have a4 := abs_le.1 (h4 i)
    refine mem_product.2 ⟨mem_range.2 ?_, mem_product.2 ⟨mem_range.2 ?_, mem_SF (h3 i) ?_⟩⟩
    · have := h1 i; have := h2 i
      change d i - 1 < D; omega
    · change (4 * (s i : ℤ) - 2 * d i * (a + t * i : ℕ) + B).toNat < _
      omega
    · change s i < _
      have e1 : 4 * s i ≤ B + 2 * d i * (a + t * i) := by
        have : (4 * (s i : ℤ)) ≤ B + 2 * d i * (a + t * i : ℕ) := by linarith [a4.2]
        exact_mod_cast this
      have e2 : 2 * d i * (a + t * i) ≤ 2 * D * ((a + t) * 2 ^ m) := by
        refine Nat.mul_le_mul (Nat.mul_le_mul_left _ (h2 i)) ?_
        have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        nlinarith
      have e3 : B + 2 * D * ((a + t) * 2 ^ m) < c * 2 ^ m := by
        have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        rw [hc]; nlinarith
      have e4 : c * 2 ^ m ≤ 2 ^ (m + c) := by
        rw [pow_add, mul_comm]; exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
      omega
  have hinj : Set.InjOn f (range (2 ^ m)) := by
    intro i _ i' _ h
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨e1, e2, e3⟩ := h
    have b1 := h1 i; have b2 := h1 i'
    have ed : d i = d i' := by omega
    have a1 := abs_le.1 (h4 i)
    have a2 := abs_le.1 (h4 i')
    rw [← ed, ← e3] at e2 a2
    have e4 : 2 * (d i : ℤ) * (a + t * i : ℕ) = 2 * d i * (a + t * i' : ℕ) := by omega
    have e5 : (2 * (d i : ℤ)) ≠ 0 := by omega
    have e6 := mul_left_cancel₀ e5 e4
    have e7 : a + t * i = a + t * i' := by exact_mod_cast e6
    exact Nat.eq_of_mul_eq_mul_left ht (by omega)
  have h5 := card_le_card_of_injOn f hmap hinj
  rw [card_range, card_product, card_product, card_range, card_range] at h5
  have h6 := card_SF (m + c) D
  have h7 : D * ((2 * B + 1) * (SF (m + c) D).card) ≤ D * (2 * B + 1) * (m + c + 1) ^ D := by
    rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h6)
  omega

lemma exists_index (D B V : ℕ) (j L : ℕ) : ∃ K, L < K ∧ B ≤ K ∧ KK D B L ≤ K ∧ Good D (BB D B L) K ∧
    (2 ^ V : ℤ) ∣ (p K : ℤ) - j := by
  obtain ⟨a, ha⟩ := p_residue V j
  set N := L + 1 + B + KK D B L with hN
  obtain ⟨i, hi⟩ := exists_good D (BB D B L) (a + 2 ^ (V + 1) * N) (2 ^ (V + 1)) (by positivity)
  have h1 : N ≤ 2 ^ (V + 1) * N := Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨_, by omega, by omega, by omega, hi, ?_⟩
  have := ha (N + i)
  rwa [show a + 2 ^ (V + 1) * (N + i) = a + 2 ^ (V + 1) * N + 2 ^ (V + 1) * i by ring] at this

/-- The set of the `p k`, `k ≥ 1`. -/
def Op : Set ℕ := {n | ∃ k, 1 ≤ k ∧ n = p k}

lemma wt_mapDomain_p (ν : ℕ →₀ ℕ) : wt (ν.mapDomain p) = ∑ k ∈ ν.support, ν k * p k := by
  rw [wt, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; rw [add_smul])]
  rfl

theorem generic_p : Generic Op := by
  classical
  intro C D V
  choose g g1 g2 g3 g4 g5 using exists_index (2 * D) C V
  let κ : ℕ → ℕ := fun n => Nat.rec (g 0 0) (fun j r => g (j + 1) r) n
  have k0 : κ 0 = g 0 0 := rfl
  have ks : ∀ j, κ (j + 1) = g (j + 1) (κ j) := fun _ => rfl
  have kmono : StrictMono κ := strictMono_nat_of_lt_succ fun j => by rw [ks]; exact g1 _ _
  have kpos : ∀ j, 1 ≤ κ j ∧ C ≤ κ j ∧ (2 ^ V : ℤ) ∣ (p (κ j) : ℤ) - j := by
    intro j
    rcases j with _ | j
    · exact ⟨by rw [k0]; have := g1 0 0; omega, g2 _ _, g5 _ _⟩
    · exact ⟨by rw [ks]; have := g1 (j + 1) (κ j); omega, g2 _ _, g5 _ _⟩
  -- the previous index
  have kprev : ∀ j, ∃ L, (∀ i, i < j → κ i ≤ L) ∧ KK (2 * D) C L ≤ κ j ∧ Good (2 * D) (BB (2 * D) C L) (κ j) := by
    intro j
    rcases j with _ | j
    · exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero _), g3 _ _, g4 _ _⟩
    · exact ⟨κ j, fun i hi => kmono.monotone (Nat.lt_succ_iff.1 hi), g3 _ _, g4 _ _⟩
  have hinj : Function.Injective fun j => p (κ j) := (p_strictMono.comp kmono).injective
  refine ⟨fun j => p (κ j), hinj, fun j => (kpos j).2.2, fun j => ⟨⟨κ j, (kpos j).1, rfl⟩, ?_⟩, ?_⟩
  · change C < p (κ j)
    have h1 := (kpos j).1
    have h2 := (kpos j).2.1
    have h3 : κ j < p (κ j) := by
      have : ∀ k, 1 ≤ k → k < p k := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => have h4 := p_eq 1; rw [w_succ, w_zero, x_zero] at h4; push_cast at h4; omega
        | succ k _ ih => have := p_lt_succ k; omega
      exact this _ h1
    omega
  intro ν₀ ν c c' hν hd0 hd hc hc' hwt hne
  by_contra hcon
  -- pass to indices
  set ν' := ν.comapDomain p p_strictMono.injective.injOn with hν'
  have e1 : ν'.mapDomain p = ν := by
    refine Finsupp.mapDomain_comapDomain p p_strictMono.injective ν fun j hj => ?_
    obtain ⟨k, _, rfl⟩ := hν j hj
    exact ⟨k, rfl⟩
  set μ' := ν₀.mapDomain κ with hμ'
  have e2 : μ'.mapDomain p = ν₀.mapDomain fun j => p (κ j) := (Finsupp.mapDomain_comp).symm
  have d1 : ν'.degree = ν.degree := by rw [← e1, Finsupp.degree_mapDomain]
  have d2 : μ'.degree = ν₀.degree := by rw [hμ', Finsupp.degree_mapDomain]
  rw [← e1, ← e2, wt_mapDomain_p, wt_mapDomain_p] at hwt
  have hne' : ν' ≠ μ' := fun h => hne (by rw [← e1, h, e2])
  let c₀ : ℕ → ℤ := fun k => (ν' k : ℤ) - μ' k
  set U := ν'.support ∪ μ'.support with hU
  set T := U.filter fun k => c₀ k ≠ 0 with hT
  have sν : ∀ F : ℕ → ℤ, ∑ k ∈ ν'.support, (ν' k : ℤ) * F k = ∑ k ∈ U, (ν' k : ℤ) * F k := fun F =>
    sum_subset subset_union_left fun k _ hk => by rw [Finsupp.notMem_support_iff.1 hk]; simp
  have sμ : ∀ F : ℕ → ℤ, ∑ k ∈ μ'.support, (μ' k : ℤ) * F k = ∑ k ∈ U, (μ' k : ℤ) * F k := fun F =>
    sum_subset subset_union_right fun k _ hk => by rw [Finsupp.notMem_support_iff.1 hk]; simp
  have dν : (ν'.degree : ℤ) = ∑ k ∈ U, (ν' k : ℤ) := by
    have := sν fun _ => 1
    simp only [mul_one] at this
    rw [← this, Finsupp.degree_apply]; push_cast; rfl
  have dμ : (μ'.degree : ℤ) = ∑ k ∈ U, (μ' k : ℤ) := by
    have := sμ fun _ => 1
    simp only [mul_one] at this
    rw [← this, Finsupp.degree_apply]; push_cast; rfl
  have sT : ∀ F : ℕ → ℤ, ∑ k ∈ T, c₀ k * F k = ∑ k ∈ U, c₀ k * F k := fun F =>
    sum_filter_of_ne fun k _ h => left_ne_zero_of_mul h
  have hTne : T.Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    apply hne'
    ext k
    by_contra hk
    have : k ∈ T := by
      refine mem_filter.2 ⟨?_, fun h => hk (by simp only [c₀] at h; omega)⟩
      rw [hU, mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
      omega
    rw [h0] at this; exact absurd this (notMem_empty _)
  have hD : ∑ k ∈ T, |c₀ k| ≤ (2 * D : ℕ) := by
    calc ∑ k ∈ T, |c₀ k| ≤ ∑ k ∈ U, |c₀ k| := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
      _ ≤ ∑ k ∈ U, ((ν' k : ℤ) + μ' k) := sum_le_sum fun k _ => by
          simp only [c₀]; rw [abs_le]; constructor <;> omega
      _ = (ν'.degree : ℤ) + μ'.degree := by rw [sum_add_distrib, dν, dμ]
      _ ≤ _ := by rw [d1, d2]; push_cast; omega
  have hB : |∑ k ∈ T, c₀ k * p k| ≤ C := by
    have h1 : ∑ k ∈ T, c₀ k * (p k : ℤ) = (c' : ℤ) - c := by
      rw [sT fun k => p k]
      simp only [c₀, sub_mul]
      rw [sum_sub_distrib, ← sν, ← sμ]
      have : ((c + ∑ k ∈ ν'.support, ν' k * p k : ℕ) : ℤ) = ((c' + ∑ k ∈ μ'.support, μ' k * p k : ℕ) : ℤ) := by rw [hwt]
      push_cast at this
      linarith
    rw [h1, abs_le]; constructor <;> omega
  -- a negative coefficient
  have hnegex : ∃ k ∈ T, c₀ k < 0 := by
    by_contra h0
    push Not at h0
    have h1 : 0 < ∑ k ∈ T, c₀ k := sum_pos (fun k hk => lt_of_le_of_ne (h0 k hk) (mem_filter.1 hk).2.symm) hTne
    have h2 := sT fun _ => 1
    simp only [mul_one] at h2
    rw [h2] at h1
    simp only [c₀] at h1
    rw [sum_sub_distrib, ← dν, ← dμ, d1, d2] at h1
    omega
  have hform : ∀ k ∈ T, c₀ k < 0 → ∃ i, k = κ i := by
    intro k _ hk
    have h1 : μ' k ≠ 0 := by simp only [c₀] at hk; omega
    rw [hμ', ← Finsupp.mem_support_iff, Finsupp.mapDomain_support_of_injective kmono.injective, mem_image] at h1
    obtain ⟨i, _, hi⟩ := h1
    exact ⟨i, hi.symm⟩
  set N := T.filter fun k => c₀ k < 0 with hN
  have hNne : N.Nonempty := by obtain ⟨k, h1, h2⟩ := hnegex; exact ⟨k, mem_filter.2 ⟨h1, h2⟩⟩
  have hmem := mem_filter.1 (N.max'_mem hNne)
  obtain ⟨j, hj⟩ := hform _ hmem.1 hmem.2
  obtain ⟨L, hL1, hL2, hL3⟩ := kprev j
  refine no_relation (c := c₀) (T := T) (K := κ j) hD hB (fun k hk => (mem_filter.1 hk).2) (hj ▸ hmem.1) ?_ hL2 hL3
  intro k hk hk0
  obtain ⟨i, rfl⟩ := hform k hk hk0
  have h1 : κ i ≤ κ j := hj ▸ N.le_max' _ (mem_filter.2 ⟨hk, hk0⟩)
  rcases lt_or_eq_of_le (kmono.le_iff_le.1 h1) with h2 | h2
  · exact Or.inr (hL1 i h2)
  · exact Or.inl (by rw [h2])

/-- **The parity lemma for the sequence `p`.** -/
theorem ht_of_p {u : PowerSeries ℤ} (h : ∀ n, ¬ (2 : ℤ) ∣ PowerSeries.coeff n u ↔ n ∈ Op) : Hypertranscendental u := by
  have : {n | ¬ (2 : ℤ) ∣ PowerSeries.coeff n u} = Op := Set.ext h
  exact parity_generic (by rw [this]; exact generic_p)

end HS

#print axioms HS.ht_of_p
