/-
DevKerQuad.lean  --  Mathlib-free (Lean core v4.13.0).  Imports DevKer, DevQuad.

For μ = c t² − e t + c (any integers c, e, e may be negative) with
  μ(1) = 2c − e ≠ 0   and   c or e odd,
the set `Mq c e` of multiples μ·m (m ∈ Λ) satisfies all the properties `IdealM` of DevKer:
* `Mq_act`: stable under L (μ is palindromic);
* `Mq_dop` (D1): (1 − t⁻¹)A ∈ μΛ ⇒ A ∈ μΛ.  Proof: write m = (1 − t⁻¹)T with T the tail sums
  of m; then (1 − t⁻¹)(μT − A) = 0, so μT = A, and comparing far-left coefficients gives
  μ(1)·(Σ m) = 0, so T is finitely supported;
* `Mq_half` (D2): 2b ∈ μΛ ⇒ b ∈ μΛ.  Proof: if μm ≡ 0 mod 2 and m had an odd coefficient,
  look at the least odd coefficient (c odd) or at any odd coefficient (c even, e odd).
  This is Gauss's lemma at the prime 2, which is all the draft's proof needs of it.
`Mq_ideal` packages them.  For thm:quad (coprime c ≥ 2, 0 < e < 2c, sign ±) the hypotheses
hold: 2c ∓ e ≠ 0 since 0 < e < 2c, and c, e are not both even since they are coprime.
-/
import DevKer
import DevQuad

namespace Dev

theorem fin_zero : FinSupp (fun _ => 0) := ⟨0, fun _ hk => absurd rfl hk⟩

theorem fin_add {a b : Int → Int} (ha : FinSupp a) (hb : FinSupp b) :
    FinSupp (fun j => a j + b j) := by
  obtain ⟨N, hN⟩ := ha; obtain ⟨N', hN'⟩ := hb
  refine ⟨N + N', fun k hk => ?_⟩
  by_cases h : a k = 0
  · have := hN' k (by intro h0; apply hk; show a k + b k = 0; omega); omega
  · have := hN k h; omega

theorem fin_neg {a : Int → Int} (ha : FinSupp a) : FinSupp (fun j => -a j) := by
  obtain ⟨N, hN⟩ := ha
  exact ⟨N, fun k hk => hN k (by intro h0; apply hk; show -a k = 0; omega)⟩

/-- stability under the action of L -/
theorem Mq_act (c e : Int) (l : LEl) (P : Int → Int) (hP : Mq c e P) : Mq c e (act l P) := by
  obtain ⟨m, hm, hPm⟩ := hP
  rcases l with ⟨n, k, r⟩
  cases r
  · have hsg : (if n then (-1 : Int) else 1) = 1 ∨ (if n then (-1 : Int) else 1) = -1 := by
      cases n <;> simp
    refine ⟨fun i => (if n then (-1 : Int) else 1) * m (i - k), (fin_shift hm k _ hsg).1,
      fun j => ?_⟩
    show (if n then -P (j - k) else P (j - k)) = _
    rw [hPm]; unfold muMul
    rw [fun_arg (A := m) (show j - k - 1 = j - 1 - k by omega),
      fun_arg (A := m) (show j - k - 2 = j - 2 - k by omega)]
    cases n <;> simp [Int.mul_neg, Int.neg_mul] <;> omega
  · have hsg : (if n then (-1 : Int) else 1) = 1 ∨ (if n then (-1 : Int) else 1) = -1 := by
      cases n <;> simp
    refine ⟨fun i => (if n then (-1 : Int) else 1) * m ((k - 1) - 1 - i),
      (fin_shift hm (k - 1) _ hsg).2, fun j => ?_⟩
    show (if n then -P (k - j) else P (k - j)) = _
    rw [hPm]; unfold muMul
    rw [fun_arg (A := m) (show k - j = k - 1 - 1 - (j - 2) by omega),
      fun_arg (A := m) (show k - j - 1 = k - 1 - 1 - (j - 1) by omega),
      fun_arg (A := m) (show k - j - 2 = k - 1 - 1 - j by omega)]
    cases n <;> simp [Int.mul_neg, Int.neg_mul] <;> omega

/-! ## (D1): division by 1 − t⁻¹ -/

theorem const_of_step {X : Int → Int} (h : ∀ j, X j = X (j + 1)) (j : Int) :
    ∀ n : Nat, X j = X (j + n)
  | 0 => by simp
  | n + 1 => by
    rw [const_of_step h j n, h (j + n)]
    exact fun_arg (by push_cast; omega)

theorem Mq_dop {c e : Int} (h1 : e ≠ 2 * c) (A : Int → Int) (hA : FinSupp A)
    (hD : Mq c e (Dop A)) : Mq c e A := by
  obtain ⟨m, hm, hDm⟩ := hD
  obtain ⟨N, hN⟩ := hm
  obtain ⟨NA, hNA⟩ := hA
  have hm0 : ∀ j, (j < -(N : Int) ∨ (N : Int) < j) → m j = 0 := fun j hj =>
    Classical.byContradiction fun h => by have := hN j h; omega
  have hA0 : ∀ j, (j < -(NA : Int) ∨ (NA : Int) < j) → A j = 0 := fun j hj =>
    Classical.byContradiction fun h => by have := hNA j h; omega
  -- tail sums
  obtain ⟨T, hT⟩ : ∃ T : Int → Int, ∀ j, T j = if j ≤ N then sumI m j (N + 1 - j).toNat else 0 :=
    ⟨_, fun _ => rfl⟩
  have hTm : ∀ j, m j = T j - T (j + 1) := by
    intro j
    rw [hT j, hT (j + 1)]
    by_cases hj : j + 1 ≤ N
    · rw [if_pos (show j ≤ (N : Int) by omega), if_pos hj,
        show (N + 1 - j).toNat = (N + 1 - (j + 1)).toNat + 1 by omega, sumI_succ_left]
      omega
    · by_cases hj' : j ≤ N
      · rw [if_pos hj', if_neg hj, show (N + 1 - j).toNat = 0 + 1 by omega, sumI_succ_left,
          sumI_zero]
        omega
      · rw [if_neg hj', if_neg hj]; have := hm0 j (by omega); omega
  have hTtop : ∀ j, (N : Int) < j → T j = 0 := fun j hj => by
    rw [hT j, if_neg (show ¬ (j ≤ (N : Int)) by omega)]
  -- T is constant below -N
  have hTbot : ∀ n : Nat, T (-(N : Int) - n) = T (-(N : Int)) := by
    intro n
    induction n with
    | zero => exact fun_arg (by simp)
    | succ n ih =>
      have := hTm (-(N : Int) - ((n + 1 : Nat) : Int))
      rw [hm0 (-(N : Int) - ((n + 1 : Nat) : Int)) (Or.inl (by omega)),
        fun_arg (A := T) (show -(N : Int) - ((n + 1 : Nat) : Int) + 1 =
        -(N : Int) - ((n : Nat) : Int) by push_cast; omega), ih] at this
      omega
  -- μT − A is constant, hence 0
  have hstep : ∀ j, muMul c e T j - A j = muMul c e T (j + 1) - A (j + 1) := by
    intro j
    have hd := hDm j
    unfold Dop at hd
    unfold muMul at hd ⊢
    have a0 := hTm j
    have a1 := hTm (j - 1)
    have a2 := hTm (j - 2)
    rw [fun_arg (A := T) (show j - 1 + 1 = j by omega)] at a1
    rw [fun_arg (A := T) (show j - 2 + 1 = j - 1 by omega)] at a2
    rw [fun_arg (A := T) (show j + 1 - 1 = j by omega),
      fun_arg (A := T) (show j + 1 - 2 = j - 1 by omega)]
    rw [a0, a1, a2, Int.mul_sub, Int.mul_sub, Int.mul_sub] at hd
    omega
  have hAT : ∀ j, A j = muMul c e T j := by
    intro j
    have hc := const_of_step (X := fun j => muMul c e T j - A j) hstep j (N + NA + j.natAbs + 3)
    (try dsimp only at hc)
    obtain ⟨X, hX⟩ : ∃ X, X = j + ((N + NA + j.natAbs + 3 : Nat) : Int) := ⟨_, rfl⟩
    rw [← hX] at hc
    have big : (N : Int) + 2 < X := by rw [hX]; push_cast; omega
    have big' : (NA : Int) < X := by rw [hX]; push_cast; omega
    rw [hA0 X (Or.inr big')] at hc
    unfold muMul at hc ⊢
    rw [hTtop X (by omega), hTtop (X - 1) (by omega), hTtop (X - 2) (by omega)] at hc
    simp only [Int.mul_zero] at hc
    omega
  -- far left: (2c − e) S = 0
  have hS : T (-(N : Int)) = 0 := by
    obtain ⟨j0, hj0⟩ : ∃ j0 : Int, j0 = -(N : Int) - NA - 3 := ⟨_, rfl⟩
    have e0 := hAT j0
    rw [hA0 j0 (Or.inl (by omega))] at e0
    unfold muMul at e0
    have t0 : T j0 = T (-(N : Int)) := by
      have := hTbot (NA + 3); rw [← this]; exact fun_arg (by push_cast; omega)
    have t1 : T (j0 - 1) = T (-(N : Int)) := by
      have := hTbot (NA + 4); rw [← this]; exact fun_arg (by push_cast; omega)
    have t2 : T (j0 - 2) = T (-(N : Int)) := by
      have := hTbot (NA + 5); rw [← this]; exact fun_arg (by push_cast; omega)
    rw [t0, t1, t2] at e0
    have hprod : (2 * c - e) * T (-(N : Int)) = 0 := by
      rw [Int.sub_mul, Int.mul_assoc]; omega
    rcases Int.mul_eq_zero.1 hprod with h | h
    · omega
    · exact h
  refine ⟨T, ⟨N, fun k hk => ?_⟩, hAT⟩
  refine ⟨Classical.byContradiction fun hlo => hk ?_, Classical.byContradiction fun hhi => hk ?_⟩
  · have := hTbot (-(N : Int) - k).toNat
    rw [fun_arg (A := T) (show -(N : Int) - (((-(N : Int) - k).toNat : Nat) : Int) = k by omega)]
      at this
    rw [this, hS]
  · exact hTtop k (by omega)

/-! ## (D2): Gauss's lemma at 2 -/

theorem mul_even_l {x y : Int} (h : x % 2 = 0) : (x * y) % 2 = 0 := by
  have := Int.mul_emod x y 2; rw [h, Int.zero_mul] at this; omega

theorem mul_even_r {x y : Int} (h : y % 2 = 0) : (x * y) % 2 = 0 := by
  have := Int.mul_emod x y 2; rw [h, Int.mul_zero] at this; omega

theorem mul_odd {x y : Int} (hx : x % 2 = 1) (hy : y % 2 = 1) : (x * y) % 2 = 1 := by
  have := Int.mul_emod x y 2; rw [hx, hy] at this; omega

theorem Mq_even {c e : Int} (hpar : c % 2 = 1 ∨ e % 2 = 1) {m : Int → Int} (hm : FinSupp m)
    (h2 : ∀ j, muMul c e m j % 2 = 0) : ∀ j, m j % 2 = 0 := by
  intro j0
  refine Classical.byContradiction fun hj0 => ?_
  have hj0' : m j0 % 2 = 1 := by omega
  by_cases hc : c % 2 = 0
  · have he : e % 2 = 1 := by omega
    have := h2 (j0 + 1)
    unfold muMul at this
    rw [fun_arg (A := m) (show j0 + 1 - 1 = j0 by omega)] at this
    have := mul_even_l (y := m (j0 + 1)) hc
    have := mul_even_l (y := m (j0 + 1 - 2)) hc
    have := mul_odd he hj0'
    omega
  · have hc1 : c % 2 = 1 := by omega
    obtain ⟨N, hN⟩ := hm
    have hnz : m j0 ≠ 0 := by intro h; rw [h] at hj0'; omega
    have hb := hN j0 hnz
    obtain ⟨p, hp, hp1, hp2⟩ := exists_least (fun k => m k % 2 = 1) (-(N : Int)) (2 * N)
      ⟨j0, hj0', by omega, by omega⟩
    have hev : ∀ k, k < p → m k % 2 = 0 := by
      intro k hk
      by_cases hlo : -(N : Int) ≤ k
      · have h' : ¬ (m k % 2 = 1) := hp2 k hlo hk
        omega
      · have : m k = 0 := Classical.byContradiction fun h => by have := hN k h; omega
        omega
    have := h2 p
    unfold muMul at this
    have := mul_odd hc1 hp
    have := mul_even_r (x := e) (hev (p - 1) (by omega))
    have := mul_even_r (x := c) (hev (p - 2) (by omega))
    omega

theorem Mq_half {c e : Int} (hpar : c % 2 = 1 ∨ e % 2 = 1) (b : Int → Int)
    (hb : Mq c e (fun j => 2 * b j)) : Mq c e b := by
  obtain ⟨m, hm, hbm⟩ := hb
  have hev := Mq_even hpar hm (fun j => by have := hbm j; (try dsimp only at this); omega)
  obtain ⟨m2, hm2⟩ : ∃ m2 : Int → Int, ∀ i, m i = 2 * m2 i :=
    ⟨fun i => m i / 2, fun i => by show m i = 2 * (m i / 2); have := hev i; omega⟩
  refine ⟨m2, ?_, fun j => ?_⟩
  · obtain ⟨N, hN⟩ := hm
    exact ⟨N, fun k hk => hN k (by rw [hm2 k]; omega)⟩
  · have := hbm j
    (try dsimp only at this)
    unfold muMul at this ⊢
    rw [hm2 j, hm2 (j - 1), hm2 (j - 2), Int.mul_left_comm c 2 (m2 j),
      Int.mul_left_comm e 2, Int.mul_left_comm c 2 (m2 (j - 2))] at this
    omega

/-- **μΛ has all the properties `IdealM`** -/
theorem Mq_ideal {c e : Int} (h1 : e ≠ 2 * c) (hpar : c % 2 = 1 ∨ e % 2 = 1) :
    IdealM (Mq c e) where
  hzero := ⟨fun _ => 0, fin_zero, fun j => by unfold muMul; simp⟩
  hadd := fun a b ⟨m, hm, ha⟩ ⟨m', hm', hb⟩ => ⟨fun j => m j + m' j, fin_add hm hm', fun j => by
    show a j + b j = _
    rw [ha, hb]; unfold muMul; simp only [Int.mul_add]; omega⟩
  hneg := fun a ⟨m, hm, ha⟩ => ⟨fun j => -m j, fin_neg hm, fun j => by
    show -a j = _
    rw [ha]; unfold muMul; simp only [Int.mul_neg]; omega⟩
  hact := Mq_act c e
  hconj := Mq_conj c e
  hfin := fun b ⟨m, hm, hbm⟩ => by
    obtain ⟨N, hN⟩ := muMul_fin c e hm
    exact ⟨N, fun k hk => hN k (by rw [← hbm]; exact hk)⟩
  hdop := Mq_dop h1
  hhalf := Mq_half hpar

end Dev
