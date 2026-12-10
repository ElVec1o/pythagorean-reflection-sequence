/-
M3BulkSol.lean  --  Mathlib-free (Lean core v4.13.0).  Imports M3FirstStep, M3BulkEq.

paper2b app:M3prime, Lemma M3:lem:bulk and Lemma M3:lem:conv(b), as theorems about chain
COUNTS (coefficients):

  * `bulk_exists`  the chain count  Pc_b = Σ_{c: |c_1| = 2b} ω(c)  solves eq:app-bulk;
  * `lem_bulk`     for EVERY solution P of eq:app-bulk and b ≥ 1:
        [x^n y^m] P_b = #{chains c : |c_1| = 2b, ℓ(c) = n, γ(c) = m},
        [x^n y^m] P_b = 2 · #{chains c : c_1 = 2b, ℓ = n, γ = m}   (so P_b = 2 · (½P_b), 2 | P_b),
        [x^n y^m] P_b = 0 for n < 4b                                (ord P_b ≥ 4b);
  * `kindZ`        #{chains of kind Z, ℓ = n, γ = m} = [x^n y^m] g S,  S = Σ_b q^b P_b;
  * `kindEZ`       #{chains of kind E or Z, ℓ = n, γ = m} = [x^n y^m] (1 + g S) = [x^n y^m] B_0.
Here g S is written out as Σ_{a≥1} Σ_{L≥1} x^{2a+2L} y^{L-1} P_a (= (Σ_L q^L y^{L-1})(Σ_a q^a P_a)
expanded; `gS`), a summable double family.

Combined with M3BulkEq.bulk_unique this is lem:conv(b) (existence, uniqueness, ord ≥ 4b,
divisibility by 2) and the three displayed identities of lem:bulk, with chains counted as
valid lists (M3ChainList: valid lists = chains, weight-preservingly).
-/
import M3Port.FirstStep
import M3BulkEq

namespace M3

/-- chain count with |c_1| = 2b -/
noncomputable def Pc (b : Nat) : PS := fun n m => (cnt (2 * (b : Int)) n m : Int) + cnt (-(2 * (b : Int))) n m
/-- chain count of kind Z (c_1 = 0, nonempty) -/
noncomputable def Zc : PS := fun n m => (cnt 0 n m : Int)

theorem natSum_cast (f : Nat → Nat) : ∀ n, ((natSum f n : Nat) : Int) = fsum (fun i => (f i : Int)) n
  | 0 => rfl
  | n + 1 => by simp only [natSum, fsum]; rw [← natSum_cast f n]; push_cast; rfl

theorem natSum_pair (F : Nat → Nat) : ∀ n, natSum F (2 * n) = natSum (fun a => F (2 * a) + F (2 * a + 1)) n
  | 0 => rfl
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
    simp only [natSum]; rw [natSum_pair F n]; omega

theorem fsum_shift1 (G : Nat → Int) : ∀ n, fsum G (n + 1) = G 0 + fsum (fun a => G (a + 1)) n
  | 0 => by simp [fsum]
  | n + 1 => by rw [fsum_succ, fsum_shift1 G n, fsum_succ]; omega

theorem yv_even (a : Nat) : yv (2 * a) = 2 * ((a + 1 : Nat) : Int) := by
  simp only [yv]; rw [if_pos (by omega)]; push_cast; omega
theorem yv_odd (a : Nat) : yv (2 * a + 1) = -(2 * ((a + 1 : Nat) : Int)) := by
  simp only [yv]; rw [if_neg (by omega)]; push_cast; omega

/-- the y-sum of `first_step`, grouped by |y| = 2(a+1) -/
theorem ysum (u v : Nat) (n m : Nat) :
    ((natSum (fun i => if u + max v (yv i).natAbs ≤ n
        then cnt (yv i) (n - u - max v (yv i).natAbs) m else 0) (2 * n) : Nat) : Int)
      = fsum (fun a => if u + max v (2 * (a + 1)) ≤ n
          then Pc (a + 1) (n - u - max v (2 * (a + 1))) m else 0) n := by
  rw [natSum_pair, natSum_cast]
  apply fsum_congr; intro a _
  rw [yv_even, yv_odd]
  have e1 : (2 * ((a + 1 : Nat) : Int)).natAbs = 2 * (a + 1) := by omega
  have e2 : (-(2 * ((a + 1 : Nat) : Int))).natAbs = 2 * (a + 1) := by omega
  rw [e1, e2]
  simp only [Pc]
  by_cases g : u + max v (2 * (a + 1)) ≤ n
  · rw [if_pos g, if_pos g, if_pos g]; push_cast; rfl
  · rw [if_neg g, if_neg g, if_neg g]; rfl

/-- first step for c_1 = ±2b, b ≥ 1 -/
theorem step_pm (b : Nat) (hb : 1 ≤ b) (h : Int) (hh : h = 2 * (b : Int) ∨ h = -(2 * (b : Int)))
    (n m : Nat) :
    (cnt h n m : Int) = (if n = 4 * b ∧ m = 0 then 1 else 0)
      + (if 4 * b ≤ n then Zc (n - 4 * b) m else 0)
      + fsum (fun a => if 2 * b + max (2 * b) (2 * (a + 1)) ≤ n
          then Pc (a + 1) (n - 2 * b - max (2 * b) (2 * (a + 1))) m else 0) n := by
  have he : h % 2 = 0 := by omega
  have h0 : h ≠ 0 := by omega
  have hab : h.natAbs = 2 * b := by omega
  have heW : eW h = 2 * b := by simp only [eW, h0, if_false]; exact hab
  have hiv0 : iv (h = 0) = 0 := by simp [iv, h0]
  have hA : iv (h ≠ 0 ∧ n = eW h + h.natAbs ∧ m = 0) = if n = 4 * b ∧ m = 0 then 1 else 0 := by
    simp only [iv]
    by_cases hc : n = 4 * b ∧ m = 0
    · rw [if_pos ⟨h0, by omega, hc.2⟩, if_pos hc]
    · rw [if_neg (fun h' => hc ⟨by omega, h'.2.2⟩), if_neg hc]
  have hZ : (if eW h + h.natAbs ≤ n ∧ iv (h = 0) ≤ m
      then cnt 0 (n - eW h - h.natAbs) (m - iv (h = 0)) else 0)
      = if 4 * b ≤ n then cnt 0 (n - 4 * b) m else 0 := by
    rw [hiv0, heW, hab]
    by_cases hc : 4 * b ≤ n
    · rw [if_pos ⟨by omega, Nat.zero_le _⟩, if_pos hc, show n - 2 * b - 2 * b = n - 4 * b by omega]; rfl
    · rw [if_neg (fun h' => hc (by omega)), if_neg hc]
  have hY : natSum (fun i => if eW h + max h.natAbs (yv i).natAbs ≤ n
          then cnt (yv i) (n - eW h - max h.natAbs (yv i).natAbs) m else 0) (2 * n)
      = natSum (fun i => if 2 * b + max (2 * b) (yv i).natAbs ≤ n
          then cnt (yv i) (n - 2 * b - max (2 * b) (yv i).natAbs) m else 0) (2 * n) := by
    rw [heW, hab]
  rw [first_step h n m he, hA, hZ, hY, Int.natCast_add, Int.natCast_add, ysum]
  simp only [Zc]
  congr 2
  all_goals (split <;> rfl)

/-- the Z recursion -/
theorem step_zero (n m : Nat) :
    Zc n m = (if 2 ≤ n ∧ 1 ≤ m then Zc (n - 2) (m - 1) else 0)
      + fsum (fun a => if 2 + max 0 (2 * (a + 1)) ≤ n
          then Pc (a + 1) (n - 2 - max 0 (2 * (a + 1))) m else 0) n := by
  have hA : iv ((0 : Int) ≠ 0 ∧ n = eW 0 + (0 : Int).natAbs ∧ m = 0) = 0 := by simp [iv]
  have hZ : (if eW 0 + (0 : Int).natAbs ≤ n ∧ iv ((0 : Int) = 0) ≤ m
      then cnt 0 (n - eW 0 - (0 : Int).natAbs) (m - iv ((0 : Int) = 0)) else 0)
      = if 2 ≤ n ∧ 1 ≤ m then cnt 0 (n - 2) (m - 1) else 0 := by
    have e1 : eW 0 = 2 := rfl
    have e2 : iv ((0 : Int) = 0) = 1 := by simp [iv]
    rw [e1, e2]; simp only [Int.natAbs_zero, Nat.add_zero, Nat.sub_zero]
  have hY : natSum (fun i => if eW 0 + max (0 : Int).natAbs (yv i).natAbs ≤ n
          then cnt (yv i) (n - eW 0 - max (0 : Int).natAbs (yv i).natAbs) m else 0) (2 * n)
      = natSum (fun i => if 2 + max 0 (yv i).natAbs ≤ n
          then cnt (yv i) (n - 2 - max 0 (yv i).natAbs) m else 0) (2 * n) := rfl
  simp only [Zc]
  rw [first_step 0 n m (by decide), hA, hZ, hY, Int.natCast_add, Int.natCast_add, ysum]
  rw [Int.natCast_zero, Int.zero_add]
  congr 1
  split <;> rfl

/-! ### the zero-run sums -/

/-- the summand of Σ_{a≥1} Σ_{L≥1} q^{a+L} y^{L-1} P_a at x^N y^m -/
def rTerm (P : Nat → PS) (a N m L : Nat) : Int :=
  if L = 0 then 0 else if 2 * a + 2 * L ≤ N ∧ L - 1 ≤ m then P a (N - 2 * a - 2 * L) (m - (L - 1)) else 0

def rInner (P : Nat → PS) (a RL N m : Nat) : Int := fsum (rTerm P a N m) RL

def runSum (P : Nat → PS) (Ra RL N m : Nat) : Int :=
  fsum (fun a => if a = 0 then 0 else rInner P a RL N m) Ra

theorem fsum_base {f : Nat → Int} {R K : Nat} (hRK : K ≤ R) (h : ∀ i, K ≤ i → f i = 0) :
    fsum f R = fsum f K := by
  rw [show R = K + (R - K) by omega]; exact fsum_extend f K (R - K) (fun i h1 _ => h i h1)

theorem inner_base (P : Nat → PS) (a RL N m : Nat) (h : N + 1 ≤ RL) :
    rInner P a RL N m = rInner P a (N + 1) N m := by
  apply fsum_base h; intro L hL; simp only [rTerm]
  split
  · rfl
  · rw [if_neg (by omega)]

theorem runSum_base (P : Nat → PS) (Ra RL N m : Nat) (ha : N + 1 ≤ Ra) (hl : N + 1 ≤ RL) :
    runSum P Ra RL N m = runSum P (N + 1) (N + 1) N m := by
  unfold runSum
  rw [fsum_base ha (fun a h => by
    split
    · rfl
    · simp only [rInner]; apply fsum_zero_of; intro L _; simp only [rTerm]
      split
      · rfl
      · rw [if_neg (by omega)])]
  apply fsum_congr; intro a _
  split
  · rfl
  · exact inner_base P a RL N m hl

theorem inner_split (P : Nat → PS) (a R N m : Nat) :
    rInner P a (R + 2) N m = (if 2 * a + 2 ≤ N then P a (N - 2 * a - 2) m else 0)
      + (if 2 ≤ N ∧ 1 ≤ m then rInner P a (R + 1) (N - 2) (m - 1) else 0) := by
  unfold rInner
  rw [fsum_shift1, fsum_shift1]
  have t0 : rTerm P a N m 0 = 0 := by simp [rTerm]
  have t1 : rTerm P a N m (0 + 1) = if 2 * a + 2 ≤ N then P a (N - 2 * a - 2) m else 0 := by
    simp only [rTerm, Nat.add_one_ne_zero, if_false]
    by_cases g : 2 * a + 2 ≤ N
    · rw [if_pos ⟨by omega, by omega⟩, if_pos g]; rfl
    · rw [if_neg (fun h' => g (by omega)), if_neg g]
  rw [t0, t1, Int.zero_add]
  congr 1
  by_cases hc : 2 ≤ N ∧ 1 ≤ m
  · rw [if_pos hc, fsum_shift1]
    have t0' : rTerm P a (N - 2) (m - 1) 0 = 0 := by simp [rTerm]
    rw [t0', Int.zero_add]
    apply fsum_congr; intro L _
    simp only [rTerm, Nat.add_one_ne_zero, if_false]
    by_cases g : 2 * a + 2 * (L + 1 + 1) ≤ N ∧ L + 1 + 1 - 1 ≤ m
    · rw [if_pos g, if_pos ⟨by omega, by omega⟩]; congr 1 <;> omega
    · rw [if_neg g, if_neg (fun h' => g ⟨by omega, by omega⟩)]
  · rw [if_neg hc]
    apply fsum_zero_of; intro L _
    simp only [rTerm, Nat.add_one_ne_zero, if_false]
    rw [if_neg (fun h' => hc ⟨by omega, by omega⟩)]

/-- the zero runs: Zc = Σ_{a≥1} Σ_{L≥1} q^{a+L} y^{L-1} Pc_a -/
theorem zc_run : ∀ N m, Zc N m = runSum Pc (N + 1) (N + 1) N m := by
  intro N
  induction N using Nat.strongRecOn with
  | _ N ih =>
    intro m
    rw [step_zero]
    have h1 : runSum Pc (N + 1) (N + 1) N m = runSum Pc (N + 1) (N + 2) N m :=
      (runSum_base Pc (N + 1) (N + 2) N m (by omega) (by omega)).symm
    rw [h1]
    unfold runSum
    have h2 : ∀ a, (if a = 0 then (0 : Int) else rInner Pc a (N + 2) N m)
        = (if a = 0 then 0 else if 2 * a + 2 ≤ N then Pc a (N - 2 * a - 2) m else 0)
          + (if 2 ≤ N ∧ 1 ≤ m then (if a = 0 then 0 else rInner Pc a (N + 1) (N - 2) (m - 1)) else 0) := by
      intro a
      by_cases ha : a = 0
      · simp [ha]
      · simp only [ha, if_false]
        rw [inner_split]
    rw [fsum_congr (fun a _ => h2 a), fsum_add, Int.add_comm]
    congr 1
    · rw [fsum_shift1]
      simp only [Nat.add_one_ne_zero, if_false, if_true, eq_self, Int.zero_add]
      apply fsum_congr; intro a _
      by_cases g : 2 + max 0 (2 * (a + 1)) ≤ N
      · rw [if_pos g, if_pos (by omega), show N - 2 - max 0 (2 * (a + 1)) = N - 2 * (a + 1) - 2 by omega]
      · rw [if_neg g, if_neg (by omega)]
    · by_cases hc : 2 ≤ N ∧ 1 ≤ m
      · rw [if_pos hc]
        simp only [if_pos hc]
        rw [ih (N - 2) (by omega) (m - 1),
          ← runSum_base Pc (N + 1) (N + 1) (N - 2) (m - 1) (by omega) (by omega)]
        rfl
      · rw [if_neg hc]
        simp only [if_neg hc]
        exact (fsum_zero_of (fun _ _ => rfl)).symm

/-! ### coefficients of the three terms of `Psi` -/

theorem psi_t1 (b n m : Nat) : mono (4 * b) 0 2 n m = if n = 4 * b ∧ m = 0 then 2 else 0 := rfl

theorem psi_t2 (P : Nat → PS) (b n m : Nat) :
    bulkT2 P b n m = 2 * fsum (fun a => if 2 * b + max (2 * b) (2 * (a + 1)) ≤ n
          then P (a + 1) (n - 2 * b - max (2 * b) (2 * (a + 1))) m else 0) n := by
  simp only [bulkT2, tsum]
  rw [fsum_shift1, ← fsum_mul_left]
  simp only [if_true, zeroPS, Int.zero_add, Nat.add_one_ne_zero, if_false, mulMono]
  apply fsum_congr; intro a _
  have e : 2 * max (a + 1) b = max (2 * b) (2 * (a + 1)) := by omega
  rw [e]
  by_cases g : 2 * b + max (2 * b) (2 * (a + 1)) ≤ n
  · rw [if_pos ⟨g, Nat.zero_le _⟩, if_pos g, Nat.sub_zero]; congr 2; omega
  · rw [if_neg (fun h' => g h'.1), if_neg g]; rfl

theorem psi_t3 (P : Nat → PS) (b n m : Nat) :
    bulkT3 P b n m = 2 * (if 4 * b ≤ n then runSum P (n + 1) (n + 1) (n - 4 * b) m else 0) := by
  simp only [bulkT3, bulkT3a, tsum]
  by_cases h4 : 4 * b ≤ n
  · rw [if_pos h4]
    unfold runSum rInner
    rw [← fsum_mul_left]
    apply fsum_congr; intro a _
    by_cases ha : a = 0
    · simp [ha, zeroPS]
    · simp only [ha, if_false, tsum]
      rw [← fsum_mul_left]
      apply fsum_congr; intro L _
      simp only [rTerm]
      by_cases hL : L = 0
      · simp [hL, zeroPS]
      · simp only [hL, if_false, mulMono]
        by_cases g : 2 * a + 2 * L ≤ n - 4 * b ∧ L - 1 ≤ m
        · rw [if_pos ⟨by omega, g.2⟩, if_pos g]; congr 2; omega
        · rw [if_neg (fun h' => g ⟨by omega, h'.2⟩), if_neg g]; rfl
  · rw [if_neg h4, Int.mul_zero]
    apply fsum_zero_of; intro a _
    by_cases ha : a = 0
    · simp [ha, zeroPS]
    · simp only [ha, if_false]
      apply fsum_zero_of; intro L _
      by_cases hL : L = 0
      · simp [hL, zeroPS]
      · simp only [hL, if_false, mulMono]; rw [if_neg (by omega)]

/-- **lem:conv(b), existence**: the chain count solves eq:app-bulk -/
theorem bulk_exists : IsBulkSol Pc := by
  intro b hb
  funext n m
  show (cnt (2 * (b : Int)) n m : Int) + cnt (-(2 * (b : Int))) n m = Psi Pc b n m
  simp only [Psi, add]
  rw [psi_t1, psi_t2, psi_t3, step_pm b hb _ (Or.inl rfl), step_pm b hb _ (Or.inr rfl)]
  rw [zc_run (n - 4 * b) m]
  by_cases h4 : 4 * b ≤ n
  · rw [runSum_base Pc (n + 1) (n + 1) (n - 4 * b) m (by omega) (by omega)]
    by_cases hc : n = 4 * b ∧ m = 0
    · simp only [if_pos hc, if_pos h4]; omega
    · simp only [if_neg hc, if_pos h4]; omega
  · by_cases hc : n = 4 * b ∧ m = 0
    · simp only [if_pos hc, if_neg h4]; omega
    · simp only [if_neg hc, if_neg h4]; omega

/-- g S, written out: Σ_{a≥1} Σ_{L≥1} x^{2a+2L} y^{L-1} P_a -/
def gS (P : Nat → PS) : PS :=
  tsum (fun a => if a = 0 then zeroPS else
    tsum (fun L => if L = 0 then zeroPS else mulMono (2 * a + 2 * L) (L - 1) 1 (P a)))

theorem gS_summable (P : Nat → PS) :
    Summable (fun a => if a = 0 then zeroPS else
      tsum (fun L => if L = 0 then zeroPS else mulMono (2 * a + 2 * L) (L - 1) 1 (P a))) ∧
    ∀ a, Summable (fun L => if L = 0 then zeroPS else mulMono (2 * a + 2 * L) (L - 1) 1 (P a)) := by
  refine ⟨fun a => ?_, fun a L => ?_⟩
  · by_cases h : a = 0
    · simp [h, OrdGe, zeroPS]
    · simp only [h, if_false]
      apply tsum_ord; intro L n m hn
      by_cases hL : L = 0
      · simp [hL, zeroPS]
      · simp only [hL, if_false]; exact mulMono_ord _ _ _ _ 0 (ordGe_zero _) n m (by omega)
  · by_cases h : L = 0
    · simp [h, OrdGe, zeroPS]
    · simp only [h, if_false]; intro n m hn
      exact mulMono_ord _ _ _ _ 0 (ordGe_zero _) n m (by omega)

theorem gS_coef (P : Nat → PS) (n m : Nat) : gS P n m = runSum P (n + 1) (n + 1) n m := by
  simp only [gS, tsum, runSum, rInner, rTerm, mulMono]
  apply fsum_congr; intro a _
  by_cases ha : a = 0
  · simp [ha, zeroPS]
  · simp only [ha, if_false]
    apply fsum_congr; intro L _
    simp only [rTerm]
    by_cases hL : L = 0
    · simp [hL, zeroPS]
    · simp only [hL, if_false, mulMono]
      by_cases g : 2 * a + 2 * L ≤ n ∧ L - 1 ≤ m
      · rw [if_pos g, if_pos g, Int.one_mul]; congr 1; omega
      · rw [if_neg g, if_neg g]

/-- **lem:bulk** (all three displayed identities, coefficientwise) and lem:conv(b). -/
theorem lem_bulk (P : Nat → PS) (hP : IsBulkSol P) (b : Nat) (hb : 1 ≤ b) (n m : Nat) :
    HasCard (fun L => Valid L ∧ (L.head? = some (2 * (b : Int)) ∨ L.head? = some (-(2 * (b : Int))))
        ∧ wl L = n ∧ gl L = m) (cnt (2 * (b : Int)) n m + cnt (-(2 * (b : Int))) n m) ∧
    P b n m = ((cnt (2 * (b : Int)) n m + cnt (-(2 * (b : Int))) n m : Nat) : Int) ∧
    P b n m = 2 * (cnt (2 * (b : Int)) n m : Int) ∧
    (n < 4 * b → P b n m = 0) := by
  have hu := bulk_unique P Pc hP bulk_exists b hb
  have hneg := cnt_neg (2 * (b : Int)) n m
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hc := card_or (fun L h1 h2 => by
      have e := h1.2.1; rw [h2.2.1] at e; simp at e; omega)
      (cnt_spec (2 * (b : Int)) n m) (cnt_spec (-(2 * (b : Int))) n m)
    refine card_congr (fun L => ?_) hc
    constructor
    · rintro (⟨a, b', c, d⟩ | ⟨a, b', c, d⟩)
      · exact ⟨a, Or.inl b', c, d⟩
      · exact ⟨a, Or.inr b', c, d⟩
    · rintro ⟨a, (b' | b'), c, d⟩
      · exact Or.inl ⟨a, b', c, d⟩
      · exact Or.inr ⟨a, b', c, d⟩
  · rw [hu]; simp only [Pc]; push_cast; rfl
  · rw [hu]; simp only [Pc]; rw [hneg]; omega
  · intro hn; rw [hu]; simp only [Pc]
    rw [cnt_low _ n m (by omega) (by omega), cnt_low _ n m (by omega) (by omega)]; rfl

/-- chains of kind Z: Σ ω = g S -/
theorem kindZ (P : Nat → PS) (hP : IsBulkSol P) (n m : Nat) :
    HasCard (Sh 0 n m) (cnt 0 n m) ∧ (cnt 0 n m : Int) = gS P n m := by
  refine ⟨cnt_spec 0 n m, ?_⟩
  have h1 := zc_run n m
  rw [gS_coef]
  simp only [Zc] at h1
  rw [h1]
  unfold runSum rInner rTerm
  apply fsum_congr; intro a _
  by_cases ha : a = 0
  · simp [ha]
  · simp only [ha, if_false]
    rw [bulk_unique P Pc hP bulk_exists a (by omega)]

/-- chains of kind E or Z: Σ ω = 1 + g S = B_0 -/
theorem kindEZ (P : Nat → PS) (hP : IsBulkSol P) (n m : Nat) :
    HasCard (fun L => Valid L ∧ (L = [] ∨ L.head? = some 0) ∧ wl L = n ∧ gl L = m)
      ((if n = 0 ∧ m = 0 then 1 else 0) + cnt 0 n m) ∧
    (((if n = 0 ∧ m = 0 then 1 else 0) + cnt 0 n m : Nat) : Int)
      = add (mono 0 0 1) (gS P) n m := by
  have hE : HasCard (fun L : List Int => (n = 0 ∧ m = 0) ∧ L = []) (if n = 0 ∧ m = 0 then 1 else 0) :=
    card_cond _ (card_single [] (fun _ => Iff.rfl))
  have hc := card_or (fun L h1 h2 => by rw [h1.2] at h2; simp [Sh] at h2) hE (cnt_spec 0 n m)
  refine ⟨card_congr (fun L => ?_) hc, ?_⟩
  · constructor
    · rintro (⟨⟨hn, hm⟩, rfl⟩ | ⟨a, b', c, d⟩)
      · exact ⟨trivial, Or.inl rfl, by simp [wl, hn], by simp [gl, hm]⟩
      · exact ⟨a, Or.inr b', c, d⟩
    · rintro ⟨a, (rfl | b'), c, d⟩
      · left; exact ⟨⟨by simp [wl] at c; omega, by simp [gl] at d; omega⟩, rfl⟩
      · right; exact ⟨a, b', c, d⟩
  · simp only [add, mono]
    push_cast
    rw [(kindZ P hP n m).2]
    by_cases hc : n = 0 ∧ m = 0 <;> simp [hc]

end M3
