/-
BodartThmB.lean  --  Mathlib-free (Lean core v4.13.0).

**Theorem thm:B** of lamplighter_q35.tex: if I is eventually periodic (I(d+P) = I(d) for
d > K, P ≥ 1) then R_I(x) = Σ r_I(n) xⁿ is rational, with the explicit (computable) degree bound
`degB K P` (`thmB_R`); hence, with Johnson's theorem, Γ_{G_I,S'} is rational.

Johnson's theorem (the lamplighter ball series is rational) is NOT assumed: it is the case
I = ∅ of `thmB_R` (R_∅ is the lamplighter sphere series, BodartExamples.r_empty) together with
β_L(n) = Σ_{k≤n} σ(k) (`johnson`).  So `thmB_ball` is unconditional.

Proof, as in the paper: prop:dec (BodartDec) writes r_I(n) = 2[xⁿ]T²G + Q_n.  T is the sum of the
state series Tst_t over rigid states t (`Tc_state`); Q_n is a finite sum over pairs of states
(t₁,t₂) with t₁, t₂ rigid, equal 0-bit and Kap(t₁,t₂) = 0 of [x^{n+[0∈t₁]}] Tst_{t₁} Tst_{t₂}
(`Q_state`); each Tst_t is rational (BodartTSeries.Tst_rat).
-/
import BodartDec
import BodartThmC
import BodartExamples

namespace BodartThmB
open BodartQ35 BodartBox BodartRecur BodartRegular BodartSig BodartKappa BodartTSeries
  BodartDecAsm BodartDecZero BodartDec BodartListUtil BodartConvSum BodartRational BodartRatAlg
  BodartThmC

/-! ## Grouping a sum by the state -/

theorem lsum_group {σ β : Type} [DecidableEq σ] (S : List σ) (d : σ) (hS : S.Nodup) (st : β → σ)
    (hst : ∀ x, st x ∈ S) (H : σ → β → Int) (L : List β) :
    lsum (fun x => H (st x) x) L =
      fsum (fun j => lsum (fun x => if st x = S.getD j d then H (S.getD j d) x else 0) L) S.length := by
  rw [← lsum_fsum]
  apply lsum_congr
  intro x _
  have hc := index_count S d (st x) hS (hst x)
  rw [← Int.mul_one (H (st x) x), ← hc, ← fsum_mul_left]
  apply fsum_congr
  intro j _
  by_cases h : S.getD j d = st x
  · rw [if_pos h, if_pos h.symm, h, Int.mul_one]
  · rw [if_neg h, if_neg (fun e => h e.symm), Int.mul_zero]

theorem lsum_ite_zero {β : Type} (c : Bool) (f : β → Int) (L : List β) :
    lsum (fun x => if c = true then f x else 0) L = if c = true then lsum f L else 0 := by
  cases c
  · simp only [if_neg (by decide : ¬ false = true)]; exact lsum_zero L
  · simp

variable (I : Int → Bool) (K P : Nat)

def nS : Nat := (states K P).length
def st (j : Nat) : St K P := (states K P).getD j (init K P)

/-! ## T -/

theorem Tc_state (a : Nat) :
    Tc I a = fsum (fun j => if (st K P j).2.1 = true then Tst I K P (st K P j) a else 0) (nS K P) := by
  unfold Tc cntL
  have := lsum_group (states K P) (init K P) (states_nodup K P) (stateOf I K P) (fun B => mem_states K P _)
    (fun s B => if s.2.1 = true ∧ wN B = a then 1 else 0) (allSets a)
  simp only at this
  rw [show (fun B => if rigB I B = true ∧ wN B = a then (1 : Int) else 0) =
    (fun B => if (stateOf I K P B).2.1 = true ∧ wN B = a then 1 else 0) from rfl, this]
  apply fsum_congr
  intro j _
  rw [← count_allSets I K P (st K P j) a a (Nat.le_refl a)]
  unfold st
  by_cases hr : ((states K P).getD j (init K P)).2.1 = true
  · rw [if_pos hr]
    apply lsum_congr
    intro B _
    by_cases h : stateOf I K P B = (states K P).getD j (init K P)
    · rw [if_pos h, h]
      by_cases hw : wN B = a
      · rw [if_pos ⟨hr, hw⟩, if_pos ⟨rfl, hw⟩]
      · rw [if_neg (fun hh => hw hh.2), if_neg (fun hh => hw hh.2)]
    · rw [if_neg h, if_neg (fun hh => h hh.1)]
  · rw [if_neg hr]
    refine (lsum_congr (fun B _ => ?_)).trans (lsum_zero _)
    by_cases h : stateOf I K P B = (states K P).getD j (init K P)
    · rw [if_pos h, if_neg (fun hh => hr hh.1)]
    · rw [if_neg h]

theorem Tc_rat (hP : 0 < P) (hper : ∀ d : Int, (K : Int) < d → I (d + P) = I d) :
    IsRatDeg (Tc I) (nS K P * degT K P) := by
  have := isRatDeg_fsum (fun j a => if (st K P j).2.1 = true then Tst I K P (st K P j) a else 0)
    (degT K P) (nS K P) (fun j _ => by
      by_cases hr : (st K P j).2.1 = true
      · exact isRatDeg_congr (Tst_rat I K P hP hper (st K P j)) (fun n => by simp only [if_pos hr])
      · exact isRatDeg_le (isRatDeg_congr isRatDeg_zero (fun n => by simp only [if_neg hr])) (Nat.zero_le _))
  exact isRatDeg_congr this (fun a => (Tc_state I K P a).symm)

/-! ## Q -/

theorem Fst_zero (t : St K P) : Fst I K P t 0 = 0 := by
  unfold Fst cntM
  simp only [fsum]
  rw [setsMax_zero]
  simp

/-- the condition on a pair of states -/
def Fc (s₁ s₂ : St K P) : Bool :=
  (s₁.2.2.1 ⟨0, by omega⟩ == s₂.2.2.1 ⟨0, by omega⟩) && s₁.2.1 && s₂.2.1 && !(Kap K P s₁ s₂)

def zOf (s : St K P) : Nat := if s.2.2.1 ⟨0, by omega⟩ = true then 1 else 0

theorem lsum_filter {β : Type} (p : β → Bool) (f : β → Int) : ∀ L : List β,
    lsum f (L.filter p) = lsum (fun x => if p x = true then f x else 0) L
  | [] => rfl
  | x :: l => by
    rw [List.filter_cons]
    cases hp : p x
    · simp only [hp, Bool.false_eq_true, if_false, lsum]; rw [lsum_filter p f l]; simp
    · simp only [if_true, lsum, hp]; rw [lsum_filter p f l]

theorem allSets_mono_count (n : Nat) (h : List Int × List Int → Int)
    (hz : ∀ x, h x ≠ 0 → ∀ y ∈ x.1 ++ x.2, y ≤ n) (hz1 : ∀ x, h x = 0 ∨ h x = 1) :
    lsum h (prodL (allSets n) (allSets n)) = lsum h (prodL (allSets (n + 1)) (allSets (n + 1))) := by
  have e : ∀ L : List (List Int × List Int), lsum h L = ((L.countP (fun x => decide (h x = 1)) : Nat) : Int) := by
    intro L
    rw [countP_lsum]
    apply lsum_congr
    intro x _
    rcases hz1 x with e | e
    · rw [e, decide_eq_false (by omega)]; rfl
    · rw [e]; rfl
  rw [e, e]
  congr 1
  apply count_unique _ (nodup_prodL _ _ (allSets_nodup n) (allSets_nodup n))
    (nodup_prodL _ _ (allSets_nodup _) (allSets_nodup _))
  intro x hx
  have hb := hz x (by have := of_decide_eq_true hx; omega)
  rw [mem_prodL, mem_prodL, mem_allSets, mem_allSets, mem_allSets, mem_allSets]
  constructor
  · rintro ⟨⟨s1, b1⟩, ⟨s2, b2⟩⟩
    exact ⟨⟨s1, fun y hy => ⟨(b1 y hy).1, by have := (b1 y hy).2; omega⟩⟩,
      ⟨s2, fun y hy => ⟨(b2 y hy).1, by have := (b2 y hy).2; omega⟩⟩⟩
  · rintro ⟨⟨s1, b1⟩, ⟨s2, b2⟩⟩
    exact ⟨⟨s1, fun y hy => ⟨(b1 y hy).1, hb y (List.mem_append_left _ hy)⟩⟩,
      ⟨s2, fun y hy => ⟨(b2 y hy).1, hb y (List.mem_append_right _ hy)⟩⟩⟩

theorem Q_state (hP : 0 < P) (hper : ∀ d : Int, (K : Int) < d → I (d + P) = I d) (n : Nat) :
    (Q I n : Int) = fsum (fun j₁ => fsum (fun j₂ =>
      if Fc K P (st K P j₁) (st K P j₂) = true then
        conv (Tst I K P (st K P j₁)) (Tst I K P (st K P j₂)) (n + zOf K P (st K P j₁)) else 0)
      (nS K P)) (nS K P) := by
  -- the pointwise condition, read off the states
  have hcond : ∀ x ∈ prodL (allSets (n + 1)) (allSets (n + 1)),
      (if decide ((0 : Int) ∈ x.1 ↔ (0 : Int) ∈ x.2) = true then
        (if decide (cond0 I n x) = true then (1 : Int) else 0) else 0) =
      (if Fc K P (stateOf I K P x.1) (stateOf I K P x.2) = true ∧
        wN x.1 + wN x.2 = n + zOf K P (stateOf I K P x.1) then 1 else 0) := by
    intro x hx
    rw [mem_prodL, mem_allSets, mem_allSets] at hx
    obtain ⟨⟨s1, b1⟩, ⟨s2, b2⟩⟩ := hx
    have n1 : Nonneg x.1 := fun c hc => (b1 c hc).1
    have n2 : Nonneg x.2 := fun c hc => (b2 c hc).1
    have hz : zOf K P (stateOf I K P x.1) = if (0 : Int) ∈ x.1 then 1 else 0 := by
      unfold zOf stateOf
      by_cases h0 : (0 : Int) ∈ x.1
      · simp [h0]
      · simp [h0]
    have hw0 : ∀ B : List Int, (stateOf I K P B).2.2.1 ⟨0, by omega⟩ = decide ((0 : Int) ∈ B) := fun B => rfl
    rw [hz]
    unfold Fc cond0
    rw [hw0, hw0, show (stateOf I K P x.1).2.1 = decide (RigidSet I x.1) from rfl,
      show (stateOf I K P x.2).2.1 = decide (RigidSet I x.2) from rfl,
      ← kap_correct I K P hP hper x.1 x.2 n1 n2 s2]
    by_cases hag : ((0 : Int) ∈ x.1 ↔ (0 : Int) ∈ x.2)
    · rw [if_pos (decide_eq_true hag)]
      have hp0 : Pieces0 x.1 x.2 := ⟨n1, s1, n2, s2, hag⟩
      have hbeq : (decide ((0 : Int) ∈ x.1) == decide ((0 : Int) ∈ x.2)) = true := by
        by_cases h0 : (0 : Int) ∈ x.1
        · rw [decide_eq_true h0, decide_eq_true (hag.1 h0)]; rfl
        · rw [decide_eq_false h0, decide_eq_false (fun h => h0 (hag.2 h))]; rfl
      rw [hbeq, Bool.true_and]
      by_cases hR : RigidSet I x.1 ∧ RigidSet I x.2
      · rw [decide_eq_true hR.1, decide_eq_true hR.2]
        have hk := kappa_par I hp0 hR.2
        simp only [Bool.true_and, Bool.not_eq_true']
        have hpk : (par (kappa' I x.1 x.2) = false) ↔ kappa I x.1 x.2 % 2 = 0 := by
          rw [par_eq_false_iff]; omega
        by_cases hk0 : kappa I x.1 x.2 % 2 = 0
        · by_cases hwt : wN x.1 + wN x.2 = n + (if (0 : Int) ∈ x.1 then 1 else 0)
          · rw [if_pos (decide_eq_true ⟨hR.1, hR.2, hk0, hwt⟩), if_pos ⟨hpk.2 hk0, hwt⟩]
          · rw [if_neg (fun h => hwt (of_decide_eq_true h).2.2.2), if_neg (fun h => hwt h.2)]
        · rw [if_neg (fun h => hk0 (of_decide_eq_true h).2.2.1),
            if_neg (fun h => hk0 (hpk.1 h.1))]
      · rw [if_neg (fun h => hR ⟨(of_decide_eq_true h).1, (of_decide_eq_true h).2.1⟩)]
        by_cases h1 : RigidSet I x.1
        · rw [decide_eq_true h1, decide_eq_false (fun h2 => hR ⟨h1, h2⟩)]; simp
        · rw [decide_eq_false h1]; simp
    · rw [if_neg (fun h => hag (of_decide_eq_true h))]
      have hbeq : (decide ((0 : Int) ∈ x.1) == decide ((0 : Int) ∈ x.2)) = false := by
        by_cases h0 : (0 : Int) ∈ x.1
        · rw [decide_eq_true h0, decide_eq_false (fun h => hag ⟨fun _ => h, fun _ => h0⟩)]; rfl
        · rw [decide_eq_false h0, decide_eq_true (by
            by_cases h2 : (0 : Int) ∈ x.2
            · exact h2
            · exact absurd ⟨fun h => absurd h h0, fun h => absurd h h2⟩ hag)]; rfl
      rw [hbeq]; simp
  -- move to lists bounded by n + 1
  unfold Q PL
  rw [countP_lsum, lsum_filter]
  rw [allSets_mono_count n _ ?hz ?hz1]
  case hz =>
    intro x hx y hy
    by_cases hag : decide ((0 : Int) ∈ x.1 ↔ (0 : Int) ∈ x.2) = true
    · rw [if_pos hag] at hx
      by_cases hc : decide (cond0 I n x) = true
      · have hw := (of_decide_eq_true hc).2.2.2
        have hpos : ∀ B : List Int, (0 : Int) ∈ B → 1 ≤ wN B := fun B h => by
          unfold wN; have := List.length_pos_of_mem h; omega
        rcases List.mem_append.1 hy with hy | hy
        · have := hA_le_wN x.1 y hy
          by_cases h0 : (0 : Int) ∈ x.1
          · rw [if_pos h0] at hw
            have := hpos x.2 ((of_decide_eq_true hag).1 h0); omega
          · rw [if_neg h0] at hw; omega
        · have := hA_le_wN x.2 y hy
          by_cases h0 : (0 : Int) ∈ x.1
          · rw [if_pos h0] at hw; have := hpos x.1 h0; omega
          · rw [if_neg h0] at hw; omega
      · rw [if_neg hc] at hx; exact absurd rfl hx
    · rw [if_neg hag] at hx; exact absurd rfl hx
  case hz1 =>
    intro x
    split
    · split
      · exact Or.inr rfl
      · exact Or.inl rfl
    · exact Or.inl rfl
  rw [lsum_congr hcond]
  -- group by the two states
  have g1 := lsum_group (states K P) (init K P) (states_nodup K P)
    (fun x : List Int × List Int => stateOf I K P x.1) (fun x => mem_states K P _)
    (fun s x => if Fc K P s (stateOf I K P x.2) = true ∧ wN x.1 + wN x.2 = n + zOf K P s then 1 else 0)
    (prodL (allSets (n + 1)) (allSets (n + 1)))
  simp only at g1
  rw [g1]
  apply fsum_congr
  intro j₁ _
  have g2 := lsum_group (states K P) (init K P) (states_nodup K P)
    (fun x : List Int × List Int => stateOf I K P x.2) (fun x => mem_states K P _)
    (fun s x => if stateOf I K P x.1 = st K P j₁ then
      (if Fc K P (st K P j₁) s = true ∧ wN x.1 + wN x.2 = n + zOf K P (st K P j₁) then (1 : Int) else 0) else 0)
    (prodL (allSets (n + 1)) (allSets (n + 1)))
  simp only at g2
  unfold st at g2 ⊢
  rw [g2]
  apply fsum_congr
  intro j₂ _
  let s₁ := (states K P).getD j₁ (init K P)
  let s₂ := (states K P).getD j₂ (init K P)
  by_cases hF : Fc K P s₁ s₂ = true
  · rw [if_pos hF]
    have hzle : n + zOf K P s₁ ≤ n + 1 := by unfold zOf; split <;> omega
    -- the double count is a convolution
    have e3 : lsum (fun x : List Int × List Int => if stateOf I K P x.2 = s₂ then
        (if stateOf I K P x.1 = s₁ then
          (if Fc K P s₁ s₂ = true ∧ wN x.1 + wN x.2 = n + zOf K P s₁ then (1 : Int) else 0) else 0) else 0)
        (prodL (allSets (n + 1)) (allSets (n + 1))) =
        lsum (fun B₁ => lsum (fun B₂ => if (decide (stateOf I K P B₁ = s₁) && decide (stateOf I K P B₂ = s₂)) = true ∧
          wN B₁ + wN B₂ = n + zOf K P s₁ then 1 else 0) (allSets (n + 1))) (allSets (n + 1)) := by
      rw [lsum_prodL]
      apply lsum_congr; intro B₁ _
      apply lsum_congr; intro B₂ _
      simp only [Bool.and_eq_true, decide_eq_true_eq, hF, true_and]
      by_cases h2 : stateOf I K P B₂ = s₂
      · by_cases h1 : stateOf I K P B₁ = s₁
        · simp [h1, h2]
        · simp [h1, h2]
      · simp [h2]
    show lsum _ _ = conv (Tst I K P s₁) (Tst I K P s₂) (n + zOf K P s₁)
    rw [e3, conv2]
    apply conv_congr_le
    · intro i hi
      rw [← count_allSets I K P s₁ (n + 1) i (by omega)]
      unfold cntL
      apply lsum_congr; intro B _
      simp only [decide_eq_true_eq]
    · intro i hi
      rw [← count_allSets I K P s₂ (n + 1) i (by omega)]
      unfold cntL
      apply lsum_congr; intro B _
      simp only [decide_eq_true_eq]
  · rw [if_neg hF]
    refine (lsum_congr (fun x _ => ?_)).trans (lsum_zero _)
    split
    · split
      · rename_i h2 h1; rw [h2] at *; rw [if_neg (fun h => hF h.1)]
      · rfl
    · rfl

theorem Q_rat (hP : 0 < P) (hper : ∀ d : Int, (K : Int) < d → I (d + P) = I d) :
    IsRatDeg (fun n => (Q I n : Int)) (nS K P * (nS K P * (degT K P + degT K P))) := by
  have hterm : ∀ j₁ j₂, IsRatDeg (fun n => if Fc K P (st K P j₁) (st K P j₂) = true then
      conv (Tst I K P (st K P j₁)) (Tst I K P (st K P j₂)) (n + zOf K P (st K P j₁)) else 0)
      (degT K P + degT K P) := by
    intro j₁ j₂
    by_cases hF : Fc K P (st K P j₁) (st K P j₂) = true
    · have hc := isRatDeg_conv (Tst_rat I K P hP hper (st K P j₁)) (Tst_rat I K P hP hper (st K P j₂))
      by_cases hz : (st K P j₁).2.2.1 ⟨0, by omega⟩ = true
      · have hz1 : zOf K P (st K P j₁) = 1 := by unfold zOf; rw [if_pos hz]
        have h0 : conv (Tst I K P (st K P j₁)) (Tst I K P (st K P j₂)) 0 = 0 := by
          rw [conv_zero_at]
          have : Tst I K P (st K P j₁) 0 = 0 := by
            unfold Tst
            rw [Fst_zero, if_neg (show ¬ (st K P j₁ = init K P ∧ (0 : Nat) = 0) from
              fun h => by rw [h.1] at hz; exact Bool.false_ne_true hz)]
            rfl
          rw [this, Int.zero_mul]
        exact isRatDeg_congr (isRatDeg_shift hc h0) (fun n => by simp only [if_pos hF, hz1])
      · have hz0 : zOf K P (st K P j₁) = 0 := by unfold zOf; rw [if_neg hz]
        exact isRatDeg_congr hc (fun n => by simp only [if_pos hF, hz0, Nat.add_zero])
    · exact isRatDeg_le (isRatDeg_congr isRatDeg_zero (fun n => by simp only [if_neg hF])) (Nat.zero_le _)
  have h := isRatDeg_fsum (fun j₁ n => fsum (fun j₂ => if Fc K P (st K P j₁) (st K P j₂) = true then
      conv (Tst I K P (st K P j₁)) (Tst I K P (st K P j₂)) (n + zOf K P (st K P j₁)) else 0) (nS K P))
    (nS K P * (degT K P + degT K P)) (nS K P)
    (fun j₁ _ => isRatDeg_fsum _ _ (nS K P) (fun j₂ _ => hterm j₁ j₂))
  exact isRatDeg_congr h (fun n => (Q_state I K P hP hper n).symm)

/-! ## Theorem B -/

def degB (K P : Nat) : Nat :=
  (nS K P * degT K P + nS K P * degT K P + 2) + nS K P * (nS K P * (degT K P + degT K P))

/-- **Theorem thm:B** (series form): for eventually periodic I, R_I is rational. -/
theorem thmB_R (hP : 0 < P) (hper : ∀ d : Int, (K : Int) < d → I (d + P) = I d) :
    IsRatDeg (RI I) (degB K P) := by
  have hT := Tc_rat I K P hP hper
  have h1 := isRatDeg_smul 2 (isRatDeg_conv (isRatDeg_conv hT hT) Gc_isRat)
  have h := isRatDeg_add h1 (Q_rat I K P hP hper)
  exact isRatDeg_congr h (fun n => by unfold RI; rw [prop_dec])

theorem thmB_R' (hI : EventuallyPeriodic I) : IsRat (RI I) := by
  obtain ⟨K, P, hP, hper⟩ := hI
  exact ⟨degB K P, thmB_R I K P hP hper⟩

/-! ## Johnson's theorem, derived -/

theorem ballL_succ (n : Nat) : ballL (n + 1) = ballL n + sphereL (n + 1) := by
  have e : (box (n + 1)).countP (fun x => decide (ell x.1 x.2 ≤ n)) = ballL n := by
    unfold ballL
    apply count_unique _ (box_nodup _) (box_nodup _)
    intro x hx
    have h := of_decide_eq_true hx
    constructor
    · intro hb; exact box_complete (box_sorted hb) h
    · intro hb; exact box_complete (box_sorted hb) (by omega)
  rw [← e]
  unfold ballL sphereL
  rw [show (fun x : List Int × Int => decide (ell x.1 x.2 ≤ ((n + 1 : Nat) : Int))) =
    (fun x => decide (ell x.1 x.2 ≤ n) || decide (ell x.1 x.2 = ((n + 1 : Nat) : Int))) from
    funext fun x => by
      by_cases h : ell x.1 x.2 ≤ n
      · rw [decide_eq_true (by omega), decide_eq_true h]; rfl
      · by_cases h2 : ell x.1 x.2 = ((n + 1 : Nat) : Int)
        · rw [decide_eq_true (by omega), decide_eq_true h2]; simp
        · rw [decide_eq_false (by omega), decide_eq_false h, decide_eq_false h2]; rfl]
  induction (box (n + 1)) with
  | nil => rfl
  | cons x l ih =>
    simp only [List.countP_cons]
    rw [ih]
    by_cases h : ell x.1 x.2 ≤ n
    · rw [decide_eq_true h, decide_eq_false (show ¬ ell x.1 x.2 = ((n + 1 : Nat) : Int) by omega)]; simp; omega
    · rw [decide_eq_false h]; simp [Nat.add_assoc]

/-- **Johnson [J]**: the ball series of (C₂ ≀ Z, {a, t^±}) is rational. -/
theorem johnson : IsRat ballLI := by
  obtain ⟨D, hD⟩ := thmB_R' (fun _ => false) ⟨0, 1, by decide, fun _ _ => rfl⟩
  -- R_∅ = sphere series
  have hs : IsRatDeg (fun n => (sphereL n : Int)) D :=
    isRatDeg_congr hD (fun n => by unfold RI; rw [BodartExamples.r_empty])
  -- (1 - x) ball = sphere
  have hrel : ∀ n, conv (fun k => mono 0 k - mono 1 k) ballLI n = (sphereL n : Int) := by
    intro n
    rw [conv_sub_left, conv_mono_left, conv_mono_left]
    cases n with
    | zero =>
      simp only [ballLI, Nat.sub_zero, if_pos (Nat.le_refl 0), if_neg (by decide : ¬ 1 ≤ 0)]
      have : ballL 0 = sphereL 0 := by decide
      rw [this]; omega
    | succ n =>
      rw [if_pos (by omega), if_pos (by omega)]
      simp only [ballLI, Nat.sub_zero, show n + 1 - 1 = n by omega]
      rw [ballL_succ, Int.ofNat_add]; omega
  have h0 : (fun k => mono 0 k - mono 1 k) 0 ≠ 0 := by decide
  have ha : IsRatDeg (fun k => mono 0 k - mono 1 k) 1 :=
    isRatDeg_poly _ _ (fun k hk => by simp only [mono]; rw [if_neg (by omega), if_neg (by omega)]; rfl)
  exact ⟨1 + D, solve ha h0 hs hrel⟩

/-- **Theorem thm:B** (Γ form), unconditional: for eventually periodic I the ball series of
    (G_I, S') is rational. -/
theorem thmB_ball (hI : EventuallyPeriodic I) : IsRat (ballGI I) :=
  (ball_rat_iff I johnson).2 (thmB_R' I hI)

end BodartThmB
