/-
M3Ends.lean  --  Mathlib-free (Lean core v4.13.0).  Imports M3Vec.

The two junction-site sums over one chain that occur in app:kpos and app:kneg
(with v = c_1 the first entry of the chain, 0 for the empty chain):
  * `chain_mu`  : Σ_{chains} x^{ℓ + max(2s+1, |v - e|)} y^{γ} = μ_s       (e = ±1);
  * `chain_max` : Σ_{chains} x^{ℓ + max(K, |v|)} y^{γ + [cf ∧ kind Z]} = Ehalf K cf
                  := B x^K + Σ_{b≥1} P_b x^{max(K,2b)},   B = B_0z if cf, else B_0;
  * `E_split`   : E_s = Ehalf(2s, [s=0]) + Ehalf(2s+2, false)     (eq:app-E).
-/
import M3Port.Vec

namespace M3

theorem kHead_even (b : Nat) (hb : 1 ≤ b) : kHead (2 * b) = 2 * (b : Int) := by
  simp only [kHead]; rw [if_neg (by omega), if_pos (by omega)]; push_cast; rfl
theorem kHead_odd (b : Nat) (hb : 1 ≤ b) : kHead (2 * b + 1) = -(2 * (b : Int)) := by
  simp only [kHead]; rw [if_neg (by omega), if_neg (by omega)]; push_cast; omega
theorem kGF_even (P : Nat → PS) (b : Nat) (hb : 1 ≤ b) : kGF P (2 * b) = Qb P b := by
  simp only [kGF]; rw [if_neg (by omega), if_neg (by omega), show 2 * b / 2 = b by omega]; rfl
theorem kGF_odd (P : Nat → PS) (b : Nat) (hb : 1 ≤ b) : kGF P (2 * b + 1) = Qb P b := by
  simp only [kGF]; rw [if_neg (by omega), if_neg (by omega), show (2 * b + 1) / 2 = b by omega]; rfl

theorem gS_ord (P : Nat → PS) : OrdGe (gS P) 4 := by
  simp only [gS]
  apply tsum_ord; intro a
  by_cases ha : a = 0
  · simp only [ha, if_true]; exact ord_zero _
  · simp only [ha, if_false]
    apply tsum_ord; intro L
    by_cases hL : L = 0
    · simp only [hL, if_true]; exact ord_zero _
    · simp only [hL, if_false]; exact ordGe_mulMono (by omega)

theorem kGF_ord (P : Nat → PS) (hP : IsBulkSol P) (i : Nat) : OrdGe (kGF P i) i := by
  by_cases i0 : i = 0
  · subst i0; exact fun _ _ h => absurd h (by omega)
  by_cases i1 : i = 1
  · subst i1; simp only [kGF, if_true]; exact ord_mono (gS_ord P) (by omega)
  intro n m hn
  simp only [kGF]; rw [if_neg i0, if_neg i1]
  simp only [halfPS]
  rw [((lem_bulk P hP (i / 2) (by omega) n m).2.2.2 (by omega))]; rfl

theorem add_congr {A A' B B' : PS} (h1 : A = A') (h2 : B = B') : add A B = add A' B' := by rw [h1, h2]
theorem tsum_congr' {F G : Nat → PS} (h : ∀ b, F b = G b) : tsum F = tsum G := by rw [show F = G from funext h]

theorem add_comm' (f g : PS) : add f g = add g f := by funext n m; simp only [add]; omega

/-- the chain sum with a kind-dependent junction factor, regrouped into E, Z, N_{±,b} -/
theorem chain_series (P : Nat → PS) (hP : IsBulkSol P) (jw jc : Nat → Nat) :
    IsGF Valid (fun L => wl L + jw (kindOf L)) (fun L => gl L + jc (kindOf L))
      (add (add (mulMono (jw 0) (jc 0) 1 (mono 0 0 1)) (mulMono (jw 1) (jc 1) 1 (gS P)))
        (tsum (fun b => if b = 0 then zeroPS else
          add (mulMono (jw (2 * b)) (jc (2 * b)) 1 (Qb P b)) (mulMono (jw (2 * b + 1)) (jc (2 * b + 1)) 1 (Qb P b))))) := by
  have h := chain_sum P hP jw jc
  rw [tsum_regroup _ (fun i => ord_mono (mulMono_ord _ _ _ _ _ (kGF_ord P hP i)) (by omega))] at h
  refine gf_eq h ?_
  have e0 : kGF P 0 = mono 0 0 1 := rfl
  have e1 : kGF P 1 = gS P := by simp [kGF]
  rw [e0, e1]
  refine add_congr rfl (tsum_congr' (fun b => ?_))
  by_cases hb : b = 0
  · simp [hb]
  · simp only [hb, if_false]; rw [kGF_even P b (by omega), kGF_odd P b (by omega)]

/-- **μ as a chain sum** -/
theorem chain_mu (P : Nat → PS) (hP : IsBulkSol P) (s : Nat) (e : Int) (he : e = 1 ∨ e = -1) :
    IsGF Valid (fun L => wl L + max (2 * s + 1) (L.headD 0 - e).natAbs) gl (muV P s) := by
  have h := chain_series P hP (fun i => max (2 * s + 1) (kHead i - e).natAbs) (fun _ => 0)
  refine gf_congr (fun _ => Iff.rfl) (fun L hv => ⟨by rw [(kind_head L hv).1], by simp⟩) (gf_eq h ?_)
  simp only [muV, B0]
  have hk0 : kHead 0 = 0 := rfl
  have hk1 : kHead 1 = 0 := rfl
  rw [hk0, hk1, show max (2 * s + 1) ((0 : Int) - e).natAbs = 2 * s + 1 by omega, mulMono_add]
  refine add_congr rfl (tsum_congr' (fun b => ?_))
  by_cases hb : b = 0
  · simp [hb]
  · simp only [hb, if_false]
    rw [kHead_even b (by omega), kHead_odd b (by omega)]
    rcases he with rfl | rfl
    · rw [show max (2 * s + 1) (2 * (b : Int) - 1).natAbs = max (2 * b - 1) (2 * s + 1) by omega,
        show max (2 * s + 1) (-(2 * (b : Int)) - 1).natAbs = max (2 * b + 1) (2 * s + 1) by omega]
    · rw [show max (2 * s + 1) (2 * (b : Int) - -1).natAbs = max (2 * b + 1) (2 * s + 1) by omega,
        show max (2 * s + 1) (-(2 * (b : Int)) - -1).natAbs = max (2 * b - 1) (2 * s + 1) by omega,
        add_comm']

/-- B x^K + Σ_{b≥1} P_b x^{max(K,2b)} -/
noncomputable def Ehalf (P : Nat → PS) (K : Nat) (cf : Bool) : PS :=
  add (mulMono K 0 1 (if cf then B0z P else B0 P))
    (tsum (fun b => if b = 0 then zeroPS else mulMono (max K (2 * b)) 0 1 (P b)))

/-- **max-type junction**: cost max(K, |v|), the cut counted iff cf and the chain has kind Z -/
theorem chain_max (P : Nat → PS) (hP : IsBulkSol P) (K : Nat) (cf : Bool) :
    IsGF Valid (fun L => wl L + max K (L.headD 0).natAbs)
      (fun L => gl L + (if cf = true ∧ kindOf L = 1 then 1 else 0)) (Ehalf P K cf) := by
  have h := chain_series P hP (fun i => max K (kHead i).natAbs) (fun i => if cf = true ∧ i = 1 then 1 else 0)
  refine gf_congr (fun _ => Iff.rfl) (fun L hv => ⟨by rw [(kind_head L hv).1], rfl⟩) (gf_eq h ?_)
  have hk0 : kHead 0 = 0 := rfl
  have hk1 : kHead 1 = 0 := rfl
  simp only [Ehalf, hk0, hk1, Int.natAbs_zero, Nat.max_zero]
  refine add_congr ?_ (tsum_congr' (fun b => ?_))
  · cases cf
    · simp only [B0, Bool.false_eq_true, false_and, if_false, mulMono_add]
    · simp only [B0z, if_true, true_and, mulMono_add, mulMono_comp, Nat.add_zero, Nat.zero_add,
        show ¬ ((0 : Nat) = 1) from by decide, if_false]
  · by_cases hb : b = 0
    · simp [hb]
    · simp only [hb, if_false]
      rw [kHead_even b (by omega), kHead_odd b (by omega), Q_exact P hP b (by omega), mulMono_add]
      have e1 : (2 * (b : Int)).natAbs = 2 * b := by omega
      have e2 : (-(2 * (b : Int))).natAbs = 2 * b := by omega
      have c1 : ¬ (cf = true ∧ 2 * b = 1) := fun h => by omega
      have c2 : ¬ (cf = true ∧ 2 * b + 1 = 1) := fun h => by omega
      rw [e1, e2, if_neg c1, if_neg c2]

theorem tsum_ite_add (F G : Nat → PS) :
    tsum (fun b => if b = 0 then zeroPS else add (F b) (G b))
      = add (tsum (fun b => if b = 0 then zeroPS else F b)) (tsum (fun b => if b = 0 then zeroPS else G b)) := by
  rw [← tsum_add]
  refine tsum_congr' (fun b => ?_)
  by_cases hb : b = 0
  · simp only [hb, if_true]; funext n m; simp [add, zeroPS]
  · simp only [hb, if_false]

/-- eq:app-E split into its two halves -/
theorem E_split (P : Nat → PS) (s : Nat) :
    EV P s = add (Ehalf P (2 * s) (decide (s = 0))) (Ehalf P (2 * s + 2) false) := by
  simp only [EV, Ehalf, B0s]
  rw [tsum_ite_add]
  have : (if decide (s = 0) = true then B0z P else B0 P) = (if s = 0 then B0z P else B0 P) := by
    by_cases h : s = 0 <;> simp [h]
  rw [this]
  funext n m; simp only [add, Bool.false_eq_true, if_false]
  have e : ∀ b, max (2 * s + 2) (2 * b) = max (2 * s + 2) (2 * b) := fun _ => rfl
  omega

end M3
