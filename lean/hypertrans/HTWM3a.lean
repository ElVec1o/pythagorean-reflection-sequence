import HTWM1
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Int.Interval

/-!
# HTWM3a: the printed state, its weights and kappa (light part of L14)

A state `(k, y, d, ε)` of the printed walker (F/s2), the weights `w_j`, the table `κ`, and its
dictionary with the `M3.Elt` of the formal proof of `metricAll`: `t = ζ⁻¹`,
`kstar = -k`, `d_Lean(i) = y(-i-1)`.  No complex numbers and no `EltBridge` here.
-/
namespace HTWM

open M3

/-- a state of the walker -/
structure St where
  k : ℤ
  y : ℤ → ℤ
  d : ℤ
  e : ℤ
  hd : d = 1 ∨ d = -1
  he : e = 1 ∨ e = -1
  hpar : ∀ j, y j % 2 = 1 ↔ (0 ≤ j ∧ j < k) ∨ (k ≤ j ∧ j < 0)
  hfin : (Function.support y).Finite

namespace St
variable (X : St)

/-- a window containing the support and `k` -/
noncomputable def N : ℕ := X.k.natAbs + ∑ j ∈ X.hfin.toFinset, (j.natAbs + 1)

theorem N_ge_k : X.k.natAbs ≤ X.N := by unfold N; omega

theorem N_ge_y {j : ℤ} (h : X.y j ≠ 0) : j.natAbs + 1 ≤ X.N := by
  have hm : j ∈ X.hfin.toFinset := by simpa using h
  have := Finset.single_le_sum (f := fun i : ℤ => i.natAbs + 1) (fun _ _ => Nat.zero_le _) hm
  unfold N; simp only at this; omega

/-- the element of `M3.Elt`: `kstar = -k`, `ε_Lean = ε d`, `δ = [d = -1]`, `d_Lean(i) = y(-i-1)` -/
noncomputable def gM : M3.Elt where
  k := -X.k
  eps := X.e * X.d
  delta := decide (X.d = -1)
  d := fun i => X.y (-i - 1)
  N := X.N
  heps := by rcases X.hd with h | h <;> rcases X.he with h' | h' <;> simp [h, h']
  hpar := fun j => by
    have h := X.hpar (-j - 1)
    show (X.y (-j - 1) - M3.trav (-X.k) j) % 2 = 0
    unfold M3.trav
    split <;> (try split) <;> omega
  hsupp := fun j hj => by
    have := X.N_ge_y hj
    omega
  hk := by have := X.N_ge_k; omega

@[simp] theorem gM_d (i : ℤ) : X.gM.d i = X.y (-i - 1) := rfl
@[simp] theorem gM_k : X.gM.k = -X.k := rfl


/-! ### weights and the table -/

def Pt (v : ℤ) : Prop := v = 0 ∨ v = X.k ∨ X.y v ≠ 0 ∨ X.y (v - 1) ≠ 0

def InHull (j : ℤ) : Prop := (∃ v, v ≤ j ∧ X.Pt v) ∧ (∃ v, j + 1 ≤ v ∧ X.Pt v)

open Classical in
/-- the weight `w_j` of the printed formula -/
noncomputable def wt (j : ℤ) : ℕ :=
  if X.y j ≠ 0 then (X.y j).natAbs else if X.InHull j then 2 else 0

/-- the table `κ` of the printed Corollary 2.5 -/
noncomputable def kappa : ℕ :=
  if 0 < X.k then M3.ksPos (X.y 0) (X.wt (-1)) + M3.kePos X.d X.e (X.y X.k) (X.wt X.k) (X.y (X.k - 1))
  else if X.k < 0 then M3.ksNeg (X.y 0) (X.wt 0) (X.y (-1)) +
    M3.keNeg X.d X.e (X.y X.k) (X.y (X.k - 1)) (X.wt (X.k - 1))
  else M3.kZero X.d X.e (X.y 0) (X.wt 0) (X.y (-1)) (X.wt (-1))

theorem occ_iff (i : ℤ) : X.gM.occ i ↔ X.y (-i - 1) ≠ 0 := by
  constructor
  · intro h; exact X.gM.occ_d h
  · intro h; exact Or.inl h

theorem hull_iff (j : ℤ) : X.InHull j ↔ X.gM.A ≤ -j - 1 ∧ -j - 1 ≤ X.gM.B := by
  have hA := X.gM.A_spec
  have hB := X.gM.B_spec
  have hr := X.gM.rng
  have oc : ∀ v, X.y v ≠ 0 → X.gM.A ≤ -v - 1 ∧ -v - 1 ≤ X.gM.B := by
    intro v hv
    have h : X.gM.occ (-v - 1) := (X.occ_iff _).2 (by
      have e : -(-v - 1) - 1 = v := by omega
      rw [e]; exact hv)
    exact ⟨hA.2.1 _ h, hB.2.1 _ h⟩
  have hk : X.gM.k = -X.k := rfl
  constructor
  · rintro ⟨⟨v1, hv1, hp1⟩, ⟨v2, hv2, hp2⟩⟩
    constructor
    · unfold Pt at hp2
      rcases hp2 with h | h | h | h
      · omega
      · omega
      · have := oc v2 h; omega
      · have := oc (v2 - 1) h; omega
    · unfold Pt at hp1
      rcases hp1 with h | h | h | h
      · omega
      · omega
      · have := oc v1 h; omega
      · have := oc (v1 - 1) h; omega
  · rintro ⟨h1, h2⟩
    constructor
    · by_cases hb : X.gM.B = -1
      · exact ⟨0, by omega, Or.inl rfl⟩
      · have hoc := hB.2.2 (by omega)
        have hy := (X.occ_iff _).1 hoc
        refine ⟨-X.gM.B - 1, by omega, Or.inr (Or.inr (Or.inl ?_))⟩
        have e : -X.gM.B - 1 = -X.gM.B - 1 := rfl
        have e2 : -(X.gM.B) - 1 = -X.gM.B - 1 := rfl
        exact hy
    · by_cases ha : X.gM.A = 0
      · exact ⟨0, by omega, Or.inl rfl⟩
      · have hoc := hA.2.2 (by omega)
        have hy := (X.occ_iff _).1 hoc
        refine ⟨-X.gM.A, by omega, Or.inr (Or.inr (Or.inr ?_))⟩
        have e : -X.gM.A - 1 = -X.gM.A - 1 := rfl
        exact hy


theorem wt_eq (j : ℤ) : X.wt j = X.gM.Wg (-j - 1) := by
  have e : -(-j - 1) - 1 = j := by omega
  rw [M3.Elt.Wg_eq, gM_d, e]
  unfold wt
  by_cases hy : X.y j ≠ 0
  · rw [if_pos hy, if_pos hy]
  · rw [if_neg hy, if_neg hy]
    have := X.hull_iff j
    by_cases hh : X.InHull j
    · rw [if_pos hh, if_pos (this.1 hh)]
    · rw [if_neg hh, if_neg (fun h => hh (this.2 h))]

theorem dP_eq : X.gM.dP = X.d := by
  unfold M3.Elt.dP gM
  rcases X.hd with h | h <;> simp [h]

theorem eP_eq : X.gM.eP = X.e := by
  unfold M3.Elt.eP gM
  rcases X.hd with h | h <;> rcases X.he with h' | h' <;> simp [h, h']

theorem kappa_eq : X.kappa = X.gM.kap := by
  unfold kappa M3.Elt.kap
  rw [X.dP_eq, X.eP_eq]
  have w0 : X.gM.Wg 0 = X.wt (-1) := by rw [X.wt_eq]; rfl
  have w1 : X.gM.Wg (-1) = X.wt 0 := by rw [X.wt_eq]; rfl
  have wk : X.gM.Wg (X.gM.k - 1) = X.wt X.k := by
    rw [X.wt_eq]; show _ = X.gM.Wg (-X.k - 1); rfl
  have wk' : X.gM.Wg X.gM.k = X.wt (X.k - 1) := by
    rw [X.wt_eq]; show X.gM.Wg (-X.k) = X.gM.Wg (-(X.k - 1) - 1); congr 1; omega
  have d0 : X.gM.d (-1) = X.y 0 := by rw [gM_d]; rfl
  have d1 : X.gM.d 0 = X.y (-1) := by rw [gM_d]; rfl
  have dk : X.gM.d (X.gM.k - 1) = X.y X.k := by
    rw [gM_d, gM_k]; congr 1; omega
  have dk' : X.gM.d X.gM.k = X.y (X.k - 1) := by
    rw [gM_d, gM_k]; congr 1; omega
  by_cases h1 : 0 < X.k
  · have h2 : X.gM.k < 0 := by rw [gM_k]; omega
    rw [if_pos h1, if_pos h2, w0, dk, wk, dk', d0]
  · by_cases h3 : X.k < 0
    · have h2 : ¬ X.gM.k < 0 := by rw [gM_k]; omega
      have h4 : 0 < X.gM.k := by rw [gM_k]; omega
      rw [if_neg h1, if_pos h3, if_neg h2, if_pos h4, w1, d0, d1, dk, dk', wk']
    · have h2 : ¬ X.gM.k < 0 := by rw [gM_k]; omega
      have h4 : ¬ 0 < X.gM.k := by rw [gM_k]; omega
      rw [if_neg h1, if_neg h3, if_neg h2, if_neg h4, d0, d1, w0, w1]

end St

/-! ### L17: sums over `ℤ` -/

theorem nsum_eq_Ico_w (f : ℤ → ℕ) (a : ℤ) :
    ∀ n : ℕ, M3.nsum f a n = ∑ j ∈ Finset.Ico a (a + n), f j
  | 0 => by simp [M3.nsum]
  | n + 1 => by
    have e : Finset.Ico a (a + ((n + 1 : ℕ) : ℤ)) = insert (a + n) (Finset.Ico a (a + n)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; push_cast; omega
    rw [e, Finset.sum_insert (by simp), M3.nsum_succ, nsum_eq_Ico_w f a n]
    omega

theorem finsum_eq_nsum (F : ℤ → ℕ) (c a : ℤ) (n : ℕ)
    (h : ∀ j, F j ≠ 0 → a ≤ c - j ∧ c - j < a + n) :
    ∑ᶠ j, F j = M3.nsum (fun i => F (c - i)) a n := by
  rw [nsum_eq_Ico_w]
  have hs : Function.support F ⊆ ↑(Finset.image (fun i => c - i) (Finset.Ico a (a + (n : ℤ)))) := by
    intro j hj
    have := h j hj
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_Ico]
    exact ⟨c - j, ⟨this.1, this.2⟩, by omega⟩
  rw [finsum_eq_sum_of_support_subset F hs, Finset.sum_image]
  intro x _ y _ hxy
  simp only at hxy
  omega


/-! ### L18 (light form): the metric in the printed weight form -/

namespace St
variable (X : St)

/-- the turn term at a vertex -/
noncomputable def tauv (v : ℤ) : ℕ := if v = 0 ∨ v = X.k then 0 else (X.wt v - X.wt (v - 1)) / 2

theorem sum_wt : ∑ᶠ j, X.wt j = X.gM.sumW := by
  have hA := X.gM.A_spec; have hB := X.gM.B_spec
  have := finsum_eq_nsum X.wt (-1) X.gM.A (X.gM.B - X.gM.A + 1).toNat (fun j hj => by
    rw [X.wt_eq] at hj
    have : ¬ (-j - 1 < X.gM.A ∨ X.gM.B < -j - 1) := fun h => hj (X.gM.Wg_out h)
    omega)
  rw [this]
  unfold M3.Elt.sumW
  exact M3.nsum_congrw (fun s _ _ => by
    rw [X.wt_eq]; congr 1; omega)

theorem sum_tau : ∑ᶠ v, X.tauv v = X.gM.turns := by
  have hA := X.gM.A_spec; have hB := X.gM.B_spec
  have := finsum_eq_nsum X.tauv 0 X.gM.A (X.gM.B - X.gM.A + 2).toNat (fun v hv => by
    unfold tauv at hv
    by_cases h : v = 0 ∨ v = X.k
    · rw [if_pos h] at hv; exact absurd rfl hv
    · rw [if_neg h] at hv
      have h1 : X.wt v ≠ 0 := fun h0 => hv (by rw [h0]; omega)
      rw [X.wt_eq] at h1
      have : ¬ (-v - 1 < X.gM.A ∨ X.gM.B < -v - 1) := fun h' => h1 (X.gM.Wg_out h')
      omega)
  rw [this]
  unfold M3.Elt.turns
  refine M3.nsum_congrw (fun s _ _ => ?_)
  unfold tauv M3.Elt.tn M3.half
  have h1 : (0 - s = 0 ∨ 0 - s = X.k) ↔ (s = 0 ∨ s = X.gM.k) := by rw [gM_k]; omega
  by_cases h : s = 0 ∨ s = X.gM.k
  · rw [if_pos (h1.2 h), if_pos h]
  · rw [if_neg (fun h' => h (h1.1 h')), if_neg h, X.wt_eq, X.wt_eq]
    have e1 : -(0 - s) - 1 = s - 1 := by omega
    have e2 : -(0 - s - 1) - 1 = s := by omega
    rw [e1, e2]

theorem weight_form (hX : ¬ (X.k = 0 ∧ ∀ j, X.y j = 0)) :
    X.gM.lRTrue + 2 * X.gM.cTrue + (if X.d = -1 then 1 else 0) =
      2 * (∑ᶠ j, X.wt j + ∑ᶠ v, X.tauv v + X.kappa) := by
  have hne : ¬ (X.gM.k = 0 ∧ ∀ j, X.gM.d j = 0) := by
    rintro ⟨h1, h2⟩
    exact hX ⟨by rw [gM_k] at h1; omega, fun j => by
      have := h2 (-j - 1); rw [gM_d] at this
      have e : -(-j - 1) - 1 = j := by omega
      rw [e] at this; exact this⟩
  have key := X.gM.lR_c_eq hne
  have hd : (if X.gM.delta then 1 else 0) = (if X.d = -1 then 1 else 0) := by
    unfold gM; simp
  rw [← hd, X.sum_wt, X.sum_tau, X.kappa_eq]
  exact key

end St
end HTWM
