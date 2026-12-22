import HTWM0

/-!
# HTWM1: weights, turns and the table kappa (printed word metric, step 1)
Finite sums (L1), weights (L2), cTrue as a sum over sites (L3), unmarked sites (L4),
the metric in weight form (L10).  Core Lean only.
-/
namespace M3

/-! ## L1: finite sums -/

theorem nsum_congrw {f h : Int → Nat} {a : Int} {n : Nat}
    (H : ∀ s, a ≤ s → s < a + n → f s = h s) : nsum f a n = nsum h a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [nsum_succ, nsum_succ, ih (fun s h1 h2 => H s h1 (by omega)), H (a + n) (by omega) (by omega)]

theorem nsum_add (f h : Int → Nat) (a : Int) (n : Nat) :
    nsum (fun s => f s + h s) a n = nsum f a n + nsum h a n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [nsum_succ, nsum_succ, nsum_succ, ih]; omega

theorem nsum_mul (c : Nat) (f : Int → Nat) (a : Int) (n : Nat) :
    nsum (fun s => c * f s) a n = c * nsum f a n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [nsum_succ, nsum_succ, ih, Nat.mul_add]

theorem nsum_first (f : Int → Nat) (a : Int) (n : Nat) :
    nsum f a (n+1) = f a + nsum f (a+1) n := by
  induction n with
  | zero => simp [nsum_succ, nsum_zero]
  | succ n ih =>
    rw [nsum_succ, ih, nsum_succ f (a+1) n]
    have : a + 1 + (n : Int) = a + ((n + 1 : Nat) : Int) := by omega
    rw [this]; omega

/-- two sums that agree except at `p` -/
theorem nsum_off1 {f h : Int → Nat} {a p : Int} {n : Nat} (hp : a ≤ p ∧ p < a + n)
    (H : ∀ s, a ≤ s → s < a + n → s ≠ p → f s = h s) :
    nsum f a n + h p = nsum h a n + f p := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [nsum_succ, nsum_succ]
    by_cases hpn : p = a + n
    · subst hpn
      have : nsum f a n = nsum h a n :=
        nsum_congrw (fun s h1 h2 => H s h1 (by omega) (by omega))
      omega
    · have := ih (by omega) (fun s h1 h2 h3 => H s h1 (by omega) h3)
      have := H (a + n) (by omega) (by omega) (by omega)
      omega

theorem nsum_off2 {f h : Int → Nat} {a p r : Int} {n : Nat} (hp : a ≤ p ∧ p < a + n)
    (hr : a ≤ r ∧ r < a + n) (hpr : p ≠ r)
    (H : ∀ s, a ≤ s → s < a + n → s ≠ p → s ≠ r → f s = h s) :
    nsum f a n + h p + h r = nsum h a n + f p + f r := by
  have h1 := nsum_off1 (f := f) (h := fun s => if s = p then h s else f s) (a := a) (p := p) (n := n) hp
    (fun s _ _ hs => by simp [hs])
  have h2 := nsum_off1 (f := fun s => if s = p then h s else f s) (h := h) (a := a) (p := r) (n := n) hr
    (fun s h1 h2 hs => by
      by_cases hsp : s = p
      · simp [hsp]
      · simp [hsp]; exact H s h1 h2 hsp hs)
  have e1 : (if p = p then h p else f p) = h p := if_pos rfl
  have e2 : (if r = p then h r else f r) = f r := if_neg (Ne.symm hpr)
  have h1' : nsum f a n + (if p = p then h p else f p) = nsum (fun s => if s = p then h s else f s) a n + f p := h1
  have h2' : nsum (fun s => if s = p then h s else f s) a n + h r = nsum h a n + (if r = p then h r else f r) := h2
  rw [e1] at h1'
  rw [e2] at h2'
  omega


/-! ## definitions on elements -/

namespace Elt
variable (g : Elt)

/-- hull weight of edge `i` -/
def Wg (i : Int) : Nat := if g.A ≤ i ∧ i ≤ g.B then g.mu i else 0
def cc (s : Int) : Nat := if g.cut s ∧ ((g.A < s ∧ s ≤ g.B) ∨ (g.SFb ∧ s = 0)) then 1 else 0
def tn (s : Int) : Nat := if s = 0 ∨ s = g.k then 0 else half (g.Wg (s-1)) (g.Wg s)
def sumW : Nat := nsum g.Wg g.A (g.B - g.A + 1).toNat
def turns : Nat := nsum g.tn g.A (g.B - g.A + 2).toNat
/-- printed `d` -/
def dP : Int := if g.delta then -1 else 1
/-- printed `ε` -/
def eP : Int := if g.delta then -g.eps else g.eps
def kap : Nat :=
  if g.k < 0 then ksPos (g.d (-1)) (g.Wg 0) + kePos g.dP g.eP (g.d (g.k-1)) (g.Wg (g.k-1)) (g.d g.k)
  else if 0 < g.k then ksNeg (g.d (-1)) (g.Wg (-1)) (g.d 0) + keNeg g.dP g.eP (g.d (g.k-1)) (g.d g.k) (g.Wg g.k)
  else kZero g.dP g.eP (g.d (-1)) (g.Wg (-1)) (g.d 0) (g.Wg 0)

/-! ## L2: the weights -/

theorem f_bd (i : Int) : -1 ≤ g.f i ∧ g.f i ≤ 1 := by
  unfold f trav; split <;> (try split) <;> omega

theorem par (i : Int) : (g.d i - g.f i) % 2 = 0 := g.hpar i

theorem occ_d {i : Int} (h : g.occ i) : g.d i ≠ 0 := by
  have h1 := g.par i; have h2 := g.f_bd i
  unfold occ at h; omega

theorem d_out {i : Int} (h : i < g.A ∨ g.B < i) : g.d i = 0 ∧ g.f i = 0 := by
  have hA := g.A_spec; have hB := g.B_spec
  by_cases ho : g.occ i
  · have := hA.2.1 i ho; have := hB.2.1 i ho; omega
  · unfold occ at ho; omega

theorem d_hull {i : Int} (h : g.d i ≠ 0) : g.A ≤ i ∧ i ≤ g.B := by
  refine Classical.byContradiction fun hc => ?_
  have := g.d_out (i := i) (by omega); omega

theorem Wg_eq (i : Int) : g.Wg i =
    if g.d i ≠ 0 then (g.d i).natAbs else if g.A ≤ i ∧ i ≤ g.B then 2 else 0 := by
  have h1 := g.par i; have h2 := g.f_bd i
  by_cases hd : g.d i ≠ 0
  · have hh := g.d_hull hd
    rw [if_pos hd]; unfold Wg; rw [if_pos hh]; unfold mu
    by_cases h3 : g.d i = 0 ∧ g.f i = 0
    · exact absurd h3.1 hd
    · rw [if_neg h3]; omega
  · have hd' : g.d i = 0 := by omega
    have hf : g.f i = 0 := by omega
    rw [if_neg hd]; unfold Wg
    by_cases hh : g.A ≤ i ∧ i ≤ g.B
    · rw [if_pos hh, if_pos hh]; unfold mu; rw [if_pos ⟨hd', hf⟩]
    · rw [if_neg hh, if_neg hh]

theorem Wg_Wt (i : Int) : Wt (g.d i) (g.Wg i) := by
  rw [Wg_eq]; unfold Wt
  by_cases hd : g.d i = 0
  · rw [if_neg (by omega)]; right; refine ⟨hd, ?_⟩; split <;> omega
  · rw [if_pos hd]; left; exact ⟨hd, rfl⟩

theorem Wg_cases (i : Int) :
    (g.d i ≠ 0 ∧ g.Wg i = (g.d i).natAbs) ∨
    (g.d i = 0 ∧ (g.A ≤ i ∧ i ≤ g.B) ∧ g.Wg i = 2) ∨
    (g.d i = 0 ∧ ¬ (g.A ≤ i ∧ i ≤ g.B) ∧ g.Wg i = 0) := by
  rw [Wg_eq]
  by_cases hd : g.d i = 0
  · rw [if_neg (by omega)]
    by_cases hh : g.A ≤ i ∧ i ≤ g.B
    · rw [if_pos hh]; exact Or.inr (Or.inl ⟨hd, hh, rfl⟩)
    · rw [if_neg hh]; exact Or.inr (Or.inr ⟨hd, hh, rfl⟩)
  · rw [if_pos hd]; exact Or.inl ⟨hd, rfl⟩

theorem Wg_out {i : Int} (h : i < g.A ∨ g.B < i) : g.Wg i = 0 := by
  unfold Wg; split <;> omega

theorem rng : g.A ≤ 0 ∧ 0 ≤ g.B + 1 ∧ g.A ≤ g.k ∧ g.k ≤ g.B + 1 := by
  have hA := g.A_spec; have hB := g.B_spec
  have hp := g.par (g.k - 1); have hq := g.par g.k
  have hf1 := g.f_bd (g.k-1); have hf2 := g.f_bd g.k
  refine ⟨hA.1, by omega, ?_, ?_⟩
  · by_cases hk : g.k < 0
    · have : g.f g.k = -1 := by unfold f trav; split <;> (try split) <;> omega
      have := g.occ_d (i := g.k) (Or.inr (by omega))
      have := hA.2.1 g.k (Or.inr (by omega)); omega
    · omega
  · by_cases hk : 0 < g.k
    · have : g.f (g.k - 1) = 1 := by unfold f trav; split <;> (try split) <;> omega
      have := hB.2.1 (g.k - 1) (Or.inr (by omega)); omega
    · omega


/-! ## L3: `cTrue` as a sum over all sites -/

theorem SFb_AB (h : g.SFb) : g.A = 0 ∧ 0 ≤ g.B := by
  have hS := (g.SFb_iff).1 h
  obtain ⟨hk, hd, hn, j, hj0, hj⟩ := hS
  have hA := g.A_spec; have hB := g.B_spec
  constructor
  · refine Classical.byContradiction fun hc => ?_
    have := hA.2.2 (by omega)
    have := g.occ_d this
    have := hn g.A (by omega)
    omega
  · have : g.occ j := Or.inl hj
    have := hB.2.1 j this; omega

theorem cTrue_eq_cc : g.cTrue = nsum g.cc g.A (g.B - g.A + 2).toNat := by
  have hA := g.A_spec; have hB := g.B_spec
  unfold cTrue
  by_cases hS : g.SFb
  · obtain ⟨hA0, hB0⟩ := g.SFb_AB hS
    have hn : (g.B - g.A + 2).toNat = (g.B - g.A).toNat + 1 + 1 := by omega
    rw [hn, nsum_succ, nsum_first]
    have e1 : nsum (fun s => if g.cut s then 1 else 0) (g.A + 1) (g.B - g.A).toNat
        = nsum g.cc (g.A + 1) (g.B - g.A).toNat :=
      nsum_congrw (fun s h1 h2 => by
        unfold cc
        by_cases hc : g.cut s
        · rw [if_pos hc, if_pos ⟨hc, Or.inl ⟨by omega, by omega⟩⟩]
        · rw [if_neg hc, if_neg (fun h => hc h.1)])
    have e2 : g.cc (g.A + ((g.B - g.A).toNat + 1 : Nat)) = 0 := by
      unfold cc; rw [if_neg]; omega
    have e3 : g.cc g.A = if g.cut 0 then 1 else 0 := by
      unfold cc
      by_cases hc : g.cut 0
      · rw [if_pos, if_pos hc]; rw [hA0] at *; exact ⟨hc, Or.inr ⟨hS, rfl⟩⟩
      · rw [if_neg, if_neg hc]; rw [hA0] at *; exact fun h => hc h.1
    have e4 : (if g.SFb ∧ g.cut 0 then 1 else 0) = if g.cut 0 then 1 else 0 := by
      by_cases c : g.cut 0 <;> simp [hS, c]
    rw [e1, e2, e3, e4]; omega
  · have e4 : (if g.SFb ∧ g.cut 0 then 1 else 0) = 0 := by simp [hS]
    have hz : ∀ s, g.cc s = if g.cut s ∧ (g.A < s ∧ s ≤ g.B) then 1 else 0 := by
      intro s; unfold cc
      by_cases h : g.cut s ∧ ((g.A < s ∧ s ≤ g.B) ∨ (g.SFb ∧ s = 0))
      · rw [if_pos h, if_pos]; rcases h with ⟨h1, h2 | h2⟩
        · exact ⟨h1, h2⟩
        · exact absurd h2.1 hS
      · rw [if_neg h, if_neg]; intro h'; exact h ⟨h'.1, Or.inl h'.2⟩
    by_cases hAB : g.A ≤ g.B
    · have hn : (g.B - g.A + 2).toNat = (g.B - g.A).toNat + 1 + 1 := by omega
      rw [hn, nsum_succ, nsum_first]
      have e1 : nsum (fun s => if g.cut s then 1 else 0) (g.A + 1) (g.B - g.A).toNat
          = nsum g.cc (g.A + 1) (g.B - g.A).toNat :=
        nsum_congrw (fun s h1 h2 => by
          rw [hz]
          by_cases hc : g.cut s
          · rw [if_pos hc, if_pos ⟨hc, by omega, by omega⟩]
          · rw [if_neg hc, if_neg (fun h => hc h.1)])
      have e2 : g.cc (g.A + ((g.B - g.A).toNat + 1 : Nat)) = 0 := by
        rw [hz, if_neg]; intro h; omega
      have e3 : g.cc g.A = 0 := by rw [hz, if_neg]; intro h; omega
      rw [e1, e2, e3, e4]; omega
    · have hn : (g.B - g.A + 2).toNat = 1 := by omega
      have hm : (g.B - g.A).toNat = 0 := by omega
      rw [hn, hm, nsum_succ, nsum_zero, nsum_zero, e4, hz, if_neg]
      intro h; omega


/-! ## L4: unmarked sites -/

end Elt

theorem site_arith (A B s R L : Int) (a b c : Nat) (h1 : A ≤ s) (h2 : s ≤ B + 1) (h0 : s ≠ 0)
    (hpar : (R - L) % 2 = 0) (hc1 : c ≤ 1) (hc2 : c = 1 ↔ (R = 0 ∧ L = 0 ∧ A < s ∧ s ≤ B))
    (hA0 : A ≤ 0) (hB0 : -1 ≤ B)
    (hAo : A = s → L ≠ 0) (hBo : s = B + 1 → R ≠ 0)
    (wa : (R ≠ 0 ∧ (a : Int) = R.natAbs) ∨ (R = 0 ∧ (A ≤ s - 1 ∧ s - 1 ≤ B) ∧ a = 2) ∨
          (R = 0 ∧ ¬ (A ≤ s - 1 ∧ s - 1 ≤ B) ∧ a = 0))
    (wb : (L ≠ 0 ∧ (b : Int) = L.natAbs) ∨ (L = 0 ∧ (A ≤ s ∧ s ≤ B) ∧ b = 2) ∨
          (L = 0 ∧ ¬ (A ≤ s ∧ s ≤ B) ∧ b = 0)) :
    max R.natAbs L.natAbs + 2 * c = b + 2 * ((a - b) / 2) := by
  rcases wa with ⟨a1, a2⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;>
    rcases wb with ⟨b1, b2⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ <;> omega

namespace Elt
variable (g : Elt)

theorem alpha_unmarked {s : Int} (h0 : s ≠ 0) (hk : s ≠ g.k) : g.alpha s = g.d (s-1) := by
  unfold alpha vArr vL vD; simp [h0, hk]

theorem beta_unmarked {s : Int} (hk : s ≠ g.k) : g.beta s = g.d s := by
  unfold beta vR vD; simp [hk]

theorem Phi_unmarked {s : Int} (h0 : s ≠ 0) (hk : s ≠ g.k) : g.Phi s = g.f (s-1) := by
  unfold Phi vArr vL vD; simp [h0, hk]

theorem f_shift {s : Int} (h0 : s ≠ 0) (hk : s ≠ g.k) : g.f (s-1) = g.f s := by
  unfold f trav; split <;> split <;> (try split) <;> (try split) <;> omega

theorem site_unmarked {s : Int} (h1 : g.A ≤ s) (h2 : s ≤ g.B + 1) (h0 : s ≠ 0) (hk : s ≠ g.k) :
    g.site s + 2 * g.cc s = g.Wg s + 2 * g.tn s := by
  have hA := g.A_spec; have hB := g.B_spec
  have hp1 := g.par (s-1); have hp2 := g.par s
  have hfs := g.f_shift h0 hk
  have hfb := g.f_bd s
  have ha := g.alpha_unmarked h0 hk
  have hb := g.beta_unmarked hk
  have hP := g.Phi_unmarked h0 hk
  have hcut : g.cut s ↔ g.d (s-1) = 0 ∧ g.d s = 0 := by
    unfold cut; rw [ha, hb, hP]
    constructor
    · rintro ⟨a, b, _⟩; exact ⟨a, b⟩
    · rintro ⟨a, b⟩; exact ⟨a, b, by omega⟩
  have hcc : g.cc s = if (g.d (s-1) = 0 ∧ g.d s = 0 ∧ g.A < s ∧ s ≤ g.B) then 1 else 0 := by
    unfold cc
    by_cases hc : g.d (s-1) = 0 ∧ g.d s = 0 ∧ g.A < s ∧ s ≤ g.B
    · rw [if_pos hc, if_pos]
      exact ⟨hcut.2 ⟨hc.1, hc.2.1⟩, Or.inl ⟨hc.2.2.1, hc.2.2.2⟩⟩
    · rw [if_neg hc, if_neg]
      rintro ⟨c1, c2 | c2⟩
      · have := hcut.1 c1; exact hc ⟨this.1, this.2, c2⟩
      · exact absurd c2.2 h0
  have hAocc : g.A = s → g.d s ≠ 0 := by
    intro h; have := hA.2.2 (by omega); have := g.occ_d this; rw [← h]; exact this
  have hBocc : s = g.B + 1 → g.d (s-1) ≠ 0 := by
    intro h; have := hB.2.2 (by omega); have := g.occ_d this
    have e : s - 1 = g.B := by omega
    rw [e]; exact this
  have hsite : g.site s = max (g.d (s-1)).natAbs (g.d s).natAbs := by
    unfold site; rw [ha, hb]
  have htn : g.tn s = half (g.Wg (s-1)) (g.Wg s) := by
    unfold tn; rw [if_neg]; omega
  have hc1 : g.cc s ≤ 1 := by rw [hcc]; split <;> omega
  have hc2 : g.cc s = 1 ↔ (g.d (s-1) = 0 ∧ g.d s = 0 ∧ g.A < s ∧ s ≤ g.B) := by
    rw [hcc]; split <;> simp_all
  have wa := g.Wg_cases (s-1)
  have wb := g.Wg_cases s
  rw [hsite, htn]
  unfold half
  exact site_arith g.A g.B s _ _ _ _ _ h1 h2 h0 (by omega) hc1 hc2 hA.1 hB.1 hAocc hBocc
    (by rcases wa with ⟨a1, a2⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
        · exact Or.inl ⟨a1, by omega⟩
        · exact Or.inr (Or.inl ⟨a1, a2, a3⟩)
        · exact Or.inr (Or.inr ⟨a1, a2, a3⟩))
    (by rcases wb with ⟨a1, a2⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
        · exact Or.inl ⟨a1, by omega⟩
        · exact Or.inr (Or.inl ⟨a1, a2, a3⟩)
        · exact Or.inr (Or.inr ⟨a1, a2, a3⟩))


/-! ## L10: the marked sites -/

theorem dP_cases : g.dP = 1 ∨ g.dP = -1 := by unfold dP; split <;> simp
theorem eP_cases : g.eP = 1 ∨ g.eP = -1 := by
  have := g.heps; unfold eP; split <;> omega
theorem dP_true (h : g.delta = true) : g.dP = -1 := by simp [dP, h]
theorem dP_false (h : g.delta = false) : g.dP = 1 := by simp [dP, h]
theorem eP_true (h : g.delta = true) : g.eP = -g.eps := by simp [eP, h]
theorem eP_false (h : g.delta = false) : g.eP = g.eps := by simp [eP, h]

theorem alpha_k (hk0 : g.k ≠ 0) :
    g.alpha g.k = g.d (g.k-1) + (if g.dP = 1 then g.eP else 0) := by
  unfold alpha vArr vL vD
  cases hδ : g.delta
  · rw [dP_false g hδ, eP_false g hδ]; simp [hk0]
  · rw [dP_true g hδ]; simp [hk0]

theorem beta_k : g.beta g.k = g.d g.k + (if g.dP = 1 then 0 else g.eP) := by
  unfold beta vR vD
  cases hδ : g.delta
  · rw [dP_false g hδ]; simp
  · rw [dP_true g hδ, eP_true g hδ]; simp; omega

theorem Phi_k (hk0 : g.k ≠ 0) : g.Phi g.k = g.f (g.k-1) - (if g.delta then 0 else 1) := by
  unfold Phi vArr vL vD
  cases hδ : g.delta <;> simp [hk0]

theorem alpha_0 (hk0 : g.k ≠ 0) : g.alpha 0 = g.d (-1) - 1 := by
  unfold alpha vArr vL vD
  cases hδ : g.delta <;> simp [Ne.symm hk0]

theorem beta_0 (hk0 : g.k ≠ 0) : g.beta 0 = g.d 0 := by
  unfold beta vR vD
  cases hδ : g.delta <;> simp [Ne.symm hk0]

theorem Phi_0 (hk0 : g.k ≠ 0) : g.Phi 0 = g.f (-1) + 1 := by
  unfold Phi vArr vL vD
  cases hδ : g.delta <;> simp [Ne.symm hk0]

theorem alpha_z (hk0 : g.k = 0) :
    g.alpha 0 = g.d (-1) - 1 + (if g.dP = 1 then g.eP else 0) := by
  unfold alpha vArr vL vD
  cases hδ : g.delta
  · rw [dP_false g hδ, eP_false g hδ]; simp [hk0]
  · rw [dP_true g hδ]; simp [hk0]

theorem beta_z (hk0 : g.k = 0) : g.beta 0 = g.d 0 + (if g.dP = 1 then 0 else g.eP) := by
  unfold beta vR vD
  cases hδ : g.delta
  · rw [dP_false g hδ]; simp
  · rw [dP_true g hδ, eP_true g hδ]; simp [hk0]; omega

theorem Phi_z (hk0 : g.k = 0) : g.Phi 0 = g.f (-1) + (if g.delta then 1 else 0) := by
  unfold Phi vArr vL vD
  cases hδ : g.delta <;> simp [hk0]


theorem f_neg_k (hk : g.k < 0) : g.f g.k = -1 ∧ g.f (g.k - 1) = 0 ∧ g.f (-1) = -1 ∧ g.f 0 = 0 := by
  unfold f trav; refine ⟨?_, ?_, ?_, ?_⟩ <;> split <;> (try split) <;> omega

theorem f_pos_k (hk : 0 < g.k) : g.f g.k = 0 ∧ g.f (g.k - 1) = 1 ∧ g.f (-1) = 0 ∧ g.f 0 = 1 := by
  unfold f trav; refine ⟨?_, ?_, ?_, ?_⟩ <;> split <;> (try split) <;> omega

theorem f_zero_k (hk : g.k = 0) : g.f (-1) = 0 ∧ g.f 0 = 0 := by
  unfold f trav; refine ⟨?_, ?_⟩ <;> split <;> (try split) <;> omega

theorem cc_nz {s : Int} (hs : s ≠ 0) :
    g.cc s = if (g.cut s ∧ (g.A < s ∧ s ≤ g.B)) then 1 else 0 := by
  unfold cc
  by_cases h : g.cut s ∧ (g.A < s ∧ s ≤ g.B)
  · rw [if_pos h, if_pos ⟨h.1, Or.inl h.2⟩]
  · rw [if_neg h, if_neg]
    rintro ⟨c1, c2 | c2⟩
    · exact h ⟨c1, c2⟩
    · exact hs c2.2

theorem mark_k_neg (hk : g.k < 0) :
    g.site g.k + 2 * g.cc g.k + (if g.delta then 1 else 0) =
      g.Wg g.k + 2 * kePos g.dP g.eP (g.d (g.k-1)) (g.Wg (g.k-1)) (g.d g.k) := by
  have hk0 : g.k ≠ 0 := by omega
  have ⟨hfk, hfk1, _, _⟩ := g.f_neg_k hk
  have hR : g.d (g.k-1) % 2 = 0 := by have := g.par (g.k-1); omega
  have hL : g.d g.k % 2 = 1 := by have := g.par g.k; omega
  have hWk : g.Wg g.k = (g.d g.k).natAbs := by
    rcases g.Wg_cases g.k with h | h | h
    · exact h.2
    · omega
    · omega
  have key := loc_e_pos (g.d (g.k-1)) (g.d g.k) g.dP g.eP (g.Wg (g.k-1)) hR hL (g.Wg_Wt _)
    g.dP_cases g.eP_cases
  have hsite : g.site g.k = max (g.d (g.k-1) + (if g.dP = 1 then g.eP else 0)).natAbs
      (g.d g.k + (if g.dP = 1 then 0 else g.eP)).natAbs := by
    unfold site; rw [alpha_k g hk0, beta_k]
  have hcut : g.cut g.k ↔ (g.d (g.k-1) + (if g.dP = 1 then g.eP else 0) = 0 ∧
      g.d g.k + (if g.dP = 1 then 0 else g.eP) = 0 ∧
      g.f (g.k-1) - (if g.delta then 0 else 1) = 0) := by
    unfold cut; rw [alpha_k g hk0, beta_k, Phi_k g hk0]
  have hcc : g.cc g.k = if (g.dP = -1 ∧ g.d (g.k-1) = 0 ∧ g.d g.k + g.eP = 0 ∧ g.Wg (g.k-1) = 2)
      then 1 else 0 := by
    rw [cc_nz g hk0]
    have hiff : (g.cut g.k ∧ (g.A < g.k ∧ g.k ≤ g.B)) ↔
        (g.dP = -1 ∧ g.d (g.k-1) = 0 ∧ g.d g.k + g.eP = 0 ∧ g.Wg (g.k-1) = 2) := by
      rw [hcut]
      cases hδ : g.delta
      · rw [dP_false g hδ]; simp [hfk1]
      · rw [dP_true g hδ]
        have hrg := g.rng
        have hep := g.eP_cases
        simp only [Int.reduceEq, ↓reduceIte, hfk1, true_and, and_true, Int.add_zero, Int.sub_self]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3, h4⟩
          have hd : g.d g.k ≠ 0 := by omega
          have := g.d_hull hd
          rcases g.Wg_cases (g.k-1) with w | w | w <;> omega
        · rintro ⟨h1, h2, h3⟩
          have hd : g.d g.k ≠ 0 := by omega
          have := g.d_hull hd
          rcases g.Wg_cases (g.k-1) with w | w | w
          · omega
          · refine ⟨⟨by omega, by omega⟩, by omega, by omega⟩
          · omega
    by_cases hc : (g.dP = -1 ∧ g.d (g.k-1) = 0 ∧ g.d g.k + g.eP = 0 ∧ g.Wg (g.k-1) = 2)
    · rw [if_pos hc, if_pos (hiff.2 hc)]
    · rw [if_neg hc, if_neg (fun h => hc (hiff.1 h))]
  rw [hsite, hcc, hWk]
  have hδ' : (if g.delta then 1 else 0) = (if g.dP = -1 then 1 else 0) := by
    cases hδ : g.delta
    · rw [dP_false g hδ]; simp
    · rw [dP_true g hδ]; simp
  rw [hδ']; exact key


theorem mark_k_pos (hk : 0 < g.k) :
    g.site g.k + 2 * g.cc g.k + (if g.delta then 1 else 0) =
      g.Wg g.k + 2 * keNeg g.dP g.eP (g.d (g.k-1)) (g.d g.k) (g.Wg g.k) := by
  have hk0 : g.k ≠ 0 := by omega
  have ⟨hfk, hfk1, _, _⟩ := g.f_pos_k hk
  have hR : g.d (g.k-1) % 2 = 1 := by have := g.par (g.k-1); omega
  have hL : g.d g.k % 2 = 0 := by have := g.par g.k; omega
  have key := loc_e_neg (g.d (g.k-1)) (g.d g.k) g.dP g.eP (g.Wg g.k) hR hL (g.Wg_Wt _)
    g.dP_cases g.eP_cases
  have hsite : g.site g.k = max (g.d (g.k-1) + (if g.dP = 1 then g.eP else 0)).natAbs
      (g.d g.k + (if g.dP = 1 then 0 else g.eP)).natAbs := by
    unfold site; rw [alpha_k g hk0, beta_k]
  have hcut : g.cut g.k ↔ (g.d (g.k-1) + (if g.dP = 1 then g.eP else 0) = 0 ∧
      g.d g.k + (if g.dP = 1 then 0 else g.eP) = 0 ∧
      g.f (g.k-1) - (if g.delta then 0 else 1) = 0) := by
    unfold cut; rw [alpha_k g hk0, beta_k, Phi_k g hk0]
  have hcc : g.cc g.k = if (g.dP = 1 ∧ g.d (g.k-1) + g.eP = 0 ∧ g.d g.k = 0 ∧ g.Wg g.k = 2)
      then 1 else 0 := by
    rw [cc_nz g hk0]
    have hiff : (g.cut g.k ∧ (g.A < g.k ∧ g.k ≤ g.B)) ↔
        (g.dP = 1 ∧ g.d (g.k-1) + g.eP = 0 ∧ g.d g.k = 0 ∧ g.Wg g.k = 2) := by
      rw [hcut]
      have hrg := g.rng
      have hep := g.eP_cases
      cases hδ : g.delta
      · rw [dP_false g hδ]
        simp only [Int.reduceEq, ↓reduceIte, hfk1, true_and, and_true, Int.add_zero, Int.sub_self,
          Bool.false_eq_true]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3, h4⟩
          rcases g.Wg_cases g.k with w | w | w <;> omega
        · rintro ⟨h1, h2, h3⟩
          rcases g.Wg_cases g.k with w | w | w
          · omega
          · refine ⟨⟨by omega, by omega⟩, by omega, by omega⟩
          · omega
      · rw [dP_true g hδ]
        simp only [Int.reduceEq, ↓reduceIte, hfk1, true_and, and_true, Int.add_zero, Int.sub_self]
        constructor
        · rintro ⟨⟨h1, h2, h3⟩, _⟩; omega
        · intro h; exact h.1.elim
    by_cases hc : (g.dP = 1 ∧ g.d (g.k-1) + g.eP = 0 ∧ g.d g.k = 0 ∧ g.Wg g.k = 2)
    · rw [if_pos hc, if_pos (hiff.2 hc)]
    · rw [if_neg hc, if_neg (fun h => hc (hiff.1 h))]
  have hδ' : (if g.delta then 1 else 0) = (if g.dP = -1 then 1 else 0) := by
    cases hδ : g.delta
    · rw [dP_false g hδ]; simp
    · rw [dP_true g hδ]; simp
  rw [hsite, hcc, hδ']
  have hkey : ((if g.dP = 1 ∧ g.d (g.k-1) + g.eP = 0 ∧ g.d g.k = 0 ∧ g.Wg g.k = 2 then 1 else 0) : Nat) =
      (if g.dP = 1 ∧ g.d (g.k-1) + g.eP = 0 ∧ g.d g.k = 0 ∧ g.Wg g.k = 2 then 1 else 0) := rfl
  exact key


theorem cc_zero_nk (hk0 : g.k ≠ 0) :
    g.cc 0 = if (g.cut 0 ∧ (g.A < 0 ∧ 0 ≤ g.B)) then 1 else 0 := by
  have hS : ¬ g.SFb := fun h => hk0 ((g.SFb_iff).1 h).1
  unfold cc
  by_cases h : g.cut 0 ∧ (g.A < 0 ∧ 0 ≤ g.B)
  · rw [if_pos h, if_pos ⟨h.1, Or.inl h.2⟩]
  · rw [if_neg h, if_neg]
    rintro ⟨c1, c2 | c2⟩
    · exact h ⟨c1, c2⟩
    · exact hS c2.1

theorem mark_0_neg (hk : g.k < 0) :
    g.site 0 + 2 * g.cc 0 = g.Wg 0 + 2 * ksPos (g.d (-1)) (g.Wg 0) := by
  have hk0 : g.k ≠ 0 := by omega
  have ⟨_, _, hfm, hf0⟩ := g.f_neg_k hk
  have hR : g.d (-1) % 2 = 1 := by have := g.par (-1); omega
  have hL : g.d 0 % 2 = 0 := by have := g.par 0; omega
  have key := loc_s_pos (g.d (-1)) (g.d 0) (g.Wg 0) hR hL (g.Wg_Wt _)
  have hsite : g.site 0 = max (g.d (-1) - 1).natAbs (g.d 0).natAbs := by
    unfold site; rw [alpha_0 g hk0, beta_0 g hk0]
  have hcut : g.cut 0 ↔ (g.d (-1) - 1 = 0 ∧ g.d 0 = 0) := by
    unfold cut; rw [alpha_0 g hk0, beta_0 g hk0, Phi_0 g hk0]
    constructor
    · rintro ⟨a, b, _⟩; exact ⟨a, b⟩
    · rintro ⟨a, b⟩; exact ⟨a, b, by omega⟩
  have hrg := g.rng
  have hcc : g.cc 0 = if (g.d (-1) = 1 ∧ g.d 0 = 0 ∧ g.Wg 0 = 2) then 1 else 0 := by
    rw [cc_zero_nk g hk0]
    have hiff : (g.cut 0 ∧ (g.A < 0 ∧ 0 ≤ g.B)) ↔ (g.d (-1) = 1 ∧ g.d 0 = 0 ∧ g.Wg 0 = 2) := by
      rw [hcut]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        rcases g.Wg_cases 0 with w | w | w <;> omega
      · rintro ⟨h1, h2, h3⟩
        rcases g.Wg_cases 0 with w | w | w
        · omega
        · refine ⟨⟨by omega, by omega⟩, by omega, by omega⟩
        · omega
    by_cases hc : (g.d (-1) = 1 ∧ g.d 0 = 0 ∧ g.Wg 0 = 2)
    · rw [if_pos hc, if_pos (hiff.2 hc)]
    · rw [if_neg hc, if_neg (fun h => hc (hiff.1 h))]
  rw [hsite, hcc]; exact key

theorem mark_0_pos (hk : 0 < g.k) :
    g.site 0 + 2 * g.cc 0 = g.Wg 0 + 2 * ksNeg (g.d (-1)) (g.Wg (-1)) (g.d 0) := by
  have hk0 : g.k ≠ 0 := by omega
  have ⟨_, _, hfm, hf0⟩ := g.f_pos_k hk
  have hR : g.d (-1) % 2 = 0 := by have := g.par (-1); omega
  have hL : g.d 0 % 2 = 1 := by have := g.par 0; omega
  have key := loc_s_neg (g.d (-1)) (g.d 0) (g.Wg (-1)) hR hL (g.Wg_Wt _)
  have hsite : g.site 0 = max (g.d (-1) - 1).natAbs (g.d 0).natAbs := by
    unfold site; rw [alpha_0 g hk0, beta_0 g hk0]
  have hW0 : g.Wg 0 = (g.d 0).natAbs := by
    rcases g.Wg_cases 0 with w | w | w
    · exact w.2
    · omega
    · omega
  have hcc : g.cc 0 = 0 := by
    rw [cc_zero_nk g hk0, if_neg]
    rintro ⟨hc, _⟩
    unfold cut at hc; rw [Phi_0 g hk0] at hc; omega
  rw [hsite, hcc, hW0]; omega

theorem mark_0_zero (hk : g.k = 0) (hne : ¬ (g.k = 0 ∧ ∀ j, g.d j = 0)) :
    g.site 0 + 2 * g.cc 0 + (if g.delta then 1 else 0) =
      g.Wg 0 + 2 * kZero g.dP g.eP (g.d (-1)) (g.Wg (-1)) (g.d 0) (g.Wg 0) := by
  have ⟨hfm, hf0⟩ := g.f_zero_k hk
  have hR : g.d (-1) % 2 = 0 := by have := g.par (-1); omega
  have hL : g.d 0 % 2 = 0 := by have := g.par 0; omega
  have hne' : ¬ (g.Wg (-1) = 0 ∧ g.Wg 0 = 0) := by
    have hrg := g.rng
    have : ∃ j, g.d j ≠ 0 := by
      refine Classical.byContradiction fun h => hne ⟨hk, fun j => ?_⟩
      exact Classical.byContradiction fun h2 => h ⟨j, h2⟩
    obtain ⟨j, hj⟩ := this
    have := g.d_hull hj
    rcases g.Wg_cases 0 with w | w | w <;> rcases g.Wg_cases (-1) with v | v | v <;> omega
  have key := loc_zero (g.d (-1)) (g.d 0) g.dP g.eP (g.Wg (-1)) (g.Wg 0) hR hL (g.Wg_Wt _) (g.Wg_Wt _)
    g.dP_cases g.eP_cases hne'
  have hsite : g.site 0 = max (g.d (-1) - 1 + (if g.dP = 1 then g.eP else 0)).natAbs
      (g.d 0 + (if g.dP = 1 then 0 else g.eP)).natAbs := by
    unfold site; rw [alpha_z g hk, beta_z g hk]
  have hcut : g.cut 0 ↔ (g.d (-1) - 1 + (if g.dP = 1 then g.eP else 0) = 0 ∧
      g.d 0 + (if g.dP = 1 then 0 else g.eP) = 0 ∧ g.f (-1) + (if g.delta then 1 else 0) = 0) := by
    unfold cut; rw [alpha_z g hk, beta_z g hk, Phi_z g hk]
  have hrg := g.rng
  have hcc : g.cc 0 = if (g.dP = 1 ∧ g.d (-1) - 1 + g.eP = 0 ∧ g.d 0 = 0 ∧ g.Wg 0 = 2)
      then 1 else 0 := by
    have hiff : (g.cut 0 ∧ ((g.A < 0 ∧ 0 ≤ g.B) ∨ (g.SFb ∧ (0:Int) = 0))) ↔
        (g.dP = 1 ∧ g.d (-1) - 1 + g.eP = 0 ∧ g.d 0 = 0 ∧ g.Wg 0 = 2) := by
      rw [hcut]
      cases hδ : g.delta
      · rw [dP_false g hδ]
        simp only [Int.reduceEq, ↓reduceIte, hfm, true_and, Int.add_zero, Bool.false_eq_true]
        constructor
        · rintro ⟨⟨h1, h2, _⟩, h3 | h3⟩
          · rcases g.Wg_cases 0 with w | w | w <;> omega
          · have := g.SFb_AB h3.1
            rcases g.Wg_cases 0 with w | w | w <;> omega
        · rintro ⟨h1, h2, h3⟩
          rcases g.Wg_cases 0 with w | w | w
          · omega
          · refine ⟨⟨by omega, by omega, trivial⟩, ?_⟩
            by_cases hA : g.A < 0
            · exact Or.inl ⟨hA, by omega⟩
            · right
              refine ⟨(g.SFb_iff).2 ⟨hk, hδ, ?_, ?_⟩, trivial⟩
              · intro j hj
                have hA0 : g.A = 0 := by omega
                refine Classical.byContradiction fun hd => ?_
                have := (g.A_spec).2.1 j (Or.inl hd); omega
              · refine Classical.byContradiction fun hn => ?_
                apply hne ⟨hk, fun j => ?_⟩
                refine Classical.byContradiction fun hdj => ?_
                have hj := g.d_hull hdj
                apply hn
                refine ⟨j, ?_, hdj⟩
                refine Classical.byContradiction fun hjl => ?_
                have hA0 : g.A = 0 := by omega
                omega
          · omega
      · rw [dP_true g hδ]
        simp only [Int.reduceEq, ↓reduceIte, hfm, true_and]
        constructor
        · rintro ⟨⟨_, _, h3⟩, _⟩; omega
        · intro h; exact absurd h.1 (by decide)
    unfold cc
    by_cases hc : (g.dP = 1 ∧ g.d (-1) - 1 + g.eP = 0 ∧ g.d 0 = 0 ∧ g.Wg 0 = 2)
    · rw [if_pos hc, if_pos (hiff.2 hc)]
    · rw [if_neg hc, if_neg (fun h => hc (hiff.1 h))]
  have hδ' : (if g.delta then 1 else 0) = (if g.dP = -1 then 1 else 0) := by
    cases hδ : g.delta
    · rw [dP_false g hδ]; simp
    · rw [dP_true g hδ]; simp
  rw [hsite, hcc, hδ']; exact key


theorem tn_zero : g.tn 0 = 0 := by unfold tn; rw [if_pos (Or.inl rfl)]
theorem tn_k : g.tn g.k = 0 := by unfold tn; rw [if_pos (Or.inr rfl)]

/-- L10: the metric in weight form -/
theorem lR_c_eq (hne : ¬ (g.k = 0 ∧ ∀ j, g.d j = 0)) :
    g.lRTrue + 2 * g.cTrue + (if g.delta then 1 else 0) = 2 * (g.sumW + g.turns + g.kap) := by
  have hA := g.A_spec; have hB := g.B_spec; have hrg := g.rng
  have hm : ((g.B - g.A + 1).toNat : Int) = g.B - g.A + 1 := by omega
  have hn : (g.B - g.A + 2).toNat = (g.B - g.A + 1).toNat + 1 := by omega
  have hnI : ((g.B - g.A + 2).toNat : Int) = g.B - g.A + 2 := by omega
  have e1 : nsum g.mu g.A (g.B - g.A + 1).toNat = g.sumW :=
    nsum_congrw (fun s h1 h2 => by
      unfold Wg; rw [if_pos ⟨by omega, by omega⟩])
  have e2 : nsum g.Wg g.A (g.B - g.A + 2).toNat = g.sumW := by
    rw [hn, nsum_succ]
    have : g.Wg (g.A + ((g.B - g.A + 1).toNat : Nat)) = 0 := g.Wg_out (Or.inr (by omega))
    unfold sumW; omega
  have e3 : g.lRTrue = g.sumW + nsum g.site g.A (g.B - g.A + 2).toNat := by
    unfold lRTrue; rw [e1]
  have e4 : nsum (fun s => g.site s + 2 * g.cc s) g.A (g.B - g.A + 2).toNat =
      nsum g.site g.A (g.B - g.A + 2).toNat + 2 * nsum g.cc g.A (g.B - g.A + 2).toNat := by
    rw [nsum_add, nsum_mul]
  have e5 : nsum (fun s => g.Wg s + 2 * g.tn s) g.A (g.B - g.A + 2).toNat =
      g.sumW + 2 * g.turns := by
    rw [nsum_add, nsum_mul, e2]; rfl
  have hc := g.cTrue_eq_cc
  have hunm : ∀ s, g.A ≤ s → s < g.A + ((g.B - g.A + 2).toNat : Nat) → s ≠ 0 → s ≠ g.k →
      g.site s + 2 * g.cc s = g.Wg s + 2 * g.tn s :=
    fun s h1 h2 h0 hk => g.site_unmarked h1 (by omega) h0 hk
  by_cases hk0 : g.k = 0
  · have hoff := nsum_off1 (f := fun s => g.site s + 2 * g.cc s) (h := fun s => g.Wg s + 2 * g.tn s)
      (a := g.A) (p := 0) (n := (g.B - g.A + 2).toNat) ⟨by omega, by omega⟩
      (fun s h1 h2 h3 => hunm s h1 h2 h3 (by omega))
    have hm0 := g.mark_0_zero hk0 hne
    have hkap : g.kap = kZero g.dP g.eP (g.d (-1)) (g.Wg (-1)) (g.d 0) (g.Wg 0) := by
      unfold kap; rw [if_neg (by omega), if_neg (by omega)]
    have := g.tn_zero
    rw [e4, e5] at hoff
    dsimp only at hoff
    rw [hkap]
    omega
  · have hoff := nsum_off2 (f := fun s => g.site s + 2 * g.cc s) (h := fun s => g.Wg s + 2 * g.tn s)
      (a := g.A) (p := 0) (r := g.k) (n := (g.B - g.A + 2).toNat) ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩ (Ne.symm hk0) (fun s h1 h2 h3 h4 => hunm s h1 h2 h3 h4)
    have t0 := g.tn_zero; have tk := g.tn_k
    rw [e4, e5] at hoff
    by_cases hneg : g.k < 0
    · have m0 := g.mark_0_neg hneg; have mk := g.mark_k_neg hneg
      have hkap : g.kap = ksPos (g.d (-1)) (g.Wg 0) +
          kePos g.dP g.eP (g.d (g.k-1)) (g.Wg (g.k-1)) (g.d g.k) := by
        unfold kap; rw [if_pos hneg]
      rw [hkap]
      dsimp only at hoff
      omega
    · have hpos : 0 < g.k := by omega
      have m0 := g.mark_0_pos hpos; have mk := g.mark_k_pos hpos
      have hkap : g.kap = ksNeg (g.d (-1)) (g.Wg (-1)) (g.d 0) +
          keNeg g.dP g.eP (g.d (g.k-1)) (g.d g.k) (g.Wg g.k) := by
        unfold kap; rw [if_neg hneg, if_pos hpos]
      rw [hkap]
      dsimp only at hoff
      omega

end Elt
end M3
