/-
M3Prime.lean  --  Mathlib-free (Lean core v4.13.0).  Imports M3Cfg.

paper2b thm:M3prime (assembly step (M3')):

    Σ_{g ∈ G} x^{ℓ_R(g)} y^{c(g)} = W_+ + W_- + W_0 .

G is the set of classes of `Elt` under `Same` (equal k, ε, δ and deposit function d; the
field N is only a support window).  The identity is stated coefficientwise: for every (n, m)
there is a list of pairwise non-`Same` elements, all of weight (n, m), meeting every class
of weight (n, m), whose length is the coefficient [x^n y^m](W_+ + W_- + W_0).

The only hypothesis is `IsBulkSol P` for the bulk series P (lem:bulk); a solution exists
unconditionally (`M3BulkSol.bulk_exists`), and `M3prime_exists` instantiates it.

Proof: `all_gf` (the three sector GFs, M3SecPM / M3Sec0, on the disjoint union Cfg3) and the
configuration map `cfgOf` (M3Cfg), which preserves weights (`cfg_weight`), lands in the
sector sets (`cfg_mem`), is constant on classes (`cfg_congr`), separates classes
(`cfg_inj`, via M3Bij.bij_inj) and is onto (`cfg_surj`, via M3Bij.bij_surj).
-/
import M3Cfg

namespace M3

set_option synthInstance.maxSize 4096

/-! ### lists -/

theorem valid_even : ∀ (L : List Int), Valid L → ∀ i, ofL L i % 2 = 0
  | [], _, i => by simp [ofL]
  | [x], hv, i => by
    match i with
    | 0 => simp [ofL]
    | 1 => simp only [ofL]; exact hv.1
    | i + 2 => simp [ofL]
  | x :: y :: t, hv, i => by
    match i with
    | 0 => simp [ofL]
    | 1 => simp only [ofL]; exact hv.1
    | i + 2 => simp only [ofL]; exact valid_even (y :: t) hv.2 (i + 1)

/-- entry i of ds, and D past the end -/
def at' : List Int → Int → Nat → Int
  | [], D, _ => D
  | x :: _, _, 0 => x
  | _ :: t, D, i + 1 => at' t D i

theorem at'_odd : ∀ (ds : List Int) (D : Int), (∀ d, d ∈ ds → d % 2 = 1) → D % 2 = 1 →
    ∀ i, at' ds D i % 2 = 1
  | [], _, _, hD, _ => hD
  | x :: _, _, h, _, 0 => h x (List.mem_cons_self _ _)
  | _ :: t, D, h, hD, i + 1 => at'_odd t D (fun d hd => h d (List.mem_cons_of_mem _ hd)) hD i

theorem at'_len : ∀ (ds : List Int) (D : Int), at' ds D ds.length = D
  | [], _ => rfl
  | _ :: t, D => at'_len t D

theorem at'_zero (ds : List Int) (D : Int) : at' ds D 0 = ds.headD D := by cases ds <;> rfl

theorem listOf_at' : ∀ (ds : List Int) (D : Int), listOf (at' ds D) ds.length = ds
  | [], _ => rfl
  | x :: t, D => by
    show at' (x :: t) D 0 :: listOf (fun i => at' (x :: t) D (i + 1)) t.length = x :: t
    rw [show (fun i => at' (x :: t) D (i + 1)) = at' t D from rfl, listOf_at' t D]; rfl

theorem listOf_congr : ∀ (n : Nat) (w w' : Nat → Int), (∀ i, i < n → w i = w' i) →
    listOf w n = listOf w' n
  | 0, _, _, _ => rfl
  | n + 1, w, w', h => by
    simp only [listOf]
    rw [h 0 (by omega), listOf_congr n _ _ (fun i hi => h (i + 1) (by omega))]

theorem listOf_inj : ∀ (n : Nat) (w w' : Nat → Int), listOf w n = listOf w' n →
    ∀ i, i < n → w i = w' i
  | 0, _, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, w, w', h, i, hi => by
    simp only [listOf, List.cons.injEq] at h
    cases i with
    | zero => exact h.1
    | succ i => exact listOf_inj n _ _ h.2 i (by omega)

/-! ### classes -/

namespace Elt

/-- two elements represent the same element of G -/
def Same (g g' : Elt) : Prop := g.k = g'.k ∧ g.eps = g'.eps ∧ g.delta = g'.delta ∧ ∀ j, g.d j = g'.d j

theorem Lc_ofL (g : Elt) : ∀ i, 1 ≤ i → ofL g.Lc i = g.cL i :=
  (chain_facts g.cL g.ell g.span.2.2.1 g.evenL).2.2.2.2.2.2
theorem Rc_ofL (g : Elt) : ∀ i, 1 ≤ i → ofL g.Rc i = g.cR i :=
  (chain_facts g.cR g.r g.span.2.2.2 g.evenR).2.2.2.2.2.2

theorem Lc_eq (g : Elt) (L : List Int) (hL : Valid L) (h : ∀ i, 1 ≤ i → g.cL i = ofL L i) : g.Lc = L :=
  ofL_inj _ _ (chain_facts g.cL g.ell g.span.2.2.1 g.evenL).1 hL
    (fun i hi => (g.Lc_ofL i hi).trans (h i hi))
theorem Rc_eq (g : Elt) (L : List Int) (hL : Valid L) (h : ∀ i, 1 ≤ i → g.cR i = ofL L i) : g.Rc = L :=
  ofL_inj _ _ (chain_facts g.cR g.r g.span.2.2.2 g.evenR).1 hL
    (fun i hi => (g.Rc_ofL i hi).trans (h i hi))

/-- `cfgOf` is constant on classes -/
theorem cfg_congr (g g' : Elt) (h : Same g g') : g.cfgOf = g'.cfgOf := by
  obtain ⟨hk, he, hdl, hd⟩ := h
  have hkm : g.km = g'.km := by simp only [km, hk]
  have hkp : g.kp = g'.kp := by simp only [kp, hk]
  have hL : ∀ i, 1 ≤ i → g.cL i = g'.cL i := fun i _ => by simp only [cL, hkm, hd]
  have hR : ∀ i, 1 ≤ i → g.cR i = g'.cR i := fun i _ => by simp only [cR, hkp, hd]
  have hell : g.ell = g'.ell := chainLen_unique (chainLen_congr hL g.span.2.2.1) g'.span.2.2.1
  have hr : g.r = g'.r := chainLen_unique (chainLen_congr hR g.span.2.2.2) g'.span.2.2.2
  have eL : g.Lc = g'.Lc := by
    simp only [Lc]; rw [hell]; exact toL_congr hL _
  have eR : g.Rc = g'.Rc := by
    simp only [Rc]; rw [hr]; exact toL_congr hR _
  have ht : g.t = g'.t := by simp only [t, hkm, hkp]
  have hF : g.wF = g'.wF := funext fun i => by simp only [wF, hkm, hd]
  have hB : g.wB = g'.wB := funext fun i => by simp only [wB, hd]
  have h1 : g.d (-1) = g'.d (-1) := hd _
  simp only [cfgOf, hk, he, hdl, eL, eR, ht, hF, hB, h1]

theorem t_pos (g : Elt) (hk : 0 < g.k) : (g.t : Int) = g.k := by
  have := g.t_eq; rw [g.km_pos hk, g.kp_pos hk] at this; omega
theorem t_neg (g : Elt) (hk : g.k < 0) : (g.t : Int) = -g.k := by
  have := g.t_eq; rw [g.km_neg hk, g.kp_neg hk] at this; omega

/-- `cfgOf` separates classes -/
theorem cfg_inj (g g' : Elt) (h : g.cfgOf = g'.cfgOf) : Same g g' := by
  have sg : 0 < g.k ∨ g.k < 0 ∨ g.k = 0 := by omega
  have sg' : 0 < g'.k ∨ g'.k < 0 ∨ g'.k = 0 := by omega
  have chains : g.Lc = g'.Lc → g.Rc = g'.Rc →
      (∀ i, 1 ≤ i → g.cL i = g'.cL i) ∧ (∀ i, 1 ≤ i → g.cR i = g'.cR i) := fun a b =>
    ⟨fun i hi => by rw [← g.Lc_ofL i hi, ← g'.Lc_ofL i hi, a],
     fun i hi => by rw [← g.Rc_ofL i hi, ← g'.Rc_ofL i hi, b]⟩
  have fin : ∀ (hk : g.k = g'.k) (he : g.eps = g'.eps) (hdl : g.delta = g'.delta)
      (hw : ∀ i, i < g.t → g.wF i = g'.wF i) (eL : g.Lc = g'.Lc) (eR : g.Rc = g'.Rc), Same g g' :=
    fun hk he hdl hw eL eR =>
      ⟨hk, he, hdl, (bij_inj g g' hk he hdl hw (chains eL eR).1 (chains eL eR).2).1⟩
  rcases sg with a | a | a <;> rcases sg' with b | b | b
  · simp only [cfgOf, if_pos a, if_pos b, Sum.inl.injEq, Prod.mk.injEq] at h
    obtain ⟨eL, el, eD, _, he, hdl, eR⟩ := h
    have tt := congrArg List.length el
    simp only [listOf_length] at tt
    have ta := g.t_pos a; have tb := g'.t_pos b
    have hk : g.k = g'.k := by omega
    refine fin hk he hdl (fun i hi => ?_) eL eR
    by_cases c : i < g.t - 1
    · exact listOf_inj _ _ _ (by rw [el, show g.t - 1 = g'.t - 1 by omega]) i c
    · rw [show i = g.t - 1 by omega, eD, show g.t - 1 = g'.t - 1 by omega]
  · simp only [cfgOf, if_pos a, if_neg (show ¬ 0 < g'.k by omega), if_pos b] at h; simp at h
  · simp only [cfgOf, if_pos a, if_neg (show ¬ 0 < g'.k by omega), if_neg (show ¬ g'.k < 0 by omega)] at h
    simp at h
  · simp only [cfgOf, if_pos b, if_neg (show ¬ 0 < g.k by omega), if_pos a] at h; simp at h
  · simp only [cfgOf, if_neg (show ¬ 0 < g.k by omega), if_pos a, if_neg (show ¬ 0 < g'.k by omega),
      if_pos b, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨_, eR⟩, el, eD, _, he, hdl, eL⟩ := h
    have tt := congrArg List.length el
    simp only [listOf_length] at tt
    have ta := g.t_neg a; have tb := g'.t_neg b
    have hk : g.k = g'.k := by omega
    have hB : ∀ j, j < g.t → g.wB j = g'.wB j := fun j hj => by
      by_cases c : j < g.t - 1
      · exact listOf_inj _ _ _ (by rw [el, show g.t - 1 = g'.t - 1 by omega]) j c
      · rw [show j = g.t - 1 by omega, eD, show g.t - 1 = g'.t - 1 by omega]
    refine fin hk he hdl (fun i hi => ?_) eL eR
    have := hB (g.t - 1 - i) (by omega)
    simp only [wB, wF] at this ⊢
    rw [g.km_neg a, g'.km_neg b]
    rw [show g.k + (i : Int) = -1 - ((g.t - 1 - i : Nat) : Int) by omega, this]
    congr 1; omega
  · simp only [cfgOf, if_neg (show ¬ 0 < g.k by omega), if_pos a, if_neg (show ¬ 0 < g'.k by omega),
      if_neg (show ¬ g'.k < 0 by omega)] at h; simp at h
  · simp only [cfgOf, if_pos b, if_neg (show ¬ 0 < g.k by omega), if_neg (show ¬ g.k < 0 by omega)] at h
    simp at h
  · simp only [cfgOf, if_neg (show ¬ 0 < g.k by omega), if_neg (show ¬ g.k < 0 by omega),
      if_neg (show ¬ 0 < g'.k by omega), if_pos b] at h; simp at h
  · simp only [cfgOf, if_neg (show ¬ 0 < g.k by omega), if_neg (show ¬ g.k < 0 by omega),
      if_neg (show ¬ 0 < g'.k by omega), if_neg (show ¬ g'.k < 0 by omega), Sum.inr.injEq,
      Prod.mk.injEq] at h
    obtain ⟨he, hdl, eL, eR⟩ := h
    refine fin (by omega) he hdl (fun i hi => ?_) eL eR
    have := g.t_eq; simp only [km, kp] at this; omega

/-- `cfgOf` is onto the sector sets -/
theorem cfg_surj (x : Cfg3) (hx : Sec3P x) : ∃ g : Elt, g.cfgOf = x := by
  rcases x with ⟨L, ds, D, D', ε, δ, R⟩ | ⟨⟨a, R⟩, ds, D, D', ε, δ, L⟩ | ⟨ε, δ, L, R⟩
  · simp only [Sec3P, SecPosP, TailP, LastP, FarPosP] at hx
    obtain ⟨hL, s, t, hpath, hlast⟩ := hx
    have hpo := hpath.1
    obtain ⟨hDD, hD, heps, hR⟩ : D' = D ∧ D % 2 = 1 ∧ (ε = 1 ∨ ε = -1) ∧ Valid R := by
      rcases hlast with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ <;> exact ⟨by omega, by omega, e3, e4⟩
    obtain ⟨g, gk, ge, gd, gw, gl, gr⟩ := bij_surj ((ds.length + 1 : Nat) : Int) ε δ heps (at' ds D)
      (ofL L) (ofL R) L.length R.length
      (fun i _ => Or.inl (at'_odd ds D hpo hD i)) (list_bridge L hL).1 (list_bridge R hR).1
      (valid_even L hL) (valid_even R hR)
    have a : 0 < g.k := by omega
    have tt := g.t_pos a
    have hw : ∀ i, i < g.t → g.wF i = at' ds D i := gw
    have e1 : listOf g.wF (g.t - 1) = ds := by
      rw [show g.t - 1 = ds.length by omega, listOf_congr _ _ _ (fun i hi => hw i (by omega)), listOf_at']
    have e2 : g.wF (g.t - 1) = D := by rw [hw _ (by omega), show g.t - 1 = ds.length by omega, at'_len]
    refine ⟨g, ?_⟩
    simp only [cfgOf, if_pos a]
    rw [g.Lc_eq L hL gl, g.Rc_eq R hR gr, e1, e2, ge, gd, hDD]
  · simp only [Sec3P, SecNegP, TailP, LastP, FarNegP] at hx
    obtain ⟨hR, ha, s, t, hpath, hlast⟩ := hx
    have hpo := hpath.1
    obtain ⟨hDD, hD, heps, hL⟩ : D' = D ∧ D % 2 = 1 ∧ (ε = 1 ∨ ε = -1) ∧ Valid L := by
      rcases hlast with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ <;> exact ⟨by omega, by omega, e3, e4⟩
    let n := ds.length
    obtain ⟨g, gk, ge, gd, gw, gl, gr⟩ := bij_surj (-((n + 1 : Nat) : Int)) ε δ heps
      (fun j => at' ds D (n - j)) (ofL L) (ofL R) L.length R.length
      (fun i _ => Or.inl (at'_odd ds D hpo hD _)) (list_bridge L hL).1 (list_bridge R hR).1
      (valid_even L hL) (valid_even R hR)
    have b : g.k < 0 := by omega
    have tt := g.t_neg b
    have hw : ∀ i, i < g.t → g.wB i = at' ds D i := fun i hi => by
      have := gw (n - i) (show n - i < g.t by omega)
      simp only [word, g.km_neg b] at this
      simp only [wB]
      rw [show (-1 - (i : Int)) = g.k + ((n - i : Nat) : Int) by omega, this]
      congr 1; omega
    have e1 : listOf g.wB (g.t - 1) = ds := by
      rw [show g.t - 1 = ds.length by omega, listOf_congr _ _ _ (fun i hi => hw i (by omega)), listOf_at']
    have e2 : g.wB (g.t - 1) = D := by rw [hw _ (by omega), show g.t - 1 = ds.length by omega, at'_len]
    have e3 : g.d (-1) = a := by
      have := hw 0 (by omega); simp only [wB] at this
      rw [show (-1 : Int) - ((0 : Nat) : Int) = -1 by omega] at this
      rw [this, at'_zero, ha]; rfl
    refine ⟨g, ?_⟩
    simp only [cfgOf, if_neg (show ¬ 0 < g.k by omega), if_pos b]
    rw [g.Lc_eq L hL gl, g.Rc_eq R hR gr, e1, e2, e3, ge, gd, hDD]
  · simp only [Sec3P, Sec0P] at hx
    obtain ⟨heps, hL, hR⟩ := hx
    obtain ⟨g, gk, ge, gd, _, gl, gr⟩ := bij_surj 0 ε δ heps (fun _ => 1) (ofL L) (ofL R)
      L.length R.length (fun _ _ => Or.inl rfl) (list_bridge L hL).1 (list_bridge R hR).1
      (valid_even L hL) (valid_even R hR)
    refine ⟨g, ?_⟩
    simp only [cfgOf, if_neg (show ¬ 0 < g.k by omega), if_neg (show ¬ g.k < 0 by omega)]
    rw [g.Lc_eq L hL gl, g.Rc_eq R hR gr, ge, gd]

end Elt

/-! ### the three sectors together -/

theorem all_gf (P : Nat → PS) (hP : IsBulkSol P) :
    IsGF Sec3P W3 C3 (add (add (Wp P) (Wm P)) (W0 P)) := by
  have a := gf_image (fun x : PosX => (Sum.inl x : Cfg3)) (fun a b e => by simpa using e)
    (w' := W3) (c' := C3) (fun _ _ => ⟨rfl, rfl⟩) (secPos_gf P hP)
  have b := gf_image (fun x : NegX => (Sum.inr (Sum.inl x) : Cfg3)) (fun a b e => by simpa using e)
    (w' := W3) (c' := C3) (fun _ _ => ⟨rfl, rfl⟩) (secNeg_gf P hP)
  have c := gf_image (fun x : ZX => (Sum.inr (Sum.inr x) : Cfg3)) (fun a b e => by simpa using e)
    (w' := W3) (c' := C3) (fun _ _ => ⟨rfl, rfl⟩) (sec0_gf P hP)
  have ab := gf_or (fun y ⟨u, _, eu⟩ ⟨v, _, ev⟩ => by rw [eu] at ev; simp at ev) a b
  have abc := gf_or (fun y h ⟨v, _, ev⟩ => by
    rcases h with ⟨u, _, eu⟩ | ⟨u, _, eu⟩ <;> (rw [eu] at ev; simp at ev)) ab c
  refine gf_congr (fun x => ?_) (fun _ _ => ⟨rfl, rfl⟩) abc
  rcases x with x | x | x <;> simp [Sec3P]

/-- **thm:M3prime** (conditional only on the bulk series P solving the bulk equations,
which a solution does unconditionally: see `M3prime_exists`). -/
theorem M3prime (P : Nat → PS) (hP : IsBulkSol P) (n m : Nat) :
    ∃ gs : List Elt,
      ((gs.length : Nat) : Int) = (add (add (Wp P) (Wm P)) (W0 P)) n m ∧
      (∀ g, g ∈ gs → g.lRTrue = n ∧ g.cTrue = m) ∧
      (∀ g : Elt, g.lRTrue = n → g.cTrue = m → ∃ g', g' ∈ gs ∧ Elt.Same g' g) ∧
      gs.Pairwise (fun a b => ¬ Elt.Same a b) := by
  obtain ⟨k, ⟨l, hnd, hmem, hlen⟩, hF⟩ := all_gf P hP n m
  have : Nonempty Elt := ⟨M3.one⟩
  let pick : Cfg3 → Elt := fun x => Classical.epsilon (fun g : Elt => g.cfgOf = x)
  have hpick : ∀ x, Sec3P x → (pick x).cfgOf = x := fun x h =>
    Classical.epsilon_spec (Elt.cfg_surj x h)
  refine ⟨l.map pick, by rw [List.length_map, hlen, hF], ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hg
    have px := (hmem x).1 hx
    have w := (pick x).cfg_weight
    rw [hpick x px.1] at w
    exact ⟨w.1 ▸ px.2.1, w.2 ▸ px.2.2⟩
  · intro g hn hm
    have w := g.cfg_weight
    have hx : g.cfgOf ∈ l := (hmem _).2 ⟨g.cfg_mem, w.1.trans hn, w.2.trans hm⟩
    exact ⟨pick g.cfgOf, List.mem_map_of_mem _ hx, Elt.cfg_inj _ _ (hpick _ g.cfg_mem)⟩
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {x y} hx hy hne hs => hne ?_) hnd
    rw [← hpick x ((hmem x).1 hx).1, ← hpick y ((hmem y).1 hy).1]
    exact Elt.cfg_congr _ _ hs

/-- the same, with the bulk hypothesis discharged by the explicit bulk solution `Pc` -/
theorem M3prime_exists (n m : Nat) :
    ∃ gs : List Elt,
      ((gs.length : Nat) : Int) = (add (add (Wp Pc) (Wm Pc)) (W0 Pc)) n m ∧
      (∀ g, g ∈ gs → g.lRTrue = n ∧ g.cTrue = m) ∧
      (∀ g : Elt, g.lRTrue = n → g.cTrue = m → ∃ g', g' ∈ gs ∧ Elt.Same g' g) ∧
      gs.Pairwise (fun a b => ¬ Elt.Same a b) :=
  M3prime Pc bulk_exists n m

end M3
