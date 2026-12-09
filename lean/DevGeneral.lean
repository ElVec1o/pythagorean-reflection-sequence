/-
DevGeneral.lean  --  Mathlib-free (Lean core v4.13.0).  Imports DevLength.

Theorem thm:general of deviation_depth.tex, the group-theoretic part, CONDITIONAL on named
hypotheses that encode the algebraic-number input.

Setting.  `ev : GEl → α` stands for ev_ζ (any map into any type).  The algebraic input of
Section "Proof of thm:general" (ζ not a root of unity ⇒ ker ev = translations τ_A with A(ζ) = 0;
thm:length(a) ⇒ A ∈ 2Λ; Gauss's lemma ⇒ A = 2 μ_T m) is taken as the hypothesis

  `hev` : for g, g' ∈ G, ev g = ev g' ↔ g⁻¹g' = τ_{2b} for some b with `M b`,

where `M` is the set of the b = μ_T m (`hMfin`: finitely supported; `hMconj`: closed under
b ↦ conjA ℓ b, i.e. the kernel is normal).  K is the least Φ over nonzero b ∈ M (`hK1`, `hK2`).

Proved from these hypotheses (everything else is formal):
* `PhiW_even`: Φ is even (unconditional).
* `kernel_lower`, `kernel_attained`: K is the least length of a nontrivial element of ker.
* `ev_inj`: two elements of G given by words of total length < K with the same image are equal.
* `len_preserved`, `len_reflected`: below radius K/2 the word length of W_T (least length in
  the fibre, `LenW`) equals that of G, so the spheres of G and W_T correspond bijectively.
* `collision`: at radius n = K/2 two distinct elements of G of length n have the same image.
* `transcendental_case`: if M = {0}, ev is injective on G.
NOT formalized: the passage from these statements to the equalities/inequality of the finite
sphere sizes u_d (an injective resp. non-injective surjection of finite sets).
-/
import DevLength

namespace Dev

/-! ## Φ is even -/

theorem tvI_parity (f : Int → Int) (a : Int) : ∀ n : Nat, ∃ t, tvI f a n = f (a + n) - f a + 2 * t
  | 0 => ⟨0, by show sumI _ a 0 = _; rw [sumI_zero]; simp⟩
  | n + 1 => by
    obtain ⟨t, ht⟩ := tvI_parity f a n
    rw [tvI_succ, ht]
    have := iabs_def (f (a + n + 1) - f (a + n))
    have e : a + ((n + 1 : Nat) : Int) = a + n + 1 := by omega
    rw [e]
    rcases this with ⟨_, h⟩ | ⟨_, h⟩
    · exact ⟨t, by rw [h]; omega⟩
    · exact ⟨t - (f (a + n + 1) - f (a + n)), by rw [h]; omega⟩

theorem PhiW_even (b : Int → Int) (p : Int) (s : Nat) : ∃ t, PhiW b p s = 2 * t := by
  obtain ⟨t, ht⟩ := tvI_parity (prof b p s) (p - 1) (s + 2)
  rw [prof_out (show p - 1 < p ∨ p + (s : Int) < p - 1 by omega),
    prof_out (show p - 1 + ((s + 2 : Nat) : Int) < p ∨ p + (s : Int) < p - 1 + ((s + 2 : Nat) : Int)
      by omega)] at ht
  exact ⟨2 * sumI (prof b p s) p (s + 1) + t, by unfold PhiW; omega⟩

theorem PhiW_pos {b : Int → Int} {p : Int} {s : Nat} (hs : IsSpan b p s) : 4 ≤ PhiW b p s := by
  have h1 := sumI_ge_term (f := prof b p s) (a := p) (n := s + 1)
    (fun i _ => prof_nonneg _ _ _ _) 0 (by omega)
  have h2 : 1 ≤ prof b p s (p + ((0 : Nat) : Int)) := prof_ge_one (by omega) (by omega)
  have h3 := tvI_nonneg (prof b p s) (p - 1) (s + 2)
  unfold PhiW; omega

/-! ## group facts -/

theorem GEl.eq_inv_of_mul_eq_one {a b : GEl} (h : GEl.mul a b = GEl.one) : a = GEl.inv b := by
  calc a = GEl.mul a (GEl.mul b (GEl.inv b)) := by rw [GEl.mul_inv, GEl.mul_one]
    _ = GEl.mul (GEl.mul a b) (GEl.inv b) := (GEl.mul_assoc _ _ _).symm
    _ = GEl.inv b := by rw [h, GEl.one_mul]

theorem GEl.inv_inv (a : GEl) : GEl.inv (GEl.inv a) = a :=
  (GEl.eq_inv_of_mul_eq_one (GEl.mul_inv a)).symm

theorem GEl.eq_of_inv_mul_eq_one {a b : GEl} (h : GEl.mul (GEl.inv a) b = GEl.one) : b = a := by
  calc b = GEl.mul (GEl.mul a (GEl.inv a)) b := by rw [GEl.mul_inv, GEl.one_mul]
    _ = GEl.mul a (GEl.mul (GEl.inv a) b) := GEl.mul_assoc _ _ _
    _ = a := by rw [h, GEl.mul_one]

theorem tau_zero {b : Int → Int} (h : ∀ j, b j = 0) : tau (fun j => 2 * b j) = GEl.one := by
  apply GEl.ext'
  · rfl
  · intro j; show 2 * b j - 2 * b (j + 1) = 0; rw [h, h]; rfl

theorem conjA_two (l : LEl) (b : Int → Int) (j : Int) :
    conjA l (fun i => 2 * b i) j = 2 * conjA l b j := by
  unfold conjA; cases l.refl <;> cases l.neg <;> simp <;> omega

theorem eval_inG (w : List Gen) : InG (eval w) := ⟨w, rfl⟩

theorem isLen_one {n : Nat} (h : IsLen GEl.one n) : n = 0 := by
  have := h.2 [] rfl; simp at this; omega

/-! ## the kernel hypotheses -/

section Kernel

variable {α : Type} (ev : GEl → α) (M : (Int → Int) → Prop) (K : Int)

/-- **named hypothesis (algebraic input)**: the fibres of ev on G are the cosets of
{τ_{2b} : b ∈ M} -/
def KerHyp : Prop :=
  ∀ g g', InG g → InG g' →
    (ev g = ev g' ↔ ∃ b, M b ∧ GEl.mul (GEl.inv g) g' = tau (fun j => 2 * b j))

/-- the word length in W_T: least length of a word whose image is x -/
def LenW (x : α) (n : Nat) : Prop :=
  (∃ w, ev (eval w) = x ∧ w.length = n) ∧ ∀ w, ev (eval w) = x → n ≤ w.length

variable {ev M K}

theorem kernel_lower (hMfin : ∀ b, M b → FinSupp b)
    (hK1 : ∀ b p s, M b → IsSpan b p s → K ≤ PhiW b p s)
    {b : Int → Int} (hb : M b) (hne : tau (fun j => 2 * b j) ≠ GEl.one) {w : List Gen}
    (hw : eval w = tau (fun j => 2 * b j)) : K ≤ (w.length : Int) := by
  have hnz : ∃ k, b k ≠ 0 := Classical.byContradiction fun h =>
    hne (tau_zero (fun j => Classical.byContradiction fun hj => h ⟨j, hj⟩))
  obtain ⟨p, s, hs⟩ := span_exists (hMfin b hb) hnz
  have := length_lower (fun _ => rfl) hs hw
  have := hK1 b p s hb hs
  omega

theorem kernel_attained (hMconj : ∀ l b, M b → M (conjA l b))
    (hK2 : ∃ b p s, M b ∧ IsSpan b p s ∧ PhiW b p s = K) :
    ∃ g n, InG g ∧ (∃ b, M b ∧ g = tau (fun j => 2 * b j)) ∧ g ≠ GEl.one ∧ IsLen g n ∧
      (n : Int) = K := by
  obtain ⟨b, p, s, hb, hs, hK⟩ := hK2
  obtain ⟨u, n, hn, hn'⟩ := conj_attained (A := fun j => 2 * b j) (fun _ => rfl) hs
  rw [conj_tau] at hn
  have he : tau (conjA (eval u).l (fun j => 2 * b j)) = tau (fun j => 2 * conjA (eval u).l b j) := by
    unfold tau; congr 1; funext j; unfold Dop; rw [conjA_two, conjA_two]
  rw [he] at hn
  have hpos := PhiW_pos hs
  refine ⟨_, n, ?_, ⟨_, hMconj _ b hb, rfl⟩, fun h1 => ?_, hn, by omega⟩
  · obtain ⟨⟨w, hw, _⟩, _⟩ := hn; exact ⟨w, hw⟩
  · rw [h1] at hn; have := isLen_one hn; omega

/-- **injectivity below K/2** -/
theorem ev_inj (hev : KerHyp ev M) (hMfin : ∀ b, M b → FinSupp b)
    (hK1 : ∀ b p s, M b → IsSpan b p s → K ≤ PhiW b p s) {w w' : List Gen}
    (hl : (w.length : Int) + w'.length < K) (h : ev (eval w) = ev (eval w')) : eval w = eval w' := by
  obtain ⟨b, hb, he⟩ := (hev _ _ (eval_inG w) (eval_inG w')).1 h
  have hw2 : eval (w.reverse ++ w') = tau (fun j => 2 * b j) := by
    rw [eval_append, eval_reverse, he]
  by_cases h1 : tau (fun j => 2 * b j) = GEl.one
  · rw [h1] at he; exact (GEl.eq_of_inv_mul_eq_one he).symm
  · have := kernel_lower hMfin hK1 hb h1 hw2
    simp only [List.length_append, List.length_reverse] at this
    omega

theorem exists_len {g : GEl} (hg : InG g) : ∃ n, IsLen g n := by
  obtain ⟨w0, hw0⟩ := hg
  have key : ∀ n : Nat, (∃ w, eval w = g ∧ w.length ≤ n) → ∃ m, IsLen g m := by
    intro n
    induction n with
    | zero =>
      rintro ⟨w, hw, hl⟩
      exact ⟨0, ⟨w, hw, by omega⟩, fun _ _ => Nat.zero_le _⟩
    | succ n ih =>
      rintro ⟨w, hw, hl⟩
      by_cases h : ∃ w, eval w = g ∧ w.length ≤ n
      · exact ih h
      · refine ⟨w.length, ⟨w, hw, rfl⟩, fun w' hw' => ?_⟩
        exact Classical.byContradiction fun hc => h ⟨w', hw', by omega⟩
  exact key w0.length ⟨w0, hw0, Nat.le_refl _⟩

/-- **below radius K/2 the length in W_T equals the length in G** -/
theorem len_preserved (hev : KerHyp ev M) (hMfin : ∀ b, M b → FinSupp b)
    (hK1 : ∀ b p s, M b → IsSpan b p s → K ≤ PhiW b p s) {g : GEl} {d : Nat}
    (hg : IsLen g d) (hd : 2 * (d : Int) < K) : LenW ev (ev g) d := by
  obtain ⟨⟨w0, hw0, hl0⟩, hmin⟩ := hg
  refine ⟨⟨w0, by rw [hw0], hl0⟩, fun w hw => Classical.byContradiction fun hc => ?_⟩
  have := ev_inj hev hMfin hK1 (w := w) (w' := w0) (by omega) (by rw [hw, hw0])
  have := hmin w (by rw [this, hw0])
  omega

theorem len_reflected (hev : KerHyp ev M) (hMfin : ∀ b, M b → FinSupp b)
    (hK1 : ∀ b p s, M b → IsSpan b p s → K ≤ PhiW b p s) {x : α} {d : Nat}
    (hx : LenW ev x d) (hd : 2 * (d : Int) < K) : ∃ g, IsLen g d ∧ ev g = x ∧
      ∀ g', IsLen g' d → ev g' = x → g' = g := by
  obtain ⟨⟨w, hw, hl⟩, hmin⟩ := hx
  obtain ⟨m, hm⟩ := exists_len (eval_inG w)
  have hmd : m = d := by
    have h1 := hm.2 w rfl
    obtain ⟨⟨w', hw', hl'⟩, _⟩ := hm
    have h2 := hmin w' (by rw [hw', hw])
    omega
  subst hmd
  refine ⟨eval w, hm, hw, fun g' hg' hx' => ?_⟩
  obtain ⟨⟨w', hw', hl'⟩, _⟩ := hg'
  rw [← hw']
  exact ev_inj hev hMfin hK1 (by omega) (by rw [hw', hx', hw])

/-- **the collision at radius K/2** -/
theorem collision (hev : KerHyp ev M) (hMconj : ∀ l b, M b → M (conjA l b))
    (hK2 : ∃ b p s, M b ∧ IsSpan b p s ∧ PhiW b p s = K) :
    ∃ (n : Nat) (g g' : GEl), 2 * (n : Int) = K ∧ IsLen g n ∧ IsLen g' n ∧ g ≠ g' ∧ ev g = ev g' := by
  obtain ⟨κ, N, _, ⟨b, hb, hκ⟩, hne, hlen, hNK⟩ := kernel_attained hMconj hK2
  obtain ⟨b0, p0, s0, _, _, hK0⟩ := hK2
  obtain ⟨t, ht⟩ := PhiW_even b0 p0 s0
  have hN : N = 2 * t.toNat := by omega
  obtain ⟨⟨w, hw, hwl⟩, hmin⟩ := hlen
  let n := t.toNat
  let w1 := w.take n
  let w2 := w.drop n
  have hsplit : w1 ++ w2 = w := List.take_append_drop n w
  have hl1 : w1.length = n := by simp only [w1, List.length_take]; omega
  have hl2 : w2.length = n := by simp only [w2, List.length_drop]; omega
  have hκ12 : GEl.mul (eval w1) (eval w2) = κ := by rw [← eval_append, hsplit, hw]
  -- g = eval w1, g' = eval w2⁻¹
  have hinv2 : eval w2.reverse = GEl.inv (eval w2) := eval_reverse w2
  have hL1 : IsLen (eval w1) n := by
    refine ⟨⟨w1, rfl, hl1⟩, fun w' hw' => Classical.byContradiction fun hc => ?_⟩
    have := hmin (w' ++ w2) (by rw [eval_append, hw', hκ12])
    simp only [List.length_append] at this; omega
  have hL2 : IsLen (eval w2.reverse) n := by
    refine ⟨⟨w2.reverse, rfl, by rw [List.length_reverse, hl2]⟩,
      fun w' hw' => Classical.byContradiction fun hc => ?_⟩
    have e : eval (w1 ++ w'.reverse) = κ := by
      rw [eval_append, eval_reverse, hw', hinv2, GEl.inv_inv, hκ12]
    have := hmin (w1 ++ w'.reverse) e
    simp only [List.length_append, List.length_reverse] at this; omega
  -- the two have the same image
  have hconj : GEl.mul (GEl.inv (eval w2.reverse)) (eval w1) =
      GEl.mul (GEl.mul (GEl.inv (eval w1)) κ) (GEl.inv (GEl.inv (eval w1))) := by
    rw [hinv2, GEl.inv_inv, GEl.inv_inv, ← hκ12, ← GEl.mul_assoc, GEl.inv_mul, GEl.one_mul]
  have hconj2 : GEl.mul (GEl.inv (eval w2.reverse)) (eval w1) =
      tau (fun j => 2 * conjA (GEl.inv (eval w1)).l b j) := by
    rw [hconj, hκ, conj_tau]
    unfold tau; congr 1; funext j; unfold Dop; rw [conjA_two, conjA_two]
  have hev12 : ev (eval w2.reverse) = ev (eval w1) :=
    (hev _ _ (eval_inG _) (eval_inG _)).2 ⟨_, hMconj _ b hb, hconj2⟩
  refine ⟨n, eval w1, eval w2.reverse, by omega, hL1, hL2, fun h => ?_, hev12.symm⟩
  -- distinct: otherwise κ = 1
  have h0 : GEl.mul (GEl.inv (eval w2.reverse)) (eval w1) = GEl.one := by rw [← h, GEl.inv_mul]
  rw [hconj, GEl.inv_inv] at h0
  have e1 := GEl.eq_inv_of_mul_eq_one h0
  apply hne
  calc κ = GEl.mul (eval w1) (GEl.mul (GEl.inv (eval w1)) κ) := by
          rw [← GEl.mul_assoc, GEl.mul_inv, GEl.one_mul]
    _ = GEl.mul (eval w1) (GEl.inv (eval w1)) := by rw [e1]
    _ = GEl.one := GEl.mul_inv _

/-- the transcendental case: if the kernel is trivial, ev is injective on G -/
theorem transcendental_case (hev : KerHyp ev M) (hM0 : ∀ b, M b → ∀ j, b j = 0)
    {g g' : GEl} (hg : InG g) (hg' : InG g') (h : ev g = ev g') : g = g' := by
  obtain ⟨b, hb, he⟩ := (hev _ _ hg hg').1 h
  rw [tau_zero (hM0 b hb)] at he
  exact (GEl.eq_of_inv_mul_eq_one he).symm

end Kernel

end Dev
