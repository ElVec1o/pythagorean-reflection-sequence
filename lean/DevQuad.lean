/-
DevQuad.lean  --  Mathlib-free (Lean core v4.13.0).  Imports DevGeneral, DevArith.

Theorem thm:quad of deviation_depth.tex, CONDITIONAL on the kernel hypothesis `KerHyp`
(DevGeneral) for M = multiples of μ = ct² ∓ et + c (`Mq`).  The arithmetic input lem:arith is
the formal `lem_arith` (DevArith); normality of M (`Mq_conj`) is proved here.

* `Mq_K1`, `Mq_K2`: K = λ(c, e) is the least Φ over nonzero multiples of ct² − et + c, attained at
  m = 1 (4e ≤ 3c) or m = 1 + t (3c ≤ 4e); `MqN_K1`, `MqN_K2`: the same for ct² + et + c (the
  substitution t ↦ −t, `alt`).
* `thm_quad`: under `KerHyp`, lengths are preserved below λ/2 and there is a collision at λ/2,
  i.e. n_T = λ(c, e)/2;  `lam_eq_draft`: λ is the draft's 12c + 2 min(e, 3(c−e)) / 6(c+e).
-/
import DevGeneral
import DevArith

namespace Dev

/-! ## the multiples of μ -/

/-- b is a multiple of ct² − et + c -/
def Mq (c e : Int) (b : Int → Int) : Prop := ∃ m, FinSupp m ∧ ∀ j, b j = muMul c e m j

theorem muMul_zero_of (c e : Int) (m : Int → Int) (j : Int) (h0 : m j = 0) (h1 : m (j - 1) = 0)
    (h2 : m (j - 2) = 0) : muMul c e m j = 0 := by
  unfold muMul; rw [h0, h1, h2]; simp

theorem muMul_fin (c e : Int) {m : Int → Int} (hm : FinSupp m) : FinSupp (muMul c e m) := by
  obtain ⟨N, hN⟩ := hm
  refine ⟨N + 2, fun j hj => ?_⟩
  by_cases h0 : m j = 0
  · by_cases h1 : m (j - 1) = 0
    · by_cases h2 : m (j - 2) = 0
      · exact absurd (muMul_zero_of c e m j h0 h1 h2) hj
      · have := hN _ h2; omega
    · have := hN _ h1; omega
  · have := hN _ h0; omega

theorem fin_shift {m : Int → Int} (hm : FinSupp m) (k : Int) (sg : Int) (hsg : sg = 1 ∨ sg = -1) :
    FinSupp (fun i => sg * m (i - k)) ∧ FinSupp (fun i => sg * m (k - 1 - i)) := by
  obtain ⟨N, hN⟩ := hm
  have z : ∀ x, sg * m x ≠ 0 → m x ≠ 0 := fun x h h0 => h (by rw [h0]; simp)
  refine ⟨⟨N + k.natAbs, fun i hi => ?_⟩, ⟨N + k.natAbs + 1, fun i hi => ?_⟩⟩
  · have := hN _ (z _ hi); omega
  · have := hN _ (z _ hi); omega

/-- the kernel is normal: M is closed under b ↦ conjA ℓ b -/
theorem Mq_conj (c e : Int) (l : LEl) (b : Int → Int) (hb : Mq c e b) : Mq c e (conjA l b) := by
  obtain ⟨m, hm, hbm⟩ := hb
  rcases l with ⟨n, k, r⟩
  cases r
  · -- rotation: b' j = ±b(j − k), m' i = ±m(i − k)
    have hsg : (if n then (-1 : Int) else 1) = 1 ∨ (if n then (-1 : Int) else 1) = -1 := by
      cases n <;> simp
    refine ⟨fun i => (if n then (-1 : Int) else 1) * m (i - k), (fin_shift hm k _ hsg).1,
      fun j => ?_⟩
    show (if n then -b (j - k) else b (j - k)) = _
    rw [hbm]; unfold muMul
    rw [fun_arg (A := m) (show j - k - 1 = j - 1 - k by omega),
      fun_arg (A := m) (show j - k - 2 = j - 2 - k by omega)]
    cases n <;> simp [Int.mul_neg, Int.neg_mul] <;> omega
  · -- reflection: b' j = ∓b(k + 1 − j), m' i = ∓m(k − 1 − i)
    have hsg : (if n then (1 : Int) else -1) = 1 ∨ (if n then (1 : Int) else -1) = -1 := by
      cases n <;> simp
    refine ⟨fun i => (if n then (1 : Int) else -1) * m (k - 1 - i), (fin_shift hm k _ hsg).2,
      fun j => ?_⟩
    show (if n then b (k + 1 - j) else -b (k + 1 - j)) = _
    rw [hbm]; unfold muMul
    rw [fun_arg (A := m) (show k + 1 - j - 1 = k - 1 - (j - 1) by omega),
      fun_arg (A := m) (show k + 1 - j - 2 = k - 1 - j by omega),
      fun_arg (A := m) (show k + 1 - j = k - 1 - (j - 2) by omega)]
    cases n <;> simp [Int.mul_neg, Int.neg_mul] <;> omega

theorem nonzero_of_span {b : Int → Int} {p : Int} {s : Nat} {m : Int → Int} {c e : Int}
    (hs : IsSpan b p s) (hbm : ∀ j, b j = muMul c e m j) : ∃ k, m k ≠ 0 :=
  Classical.byContradiction fun h => hs.1 (by
    rw [hbm]
    exact muMul_zero_of c e m p
      (Classical.byContradiction fun h' => h ⟨_, h'⟩)
      (Classical.byContradiction fun h' => h ⟨_, h'⟩)
      (Classical.byContradiction fun h' => h ⟨_, h'⟩))

theorem Mq_K1 {c e : Int} (hc : 2 ≤ c) (he : 0 < e) (he2 : e < 2 * c) (hne : e ≠ c) :
    ∀ b p s, Mq c e b → IsSpan b p s → lam c e ≤ PhiW b p s := by
  intro b p s ⟨m, hm, hbm⟩ hs
  obtain ⟨p0, k, hspan⟩ := span_exists hm (nonzero_of_span hs hbm)
  have e1 : b = muMul c e m := funext hbm
  subst e1
  exact (lem_arith hc he he2 hne).1 m p0 k hspan p s hs

theorem Mq_K2 {c e : Int} (hc : 2 ≤ c) (he : 0 < e) (he2 : e < 2 * c) (hne : e ≠ c) :
    ∃ b p s, Mq c e b ∧ IsSpan b p s ∧ PhiW b p s = lam c e := by
  by_cases h : 4 * e ≤ 3 * c
  · obtain ⟨p, s, hs, hv⟩ := (lem_arith hc he he2 hne).2.1 h
    exact ⟨_, p, s, ⟨mOne, mOne_span.fin, fun _ => rfl⟩, hs, hv⟩
  · obtain ⟨p, s, hs, hv⟩ := (lem_arith hc he he2 hne).2.2 (by omega)
    exact ⟨_, p, s, ⟨mOneT, mOneT_span.fin, fun _ => rfl⟩, hs, hv⟩

/-! ## the other sign: t ↦ −t -/

def alt (b : Int → Int) (j : Int) : Int := if j % 2 = 0 then b j else -b j

theorem iabs_alt (b : Int → Int) (j : Int) : iabs (alt b j) = iabs (b j) := by
  unfold alt; split
  · rfl
  · exact iabs_neg _

theorem alt_alt (b : Int → Int) (j : Int) : alt (alt b) j = b j := by
  unfold alt; split <;> simp

theorem alt_ev {b : Int → Int} {j : Int} (h : j % 2 = 0) : alt b j = b j := by
  unfold alt; rw [if_pos h]

theorem alt_od {b : Int → Int} {j : Int} (h : ¬ j % 2 = 0) : alt b j = -b j := by
  unfold alt; rw [if_neg h]

theorem alt_muMul (c e : Int) (m : Int → Int) (j : Int) :
    muMul c e (alt m) j = alt (muMul c (-e) m) j := by
  unfold muMul
  by_cases h : j % 2 = 0
  · rw [alt_ev h, alt_ev h, alt_od (show ¬ (j - 1) % 2 = 0 by omega),
      alt_ev (show (j - 2) % 2 = 0 by omega)]
    simp only [Int.mul_neg, Int.neg_mul] <;> omega
  · rw [alt_od h, alt_od h, alt_ev (show (j - 1) % 2 = 0 by omega),
      alt_od (show ¬ (j - 2) % 2 = 0 by omega)]
    simp only [Int.mul_neg, Int.neg_mul] <;> omega

theorem alt_span {b : Int → Int} {p : Int} {s : Nat} (hs : IsSpan b p s) : IsSpan (alt b) p s := by
  have hz : ∀ k, alt b k ≠ 0 ↔ b k ≠ 0 := by
    intro k; unfold alt; split
    · exact Iff.rfl
    · constructor
      · intro h h0; apply h; rw [h0]; rfl
      · intro h h0; apply h; omega
  exact ⟨(hz p).2 hs.1, (hz _).2 hs.2.1, fun k hk => hs.2.2 k ((hz k).1 hk)⟩

theorem alt_fin {m : Int → Int} (hm : FinSupp m) : FinSupp (alt m) := by
  obtain ⟨N, hN⟩ := hm
  refine ⟨N, fun k hk => hN k (fun h0 => hk ?_)⟩
  unfold alt; split <;> rw [h0]; rfl

/-- multiples of ct² + et + c correspond to multiples of ct² − et + c under t ↦ −t -/
theorem MqN_iff (c e : Int) (b : Int → Int) (hb : Mq c (-e) b) : Mq c e (alt b) := by
  obtain ⟨m, hm, hbm⟩ := hb
  refine ⟨alt m, alt_fin hm, fun j => ?_⟩
  rw [alt_muMul]; unfold alt; split
  · rw [hbm]
  · rw [hbm]

theorem MqN_iff' (c e : Int) (b : Int → Int) (hb : Mq c e b) : Mq c (-e) (alt b) := by
  obtain ⟨m, hm, hbm⟩ := hb
  refine ⟨alt m, alt_fin hm, fun j => ?_⟩
  have := alt_muMul c (-e) m j
  rw [show -(-e) = e from Int.neg_neg e] at this
  rw [this]; unfold alt; split
  · rw [hbm]
  · rw [hbm]

theorem MqN_K1 {c e : Int} (hc : 2 ≤ c) (he : 0 < e) (he2 : e < 2 * c) (hne : e ≠ c) :
    ∀ b p s, Mq c (-e) b → IsSpan b p s → lam c e ≤ PhiW b p s := by
  intro b p s hb hs
  have := Mq_K1 hc he he2 hne (alt b) p s (MqN_iff c e b hb) (alt_span hs)
  rw [PhiW_congr (iabs_alt b)] at this; exact this

theorem MqN_K2 {c e : Int} (hc : 2 ≤ c) (he : 0 < e) (he2 : e < 2 * c) (hne : e ≠ c) :
    ∃ b p s, Mq c (-e) b ∧ IsSpan b p s ∧ PhiW b p s = lam c e := by
  obtain ⟨b, p, s, hb, hs, hv⟩ := Mq_K2 hc he he2 hne
  refine ⟨alt b, p, s, MqN_iff' c e b hb, alt_span hs, ?_⟩
  rw [PhiW_congr (iabs_alt b)]; exact hv

/-! ## thm:quad -/

theorem lam_eq_draft (c e : Int) (hne : e ≠ c) :
    lam c e = if e < c then 12 * c + 2 * (if e ≤ 3 * (c - e) then e else 3 * (c - e))
      else 6 * (c + e) := by
  have := lam_spec c e
  by_cases h : e < c
  · rw [if_pos h]; split <;> omega
  · rw [if_neg h]; omega

/-- **thm:quad** (CONDITIONAL on `KerHyp` for M = multiples of ct² − σet + c, σ = ±1):
below radius λ/2 the lengths in W_T and G agree, and at radius λ/2 there is a collision;
so n_T = λ(c, e)/2 -/
theorem thm_quad {α : Type} (ev : GEl → α) {c e : Int} (hc : 2 ≤ c) (he : 0 < e)
    (he2 : e < 2 * c) (hne : e ≠ c) (sgn : Int) (hsgn : sgn = 1 ∨ sgn = -1)
    (hev : KerHyp ev (Mq c (sgn * e))) :
    (∀ g d, IsLen g d → 2 * (d : Int) < lam c e → LenW ev (ev g) d) ∧
    (∃ (n : Nat) (g g' : GEl), 2 * (n : Int) = lam c e ∧ IsLen g n ∧ IsLen g' n ∧ g ≠ g' ∧
      ev g = ev g') := by
  have hfin : ∀ b, Mq c (sgn * e) b → FinSupp b := fun b ⟨m, hm, hbm⟩ => by
    obtain ⟨N, hN⟩ := muMul_fin c (sgn * e) hm
    exact ⟨N, fun k hk => hN k (by rw [← hbm]; exact hk)⟩
  have hconj : ∀ l b, Mq c (sgn * e) b → Mq c (sgn * e) (conjA l b) := fun l b hb =>
    Mq_conj c (sgn * e) l b hb
  have hK : (∀ b p s, Mq c (sgn * e) b → IsSpan b p s → lam c e ≤ PhiW b p s) ∧
      (∃ b p s, Mq c (sgn * e) b ∧ IsSpan b p s ∧ PhiW b p s = lam c e) := by
    rcases hsgn with h | h <;> subst h
    · rw [show (1 : Int) * e = e by omega]; exact ⟨Mq_K1 hc he he2 hne, Mq_K2 hc he he2 hne⟩
    · rw [show (-1 : Int) * e = -e by omega]; exact ⟨MqN_K1 hc he he2 hne, MqN_K2 hc he he2 hne⟩
  exact ⟨fun g d hg hd => len_preserved hev hfin hK.1 hg hd, collision hev hconj hK.2⟩

end Dev
