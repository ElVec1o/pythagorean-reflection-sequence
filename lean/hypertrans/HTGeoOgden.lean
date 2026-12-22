import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.DFA
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Lattice.Fold

/-!
# HTGeoOgden: a weak Ogden lemma for context-free languages, relative to a finite automaton

`ogden_weak`: let `L` be context-free, `M` a finite automaton and `c q a ≤ 1` a weight of the letter `a` read in state `q`.
There is `K` such that every word of `L` of total weight `> K` is `u v x y z` with `v` and `y` read along loops of `M`, of
positive total weight, and all `u v^i x y^i z` in `L`.  (`L` need not be related to the language of `M`.)
With one state this is the pumping lemma with marked letters, without the bound on `v x y`.
-/

namespace HTGeo

open List

variable {T : Type*} {σ : Type*}

/-- Total weight of a word read by `M` from the state `q`. -/
def wgt (M : DFA T σ) (c : σ → T → ℕ) : σ → List T → ℕ
  | _, [] => 0
  | q, a :: w => c q a + wgt M c (M.step q a) w

/-- `v^i`. -/
def rep (v : List T) (i : ℕ) : List T := (List.replicate i v).flatten

@[simp] theorem rep_zero (v : List T) : rep v 0 = [] := by simp [rep]
theorem rep_succ (v : List T) (i : ℕ) : rep v (i + 1) = v ++ rep v i := by simp [rep, List.replicate_succ]
theorem rep_succ' (v : List T) (i : ℕ) : rep v (i + 1) = rep v i ++ v := by
  induction i with
  | zero => simp [rep_succ]
  | succ i ih => rw [rep_succ v (i + 1), rep_succ v i, List.append_assoc, ← ih, rep_succ]

theorem wgt_append (M : DFA T σ) (c : σ → T → ℕ) (u v : List T) (q : σ) :
    wgt M c q (u ++ v) = wgt M c q u + wgt M c (M.evalFrom q u) v := by
  induction u generalizing q with
  | nil => simp [wgt]
  | cons a u ih => simp [wgt, ih, Nat.add_assoc]

theorem evalFrom_rep (M : DFA T σ) {q : σ} {v : List T} (h : M.evalFrom q v = q) (i : ℕ) :
    M.evalFrom q (rep v i) = q := by
  induction i with
  | zero => simp
  | succ i ih => rw [rep_succ, M.evalFrom_of_append, h, ih]

theorem wgt_rep (M : DFA T σ) (c : σ → T → ℕ) {q : σ} {v : List T} (h : M.evalFrom q v = q) (i : ℕ) :
    wgt M c q (rep v i) = i * wgt M c q v := by
  induction i with
  | zero => simp [wgt]
  | succ i ih => rw [rep_succ, wgt_append, h, ih]; ring

section grammar

variable (g : ContextFreeGrammar T) (M : DFA T σ)

/-- Sentential form of a word. -/
abbrev tm (w : List T) : List (Symbol T g.NT) := w.map Symbol.terminal

/-- `DX X p s w p'`: `s` derives the word `w`, `M` reads `w` from `p` to `p'`, and every nonterminal used, with the states
before and after its word, is a type in `X`. -/
inductive DX (X : Finset (g.NT × σ × σ)) : σ → List (Symbol T g.NT) → List T → σ → Prop
  | nil (p : σ) : DX X p [] [] p
  | term {p p' : σ} {a : T} {s : List (Symbol T g.NT)} {w : List T} :
      DX X (M.step p a) s w p' → DX X p (Symbol.terminal a :: s) (a :: w) p'
  | nont {p q p' : σ} {A : g.NT} {r : ContextFreeRule T g.NT} {s : List (Symbol T g.NT)} {w w' : List T} :
      r ∈ g.rules → r.input = A → (A, p, q) ∈ X → DX X p r.output w q → DX X q s w' p' →
      DX X p (Symbol.nonterminal A :: s) (w ++ w') p'

variable {g M}

theorem derives_rule {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules) (s : List (Symbol T g.NT)) :
    g.Derives (Symbol.nonterminal r.input :: s) (r.output ++ s) :=
  ContextFreeGrammar.Produces.single ⟨r, hr, .head s⟩

theorem DX.derives {X : Finset (g.NT × σ × σ)} {p p' : σ} {s : List (Symbol T g.NT)} {w : List T}
    (h : DX g M X p s w p') : g.Derives s (tm g w) := by
  induction h with
  | nil => exact .refl _
  | @term p p' a s w _ ih => simpa using ih.append_left [Symbol.terminal a]
  | @nont p q p' A r s w w' hr hA _ _ _ ih1 ih2 =>
    subst hA
    have := ((derives_rule hr s).trans (ih1.append_right s)).trans (ih2.append_left (tm g w))
    simpa [tm] using this

theorem DX.eval {X : Finset (g.NT × σ × σ)} {p p' : σ} {s : List (Symbol T g.NT)} {w : List T}
    (h : DX g M X p s w p') : M.evalFrom p w = p' := by
  induction h with
  | nil => rfl
  | term _ ih => simpa using ih
  | nont _ _ _ _ _ ih1 ih2 => rw [M.evalFrom_of_append, ih1, ih2]

theorem DX.append {X : Finset (g.NT × σ × σ)} {p q p' : σ} {s t : List (Symbol T g.NT)} {w w' : List T}
    (h : DX g M X p s w q) (h' : DX g M X q t w' p') : DX g M X p (s ++ t) (w ++ w') p' := by
  induction h with
  | nil => exact h'
  | term _ ih => exact .term (ih h')
  | nont hr hA hX h1 _ _ ih2 => rw [List.append_assoc]; exact .nont hr hA hX h1 (ih2 h')

theorem DX.split {X : Finset (g.NT × σ × σ)} (s : List (Symbol T g.NT)) {t : List (Symbol T g.NT)} {p p' : σ}
    {w : List T} (h : DX g M X p (s ++ t) w p') :
    ∃ w₁ w₂ q, w = w₁ ++ w₂ ∧ DX g M X p s w₁ q ∧ DX g M X q t w₂ p' := by
  induction s generalizing p w with
  | nil => exact ⟨[], w, p, rfl, .nil p, h⟩
  | cons b s ih =>
    rw [List.cons_append] at h
    cases h with
    | term h1 =>
      obtain ⟨w₁, w₂, q, rfl, h2, h3⟩ := ih h1
      exact ⟨_, w₂, q, rfl, .term h2, h3⟩
    | nont hr hA hX h1 h1' =>
      obtain ⟨w₁, w₂, q, rfl, h2, h3⟩ := ih h1'
      exact ⟨_, w₂, q, (List.append_assoc _ _ _).symm, .nont hr hA hX h1 h2, h3⟩

theorem DX.of_tm (X : Finset (g.NT × σ × σ)) (w : List T) (p : σ) :
    DX g M X p (tm g w) w (M.evalFrom p w) := by
  induction w generalizing p with
  | nil => exact .nil p
  | cons a w ih => exact .term (ih _)

open Classical in
/-- All types. -/
noncomputable def allTypes (g : ContextFreeGrammar T) (σ : Type*) [Fintype σ] : Finset (g.NT × σ × σ) :=
  (g.rules.image ContextFreeRule.input) ×ˢ (Finset.univ ×ˢ Finset.univ)

theorem DX.of_derives [Fintype σ] {s : List (Symbol T g.NT)} {w : List T} (h : g.Derives s (tm g w)) (p : σ) :
    DX g M (allTypes g σ) p s w (M.evalFrom p w) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact .of_tm _ _ _
  | head h1 _ ih =>
    obtain ⟨r, hr, h2⟩ := h1
    obtain ⟨a, b, rfl, rfl⟩ := h2.exists_parts
    rw [List.append_assoc] at ih ⊢
    obtain ⟨w₁, w₂, q, rfl, h3, h4⟩ := DX.split _ ih
    obtain ⟨w₃, w₄, q', rfl, h5, h6⟩ := DX.split _ h4
    refine h3.append (.nont hr rfl ?_ h5 h6)
    classical
    simp only [allTypes, Finset.mem_product, Finset.mem_univ, and_true]
    exact Finset.mem_image_of_mem _ hr

open Classical in
/-- Cutting at an innermost occurrence of the type `(A, q, q')`. -/
theorem DX.cut {X : Finset (g.NT × σ × σ)} (A : g.NT) (q q' : σ) {p p' : σ} {s : List (Symbol T g.NT)} {w : List T}
    (h : DX g M X p s w p') :
    DX g M (X.erase (A, q, q')) p s w p' ∨
      ∃ a x b r, w = a ++ x ++ b ∧ r ∈ g.rules ∧ r.input = A ∧
        g.Derives s (tm g a ++ Symbol.nonterminal A :: tm g b) ∧ M.evalFrom p a = q ∧
        DX g M (X.erase (A, q, q')) q r.output x q' := by
  induction h with
  | nil p => exact .inl (.nil p)
  | @term p p' a s w _ ih =>
    rcases ih with h | ⟨a', x, b, r, rfl, hr, hA, hd, he, hx⟩
    · exact .inl (.term h)
    · exact .inr ⟨a :: a', x, b, r, by simp, hr, hA, by simpa using hd.append_left [Symbol.terminal a], by simpa using he, hx⟩
  | @nont p q₁ p' B r s w w' hr hB hX h1 h2 ih1 ih2 =>
    subst hB
    have d1 : g.Derives (Symbol.nonterminal r.input :: s) (tm g w ++ s) :=
      (derives_rule hr s).trans (h1.derives.append_right s)
    rcases ih2 with h2' | ⟨a, x, b, r', rfl, hr', hA, hd, he, hx⟩
    · rcases ih1 with h1' | ⟨a, x, b, r', rfl, hr', hA, hd, he, hx⟩
      · by_cases ht : (r.input, p, q₁) = (A, q, q')
        · obtain ⟨rfl, rfl, rfl⟩ : r.input = A ∧ p = q ∧ q₁ = q' := by simpa using ht
          exact .inr ⟨[], w, w', r, by simp, hr, rfl,
            by simpa using h2.derives.append_left [Symbol.nonterminal r.input], rfl, h1'⟩
        · exact .inl (.nont hr rfl (Finset.mem_erase.2 ⟨ht, hX⟩) h1' h2')
      · refine .inr ⟨a, x, b ++ w', r', by simp, hr', hA, ?_, he, hx⟩
        have := ((derives_rule hr s).trans (hd.append_right s)).trans
          (h2.derives.append_left (tm g a ++ Symbol.nonterminal A :: tm g b))
        simpa [tm] using this
    · refine .inr ⟨w ++ a, x, b, r', by simp, hr', hA, ?_, by rw [M.evalFrom_of_append, h1.eval, he], hx⟩
      have := d1.trans (hd.append_left (tm g w))
      simpa [tm] using this

variable (g M)

/-- `w`, read from `p` and derived from `s`, can be pumped along loops of positive weight. -/
def Pump (c : σ → T → ℕ) (p : σ) (s : List (Symbol T g.NT)) (w : List T) : Prop :=
  ∃ u v x y z, w = u ++ v ++ x ++ y ++ z ∧
    M.evalFrom (M.evalFrom p u) v = M.evalFrom p u ∧
    M.evalFrom (M.evalFrom p (u ++ v ++ x)) y = M.evalFrom p (u ++ v ++ x) ∧
    0 < wgt M c (M.evalFrom p u) v + wgt M c (M.evalFrom p (u ++ v ++ x)) y ∧
    ∀ i, g.Derives s (tm g (u ++ rep v i ++ x ++ rep y i ++ z))

variable {g M}

theorem Pump.lift {c : σ → T → ℕ} {p : σ} {s s₀ : List (Symbol T g.NT)} {a x b : List T}
    (h : Pump g M c (M.evalFrom p a) s x) (hd : g.Derives s₀ (tm g a ++ s ++ tm g b)) :
    Pump g M c p s₀ (a ++ x ++ b) := by
  obtain ⟨u, v, x, y, z, rfl, h1, h2, h3, h4⟩ := h
  have e : M.evalFrom p (a ++ u ++ v ++ x) = M.evalFrom (M.evalFrom p a) (u ++ v ++ x) := by
    rw [← M.evalFrom_of_append]; simp
  refine ⟨a ++ u, v, x, y, z ++ b, by simp, ?_, ?_, ?_, fun i => ?_⟩
  · rw [M.evalFrom_of_append p a u]; exact h1
  · rw [e]; exact h2
  · rw [e, M.evalFrom_of_append p a u]; exact h3
  · have := hd.trans (((h4 i).append_left (tm g a)).append_right (tm g b))
    simpa [tm] using this

theorem derives_iter {A : g.NT} {a b : List T}
    (h : g.Derives [Symbol.nonterminal A] (tm g a ++ Symbol.nonterminal A :: tm g b)) (i : ℕ) :
    g.Derives [Symbol.nonterminal A] (tm g (rep a i) ++ Symbol.nonterminal A :: tm g (rep b i)) := by
  induction i with
  | zero => simpa using ContextFreeGrammar.Derives.refl _
  | succ i ih =>
    have := ih.trans ((h.append_left (tm g (rep a i))).append_right (tm g (rep b i)) |> fun h => by simpa using h)
    rw [rep_succ', rep_succ]
    simpa [tm] using this

/-- Main step: few types and much weight give a pump. -/
theorem pump_of_weight {c : σ → T → ℕ} (hc : ∀ q a, c q a ≤ 1) {m : ℕ} (hm : 1 ≤ m)
    (hmr : ∀ r ∈ g.rules, r.output.length ≤ m) (n : ℕ) :
    ∀ (X : Finset (g.NT × σ × σ)), X.card = n → ∀ {p p' : σ} {s : List (Symbol T g.NT)} {w : List T},
      DX g M X p s w p' → s.length * m ^ n < wgt M c p w → Pump g M c p s w := by
  classical
  induction n with
  | zero =>
    intro X hX p p' s w h
    rw [Finset.card_eq_zero] at hX
    subst hX
    induction h with
    | nil => intro h; simp [wgt] at h
    | @term p p' a s w h ih =>
      intro hw
      have := hc p a
      simp only [wgt, List.length_cons, pow_zero, mul_one] at hw ih
      simpa using (ih (by omega)).lift (p := p) (a := [a]) (b := []) (s₀ := Symbol.terminal a :: s)
        (by simpa [tm] using ContextFreeGrammar.Derives.refl _)
    | nont _ _ hX => simp at hX
  | succ n IH =>
    intro X hX p p' s w h
    have hpos : 1 ≤ m ^ (n + 1) := Nat.one_le_pow _ _ hm
    induction h with
    | nil => intro h; simp [wgt] at h
    | @term p p' a s w h ih =>
      intro hw
      have := hc p a
      simp only [wgt, List.length_cons, Nat.add_mul, one_mul] at hw
      simpa using (ih (by omega)).lift (p := p) (a := [a]) (b := []) (s₀ := Symbol.terminal a :: s)
        (by simpa [tm] using ContextFreeGrammar.Derives.refl _)
    | @nont p q p' A r s w w' hr hA hXm h1 h2 _ ih2 =>
      intro hw
      subst hA
      have hrule : g.Derives [Symbol.nonterminal r.input] r.output := by simpa using derives_rule hr []
      rw [wgt_append, h1.eval] at hw
      simp only [List.length_cons, Nat.add_mul, one_mul] at hw
      by_cases hs : s.length * m ^ (n + 1) < wgt M c q w'
      · have := ih2 hs
        rw [← h1.eval] at this
        simpa using this.lift (a := w) (b := []) (s₀ := Symbol.nonterminal r.input :: s)
          (by simpa [tm] using (derives_rule hr s).trans (h1.derives.append_right s))
      · have hw1 : m ^ (n + 1) < wgt M c p w := by omega
        have hP : Pump g M c p [Symbol.nonterminal r.input] w := by
          obtain ⟨a, x, b, r', rfl, hr', hA, hd, he, hx⟩ : ∃ a x b r', w = a ++ x ++ b ∧ r' ∈ g.rules ∧
              r'.input = r.input ∧
              g.Derives [Symbol.nonterminal r.input] (tm g a ++ Symbol.nonterminal r.input :: tm g b) ∧
              M.evalFrom p a = p ∧ DX g M (X.erase (r.input, p, q)) p r'.output x q := by
            rcases h1.cut r.input p q with h | ⟨a, x, b, r', e, hr', hA, hd, he, hx⟩
            · exact ⟨[], w, [], r, by simp, hr, rfl, by simpa using ContextFreeGrammar.Derives.refl _, rfl, h⟩
            · exact ⟨a, x, b, r', e, hr', hA, hrule.trans hd, he, hx⟩
          have hax : M.evalFrom p (a ++ x) = q := by rw [M.evalFrom_of_append, he, hx.eval]
          have hb : M.evalFrom q b = q := by
            have := h1.eval
            rwa [M.evalFrom_of_append, hax] at this
          have hx' : g.Derives [Symbol.nonterminal r.input] r'.output := by
            rw [← hA]; simpa using derives_rule hr' []
          rw [wgt_append, wgt_append, hax, he] at hw1
          by_cases h0 : 0 < wgt M c p a + wgt M c q b
          · refine ⟨[], a, x, b, [], by simp, by simpa using he, by simpa [hax] using hb,
              by simpa [hax] using h0, fun i => ?_⟩
            have := (derives_iter hd i).trans
              (((hx'.trans hx.derives).append_left (tm g (rep a i))).append_right (tm g (rep b i)) |> fun h => by
                simpa using h)
            simpa [tm] using this
          · have hcard : (X.erase (r.input, p, q)).card = n := by
              rw [Finset.card_erase_of_mem hXm, hX]; rfl
            have hlen : r'.output.length * m ^ n ≤ m ^ (n + 1) := by
              rw [pow_succ, mul_comm (m ^ n) m]; exact Nat.mul_le_mul_right _ (hmr r' hr')
            have := IH _ hcard hx (by omega)
            rw [← he] at this
            exact this.lift (by
              simpa [tm] using hd.trans ((hx'.append_left (tm g a)).append_right (tm g b) |> fun h => by simpa using h))
        have hP' : Pump g M c (M.evalFrom p []) [Symbol.nonterminal r.input] w := hP
        simpa using hP'.lift (a := []) (b := w') (s₀ := Symbol.nonterminal r.input :: s)
          (by simpa [tm] using h2.derives.append_left [Symbol.nonterminal r.input])

end grammar

/-- **Weak Ogden lemma relative to a finite automaton.** -/
theorem ogden_weak {L : Language T} (hL : L.IsContextFree) [Fintype σ] (M : DFA T σ) (c : σ → T → ℕ)
    (hc : ∀ q a, c q a ≤ 1) :
    ∃ K, ∀ w ∈ L, K < wgt M c M.start w → ∃ u v x y z, w = u ++ v ++ x ++ y ++ z ∧
      M.evalFrom (M.eval u) v = M.eval u ∧
      M.evalFrom (M.eval (u ++ v ++ x)) y = M.eval (u ++ v ++ x) ∧
      0 < wgt M c (M.eval u) v + wgt M c (M.eval (u ++ v ++ x)) y ∧
      ∀ i, u ++ rep v i ++ x ++ rep y i ++ z ∈ L := by
  obtain ⟨g, rfl⟩ := hL
  let m := g.rules.sup (fun r => r.output.length) + 1
  refine ⟨m ^ (allTypes g σ).card, fun w hw hK => ?_⟩
  have hd : g.Derives [Symbol.nonterminal g.initial] (tm g w) := hw
  exact pump_of_weight hc (m := m) (by omega)
    (fun r hr => (Finset.le_sup (f := fun r : ContextFreeRule T g.NT => r.output.length) hr).trans (Nat.le_succ _))
    _ _ rfl (DX.of_derives (M := M) hd M.start) (by simpa using hK)

end HTGeo

#print axioms HTGeo.ogden_weak
