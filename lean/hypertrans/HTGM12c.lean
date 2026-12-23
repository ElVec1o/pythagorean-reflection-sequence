import HTGM12b
import Mathlib.SetTheory.Cardinal.Finite

/-!
# HTGM12c: the word length of `W = (ℤ × F) ≀ ℤ` for `X_F` is half the `S_lab`-length (Lemma 6.9)

* `IsLen S w n`: `w` is a product of `n` elements of `S` and of no fewer.
* `len_even`: if `ellL p = 2n` then `Φ p` has `X_F`-length `n`.
* `len_exists`: every element of `X_F`-length `n` is `Φ p` for some `p` with `ellL p = 2n`.
* `card_sphere`: `#{w ∈ W : |w|_{X_F} = n} = #{p ∈ P_F : |p|_{S_lab} = 2n}`.
* `XF_generates`: every element of `W` has an `X_F`-length.
-/

namespace HTGM12

open HTGM1 HTGM6 LL

variable {F : Type} [Group F]

/-- two letters from a state with `ε = 0` multiply by an element of `X_F ∪ {1}` -/
theorem pair_mem (x : W F × Bool) (hx : epsZ x.1.pos x.2 = 0) (γ1 γ2 : GenL F) :
    ∃ y : W F, (y ∈ XF F ∨ y = 1) ∧ (step (step x γ1) γ2).1 = x.1 * y := by
  obtain ⟨w, s⟩ := x
  have hx' : epsZ w.pos s = 0 := hx
  show ∃ y : W F, (y ∈ XF F ∨ y = 1) ∧ (step (step (w, s) γ1) γ2).1 = w * y
  cases γ1 with
  | up f =>
    rw [step_up0 w s f hx']
    cases γ2 with
    | up f' =>
      rw [step_up1 _ s f' (eps_sg w s f 0 hx')]
      exact ⟨sg 0 f * sg 1 f', Or.inl (Or.inl ⟨f, f', Or.inl (by rw [sg0, sg1]; simp only [mul_assoc])⟩),
        mul_assoc _ _ _⟩
    | dn f' =>
      rw [step_dn1 _ s f' (eps_sg w s f 0 hx')]
      refine ⟨fW (f * f'⁻¹), ?_, ?_⟩
      · by_cases h : f * f'⁻¹ = 1
        · exact Or.inr (by rw [h, fW_one])
        · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨_, h, Or.inl rfl⟩)))
      · show w * sg 0 f * (sg 0 f')⁻¹ = w * fW (f * f'⁻¹)
        rw [sg0, sg0, ← fW_mul, ← fW_inv]
        group
    | nu =>
      exact ⟨sg 0 f, Or.inl (Or.inr (Or.inl ⟨f, Or.inl (sg0 f)⟩)), rfl⟩
  | dn f =>
    rw [step_dn0 w s f hx']
    cases γ2 with
    | up f' =>
      rw [step_up1 _ s f' (eps_sgi w s f 1 hx')]
      refine ⟨bW⁻¹ * fW (f⁻¹ * f') * bW, ?_, ?_⟩
      · by_cases h : f⁻¹ * f' = 1
        · refine Or.inr ?_
          rw [h, fW_one]
          group
        · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨_, h, Or.inr rfl⟩)))
      · show w * (sg 1 f)⁻¹ * sg 1 f' = w * (bW⁻¹ * fW (f⁻¹ * f') * bW)
        rw [sg1, sg1, ← fW_mul, ← fW_inv]
        group
    | dn f' =>
      rw [step_dn1 _ s f' (eps_sgi w s f 1 hx')]
      refine ⟨(sg 0 f' * sg 1 f)⁻¹,
        Or.inl (Or.inl ⟨f', f, Or.inr (by rw [sg0, sg1]; simp only [mul_assoc])⟩), ?_⟩
      show w * (sg 1 f)⁻¹ * (sg 0 f')⁻¹ = w * (sg 0 f' * sg 1 f)⁻¹
      group
    | nu =>
      exact ⟨(sg 1 f)⁻¹, Or.inl (Or.inr (Or.inr (Or.inl ⟨f, Or.inr (by rw [sg1])⟩))), rfl⟩
  | nu =>
    rw [step_nu]
    cases γ2 with
    | up f' =>
      rw [step_up1 w (!s) f' (eps_nu w s hx')]
      exact ⟨sg 1 f', Or.inl (Or.inr (Or.inr (Or.inl ⟨f', Or.inl (sg1 f')⟩))), rfl⟩
    | dn f' =>
      rw [step_dn1 w (!s) f' (eps_nu w s hx')]
      exact ⟨(sg 0 f')⁻¹, Or.inl (Or.inr (Or.inl ⟨f', Or.inr (by rw [sg0])⟩)), rfl⟩
    | nu =>
      exact ⟨1, Or.inr rfl, (mul_one w).symm⟩

/-- every element of `X_F` is realised by two letters -/
theorem mem_pair (x : W F × Bool) (hx : epsZ x.1.pos x.2 = 0) (y : W F) (hy : y ∈ XF F) :
    ∃ γ1 γ2 : GenL F, (step (step x γ1) γ2).1 = x.1 * y := by
  obtain ⟨w, s⟩ := x
  have hx' : epsZ w.pos s = 0 := hx
  show ∃ γ1 γ2 : GenL F, (step (step (w, s) γ1) γ2).1 = w * y
  rcases hy with ⟨f, f', rfl | rfl⟩ | ⟨f, rfl | rfl⟩ | ⟨f, rfl | rfl⟩ | ⟨f, _, rfl | rfl⟩
  · refine ⟨.up f, .up f', ?_⟩
    rw [step_up0 w s f hx', step_up1 _ s f' (eps_sg w s f 0 hx'), sg0, sg1]
    show w * (fW f * bW) * (zW * fW f' * bW) = _
    simp only [mul_assoc]
  · refine ⟨.dn f', .dn f, ?_⟩
    rw [step_dn0 w s f' hx', step_dn1 _ s f (eps_sgi w s f' 1 hx'), sg0, sg1]
    show w * (zW * fW f' * bW)⁻¹ * (fW f * bW)⁻¹ = _
    group
  · refine ⟨.up f, .nu, ?_⟩
    rw [step_up0 w s f hx', sg0]
    rfl
  · refine ⟨.nu, .dn f, ?_⟩
    rw [step_nu, step_dn1 w (!s) f (eps_nu w s hx'), sg0]
  · refine ⟨.nu, .up f, ?_⟩
    rw [step_nu, step_up1 w (!s) f (eps_nu w s hx'), sg1]
  · refine ⟨.dn f, .nu, ?_⟩
    rw [step_dn0 w s f hx', sg1]
    rfl
  · refine ⟨.up f, .dn 1, ?_⟩
    rw [step_up0 w s f hx', step_dn1 _ s 1 (eps_sg w s f 0 hx'), sg0, sg0, fW_one]
    show w * (fW f * bW) * (1 * bW)⁻¹ = _
    group
  · refine ⟨.dn 1, .up f, ?_⟩
    rw [step_dn0 w s 1 hx', step_up1 _ s f (eps_sgi w s 1 1 hx'), sg1, sg1, fW_one]
    show w * (zW * 1 * bW)⁻¹ * (zW * fW f * bW) = _
    group

theorem ev_two (x : W F × Bool) (hx : epsZ x.1.pos x.2 = 0) (γ1 γ2 : GenL F) :
    epsZ (step (step x γ1) γ2).1.pos (step (step x γ1) γ2).2 = 0 := by
  rw [eps_step, eps_step, hx]
  rfl

/-- a word of `2n` letters from a state with `ε = 0` gives a product of at most `n` elements of `X_F` -/
theorem pairs_word : ∀ (n : ℕ) (l : List (GenL F)), l.length = 2 * n →
    ∀ x : W F × Bool, epsZ x.1.pos x.2 = 0 →
    ∃ xs : List (W F), (∀ y ∈ xs, y ∈ XF F) ∧ xs.length ≤ n ∧ (l.foldl step x).1 = x.1 * xs.prod := by
  intro n
  induction n with
  | zero =>
    intro l hl x _
    cases l with
    | nil => exact ⟨[], fun y hy => absurd hy (List.not_mem_nil), le_refl 0, (mul_one x.1).symm⟩
    | cons γ t => simp only [List.length_cons] at hl; omega
  | succ n ih =>
    intro l hl x hx
    cases l with
    | nil => simp only [List.length_nil] at hl; omega
    | cons γ1 t =>
      cases t with
      | nil => simp only [List.length_cons, List.length_nil] at hl; omega
      | cons γ2 l' =>
        simp only [List.length_cons] at hl
        obtain ⟨y, hy, hstep⟩ := pair_mem x hx γ1 γ2
        obtain ⟨xs, hxs, hlen, hprod⟩ := ih l' (by omega) _ (ev_two x hx γ1 γ2)
        have hf : ((γ1 :: γ2 :: l').foldl step x).1 = x.1 * y * xs.prod := by
          show (l'.foldl step (step (step x γ1) γ2)).1 = _
          rw [hprod, hstep]
        rcases hy with hy | hy
        · refine ⟨y :: xs, ?_, ?_, ?_⟩
          · intro z hz
            rcases List.mem_cons.1 hz with h | h
            · rw [h]; exact hy
            · exact hxs z h
          · simp only [List.length_cons]; omega
          · rw [hf, List.prod_cons, mul_assoc]
        · refine ⟨xs, hxs, by omega, ?_⟩
          rw [hf, hy, mul_one]

/-- a product of `m` elements of `X_F` is reached by a word of `2m` letters -/
theorem word_pairs : ∀ (xs : List (W F)), (∀ y ∈ xs, y ∈ XF F) →
    ∀ x : W F × Bool, epsZ x.1.pos x.2 = 0 →
    ∃ l : List (GenL F), l.length = 2 * xs.length ∧ (l.foldl step x).1 = x.1 * xs.prod := by
  intro xs
  induction xs with
  | nil => intro _ x _; exact ⟨[], rfl, (mul_one x.1).symm⟩
  | cons y xs ih =>
    intro hxs x hx
    obtain ⟨γ1, γ2, hstep⟩ := mem_pair x hx y (hxs y (List.mem_cons_self))
    obtain ⟨l, hl, hprod⟩ := ih (fun z hz => hxs z (List.mem_cons_of_mem _ hz)) _ (ev_two x hx γ1 γ2)
    refine ⟨γ1 :: γ2 :: l, by simp only [List.length_cons]; omega, ?_⟩
    show (l.foldl step (step (step x γ1) γ2)).1 = _
    rw [hprod, hstep, List.prod_cons, mul_assoc]

/-! ### Word length in `W` -/

/-- `w` is a product of `n` elements of `S` -/
def Len (S : Set (W F)) (w : W F) (n : ℕ) : Prop :=
  ∃ xs : List (W F), (∀ y ∈ xs, y ∈ S) ∧ xs.prod = w ∧ xs.length = n

/-- the word length of `w` with respect to `S` is `n` -/
def IsLen (S : Set (W F)) (w : W F) (n : ℕ) : Prop := Len S w n ∧ ∀ m, Len S w m → n ≤ m

theorem hat_eval (l : List (GenL F)) : hat (evalL l) = l.foldl step ((1 : W F), true) := by
  have h := hat_foldl l (oneL : PL F)
  rw [hat_one] at h
  exact h

theorem Φ_eval (l : List (GenL F)) : Φ (evalL l) = (l.foldl step ((1 : W F), true)).1 :=
  congrArg Prod.fst (hat_eval l)

theorem eps_eval (l : List (GenL F)) :
    epsZ (evalL l).g.k (evalL l).g.s = ((l.length : ℕ) : ℤ) % 2 := by
  have h := eps_foldl l ((1 : W F), true)
  rw [← hat_eval] at h
  have h3 : epsZ ((1 : W F), true).1.pos ((1 : W F), true).2 = 0 := rfl
  rw [h3] at h
  have h4 : epsZ (evalL l).g.k (evalL l).g.s = (0 + ((l.length : ℕ) : ℤ)) % 2 := h
  omega

theorem eps_ell (p : PL F) : epsZ p.g.k p.g.s = ((ellL p : ℕ) : ℤ) % 2 := by
  obtain ⟨l, hl, hlen⟩ := (label_metric p).1
  have h := eps_eval l
  rw [hl, hlen] at h
  exact h

/-- an element with `Φ q = Φ p`, both of even length, is `p` -/
theorem Φ_inj_even {p q : PL F} (hp : epsZ p.g.k p.g.s = 0) (hq : epsZ q.g.k q.g.s = 0)
    (h : Φ p = Φ q) : p = q := by
  have hk : p.g.k = q.g.k := congrArg Wr.pos h
  rw [← hk] at hq
  exact hat_inj (Prod.ext h (eps_inj (hp.trans hq.symm)))

theorem Len_le (p : PL F) (hp : epsZ p.g.k p.g.s = 0) (m : ℕ) (h : Len (XF F) (Φ p) m) :
    ellL p ≤ 2 * m := by
  obtain ⟨xs, hxs, hprod, hlen⟩ := h
  obtain ⟨l, hl, hf⟩ := word_pairs xs hxs ((1 : W F), true) rfl
  have h1 : Φ (evalL l) = Φ p := by
    rw [Φ_eval, hf, hprod]
    exact one_mul (Φ p)
  have h2 : epsZ (evalL l).g.k (evalL l).g.s = 0 := by
    rw [eps_eval, hl]
    omega
  have h5 := Φ_inj_even h2 hp h1
  have h6 := ellL_le_length l
  rw [h5, hl, hlen] at h6
  exact h6

/-- **Lemma 6.9, length.**  `|Φ p|_{X_F} = ellL p / 2` when `ellL p` is even. -/
theorem len_even (p : PL F) (n : ℕ) (h : ellL p = 2 * n) : IsLen (XF F) (Φ p) n := by
  have hp : epsZ p.g.k p.g.s = 0 := by
    rw [eps_ell, h]
    omega
  obtain ⟨l, hl, hlen⟩ := (label_metric p).1
  obtain ⟨xs, hxs, hle, hprod⟩ := pairs_word n l (by omega) ((1 : W F), true) rfl
  have h1 : xs.prod = Φ p := by
    rw [← hl, Φ_eval, hprod]
    exact (one_mul xs.prod).symm
  have hmin : ∀ m, Len (XF F) (Φ p) m → n ≤ m := fun m hm => by
    have := Len_le p hp m hm
    omega
  have h2 : Len (XF F) (Φ p) xs.length := ⟨xs, hxs, h1, rfl⟩
  have h3 := hmin _ h2
  have h4 : xs.length = n := by omega
  exact ⟨h4 ▸ h2, hmin⟩

/-- **Lemma 6.9, surjectivity on spheres.** -/
theorem len_exists (w : W F) (n : ℕ) (h : IsLen (XF F) w n) : ∃ p : PL F, Φ p = w ∧ ellL p = 2 * n := by
  obtain ⟨xs, hxs, hprod, hlen⟩ := h.1
  obtain ⟨l, hl, hf⟩ := word_pairs xs hxs ((1 : W F), true) rfl
  have h1 : Φ (evalL l) = w := by
    rw [Φ_eval, hf, hprod]
    exact one_mul w
  have h6 := ellL_le_length l
  have h7 := eps_ell (evalL l)
  have h2 : epsZ (evalL l).g.k (evalL l).g.s = 0 := by
    rw [eps_eval, hl]
    omega
  obtain ⟨n', hn'⟩ : ∃ n', ellL (evalL l) = 2 * n' := ⟨ellL (evalL l) / 2, by omega⟩
  have h8 := len_even (evalL l) n' hn'
  rw [h1] at h8
  have h9 := h.2 n' h8.1
  exact ⟨evalL l, h1, by omega⟩

/-- **Spheres of `W` for `X_F` and spheres of even radius of `P_F` for `S_lab` have the same size.** -/
theorem card_sphere (n : ℕ) :
    Nat.card {w : W F // IsLen (XF F) w n} = Nat.card {p : PL F // ellL p = 2 * n} := by
  refine (Nat.card_congr (Equiv.ofBijective
    (fun p : {p : PL F // ellL p = 2 * n} => (⟨Φ p.1, len_even p.1 n p.2⟩ : {w : W F // IsLen (XF F) w n}))
    ⟨?_, ?_⟩)).symm
  · rintro ⟨p, hp⟩ ⟨q, hq⟩ h
    have h1 : Φ p = Φ q := congrArg Subtype.val h
    have ep : epsZ p.g.k p.g.s = 0 := by rw [eps_ell, hp]; omega
    have eq : epsZ q.g.k q.g.s = 0 := by rw [eps_ell, hq]; omega
    exact Subtype.ext (Φ_inj_even ep eq h1)
  · rintro ⟨w, hw⟩
    obtain ⟨p, hp, hl⟩ := len_exists w n hw
    exact ⟨⟨p, hl⟩, Subtype.ext hp⟩

/-- **`X_F` generates `W`.** -/
theorem XF_generates (w : W F) : ∃ n, IsLen (XF F) w n := by
  obtain ⟨s, hs⟩ : ∃ s : Bool, epsZ w.pos s = 0 := by
    rcases epsZ_cases w.pos true with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, by rw [show false = !true from rfl, eps_not, h]; rfl⟩
  obtain ⟨p, hp⟩ := hat_surj w s
  have h1 : Φ p = w := congrArg Prod.fst hp
  have h2 : p.g.s = s := congrArg Prod.snd hp
  have h3 : p.g.k = w.pos := congrArg Wr.pos h1
  have h4 : epsZ p.g.k p.g.s = 0 := by rw [h2, h3]; exact hs
  rw [eps_ell] at h4
  have h5 := len_even p (ellL p / 2) (by omega)
  rw [h1] at h5
  exact ⟨_, h5⟩

end HTGM12

#print axioms HTGM12.len_even
#print axioms HTGM12.len_exists
#print axioms HTGM12.card_sphere
#print axioms HTGM12.XF_generates
