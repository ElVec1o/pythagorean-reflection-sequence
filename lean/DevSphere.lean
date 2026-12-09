/-
DevSphere.lean  --  Mathlib-free (Lean core v4.13.0).  Imports DevGroup.

Sphere sizes as natural numbers, and the passage "fibres ⇒ sphere counts" of thm:general.

For any map f from words in {x, y, h} to a type β (f = eval gives G; f = ev ∘ eval gives the
image group W_T), `LenF f x d` says the least length of a word with value x is d, and
* `sph f d` = the number of words w of length d that are *canonical*: w is geodesic for f w, and
  no word of length d with a smaller code (`code`, injective: `code_inj`) has the same value.
`canon_exists`, `canon_unique` say canonical words of length d correspond one-to-one to
the values x with `LenF f x d`; so `sph f d` is the d-sphere size u_d (f = eval)
resp. u^T_d (f = ev ∘ eval).

* `sph_eq`: if ev is injective on pairs of words of total length < K, then for 2d < K the two
  sphere sizes agree.
* `sph_lt`: if two distinct values of length n have the same image under ev, the sphere of the
  image at radius n is strictly smaller.
-/
import DevGroup

namespace Dev

def gidx : Gen → Nat
  | .x => 0
  | .y => 1
  | .h => 2

/-- bijective base-3 code of a word -/
def code : List Gen → Nat
  | [] => 0
  | s :: w => gidx s + 1 + 3 * code w

theorem gidx_le (s : Gen) : gidx s ≤ 2 := by cases s <;> simp [gidx]

theorem gidx_inj {s s' : Gen} (h : gidx s = gidx s') : s = s' := by
  cases s <;> cases s' <;> simp [gidx] at h ⊢

theorem code_inj : ∀ {w w' : List Gen}, code w = code w' → w = w'
  | [], [], _ => rfl
  | [], s :: w, h => by simp [code] at h <;> omega
  | s :: w, [], h => by simp [code] at h <;> omega
  | s :: w, s' :: w', h => by
    simp only [code] at h
    have := gidx_le s; have := gidx_le s'
    have h1 : gidx s = gidx s' := by omega
    have h2 : code w = code w' := by omega
    rw [gidx_inj h1, code_inj h2]

/-- all words of length n -/
def words : Nat → List (List Gen)
  | 0 => [[]]
  | n + 1 => (words n).map (Gen.x :: ·) ++ (words n).map (Gen.y :: ·) ++ (words n).map (Gen.h :: ·)

theorem mem_words : ∀ (w : List Gen), w ∈ words w.length
  | [] => by simp [words]
  | s :: w => by
    have := mem_words w
    cases s <;> simp [words, this]

theorem len_of_mem_words : ∀ (n : Nat) (w : List Gen), w ∈ words n → w.length = n
  | 0, w, h => by simp [words] at h; rw [h]; rfl
  | n + 1, w, h => by
    simp only [words, List.mem_append, List.mem_map] at h
    rcases h with (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩ <;>
      simp [len_of_mem_words n u hu]

section
variable {β : Type}

/-- d is the least length of a word with value x -/
def LenF (f : List Gen → β) (x : β) (d : Nat) : Prop :=
  (∃ w, f w = x ∧ w.length = d) ∧ ∀ w, f w = x → d ≤ w.length

/-- w (of length d) is the canonical word of its value -/
def Canon (f : List Gen → β) (d : Nat) (w : List Gen) : Prop :=
  LenF f (f w) d ∧ ∀ w', w'.length = d → code w' < code w → f w' ≠ f w

noncomputable def bp (P : Prop) : Bool := @decide P (Classical.propDecidable P)

theorem bp_iff (P : Prop) : bp P = true ↔ P := by unfold bp; simp

/-- the size of the d-sphere -/
noncomputable def sph (f : List Gen → β) (d : Nat) : Nat := (words d).countP (fun w => bp (Canon f d w))

theorem exists_min_code (P : List Gen → Prop) (h : ∃ w, P w) :
    ∃ w, P w ∧ ∀ w', P w' → code w ≤ code w' := by
  obtain ⟨w0, hw0⟩ := h
  have key : ∀ n : Nat, (∃ w, P w ∧ code w ≤ n) → ∃ w, P w ∧ ∀ w', P w' → code w ≤ code w' := by
    intro n
    induction n with
    | zero => rintro ⟨w, hw, hl⟩; exact ⟨w, hw, fun _ _ => by omega⟩
    | succ n ih =>
      rintro ⟨w, hw, hl⟩
      by_cases h : ∃ w, P w ∧ code w ≤ n
      · exact ih h
      · exact ⟨w, hw, fun w' hw' => Classical.byContradiction fun hc => h ⟨w', hw', by omega⟩⟩
  exact key _ ⟨w0, hw0, Nat.le_refl _⟩

/-! ### the sphere count counts the sphere -/

theorem bp_congr {P Q : Prop} (h : P ↔ Q) : bp P = bp Q := by rw [propext h]

/-- every value of length d has a canonical word of length d -/
theorem canon_exists {f : List Gen → β} {x : β} {d : Nat} (hx : LenF f x d) :
    ∃ w, w.length = d ∧ f w = x ∧ Canon f d w := by
  obtain ⟨w, ⟨hw, hl⟩, hmin⟩ := exists_min_code (fun w => f w = x ∧ w.length = d) hx.1
  refine ⟨w, hl, hw, by rw [hw]; exact hx, fun w' hl' hc he => ?_⟩
  have := hmin w' ⟨by rw [he, hw], hl'⟩
  omega

theorem canon_unique {f : List Gen → β} {d : Nat} {w w' : List Gen} (h : Canon f d w)
    (h' : Canon f d w') (hl : w.length = d) (hl' : w'.length = d) (he : f w = f w') : w = w' := by
  apply code_inj
  refine Classical.byContradiction fun hne => ?_
  by_cases hlt : code w < code w'
  · exact h'.2 w hl hlt he
  · exact h.2 w' hl' (by omega) he.symm

/-! ### countP lemmas -/

theorem countP_congr' {α : Type} (p q : α → Bool) :
    ∀ (l : List α), (∀ x ∈ l, p x = q x) → l.countP p = l.countP q
  | [], _ => rfl
  | a :: l, h => by
    rw [List.countP_cons, List.countP_cons, h a (List.mem_cons_self _ _),
      countP_congr' p q l (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem countP_le' {α : Type} (p q : α → Bool) :
    ∀ (l : List α), (∀ x ∈ l, p x = true → q x = true) → l.countP p ≤ l.countP q
  | [], _ => Nat.le_refl _
  | a :: l, h => by
    rw [List.countP_cons, List.countP_cons]
    have ih := countP_le' p q l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ha := h a (List.mem_cons_self _ _)
    cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

theorem countP_lt' {α : Type} (p q : α → Bool) :
    ∀ (l : List α), (∀ x ∈ l, p x = true → q x = true) →
      (∃ x ∈ l, q x = true ∧ p x = false) → l.countP p < l.countP q
  | [], _, ⟨x, hx, _⟩ => absurd hx (List.not_mem_nil _)
  | a :: l, h, ⟨x, hx, hqx, hpx⟩ => by
    rw [List.countP_cons, List.countP_cons]
    have hle := countP_le' p q l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ha := h a (List.mem_cons_self _ _)
    rcases List.mem_cons.1 hx with rfl | hx'
    · rw [hqx, hpx]; simp; omega
    · have ih := countP_lt' p q l (fun x hx => h x (List.mem_cons_of_mem _ hx)) ⟨x, hx', hqx, hpx⟩
      cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

/-! ### the two comparison theorems -/

variable {γ : Type}

theorem lenF_of_comp {f : List Gen → β} {ev : β → γ} {w : List Gen} {d : Nat} (hw : w.length = d)
    (h : LenF (fun u => ev (f u)) (ev (f w)) d) : LenF f (f w) d :=
  ⟨⟨w, rfl, hw⟩, fun u hu => h.2 u (by show ev (f u) = ev (f w); rw [hu])⟩

/-- **below radius K/2 the spheres have the same size** -/
theorem sph_eq (f : List Gen → β) (ev : β → γ) {K : Int}
    (hinj : ∀ w w' : List Gen, (w.length : Int) + w'.length < K → ev (f w) = ev (f w') → f w = f w')
    {d : Nat} (hd : 2 * (d : Int) < K) : sph f d = sph (fun u => ev (f u)) d := by
  unfold sph
  apply countP_congr'
  intro w hw
  have hl := len_of_mem_words d w hw
  have key : Canon f d w ↔ Canon (fun u => ev (f u)) d w := by
    constructor
    · rintro ⟨hL, hc⟩
      refine ⟨⟨⟨w, rfl, hl⟩, fun u hu => Classical.byContradiction fun hlt => ?_⟩,
        fun w' hl' hlt he => hc w' hl' hlt (hinj w' w (by omega) he)⟩
      have := hinj u w (by omega) hu
      have := hL.2 u this
      omega
    · rintro ⟨hL, hc⟩
      exact ⟨lenF_of_comp hl hL, fun w' hl' hlt he => hc w' hl' hlt
        (by show ev (f w') = ev (f w); rw [he])⟩
  exact bp_congr key

/-- **a collision at radius n makes the image sphere strictly smaller** -/
theorem sph_lt (f : List Gen → β) (ev : β → γ) {n : Nat}
    (hcol : ∃ x x', LenF f x n ∧ LenF f x' n ∧ x ≠ x' ∧ ev x = ev x') :
    sph (fun u => ev (f u)) n < sph f n := by
  obtain ⟨x, x', hx, hx', hne, hev⟩ := hcol
  unfold sph
  apply countP_lt'
  · intro w hw hT
    have hl := len_of_mem_words n w hw
    obtain ⟨hL, hc⟩ := (bp_iff _).1 hT
    exact (bp_iff _).2 ⟨lenF_of_comp hl hL, fun w' hl' hlt he => hc w' hl' hlt
      (by show ev (f w') = ev (f w); rw [he])⟩
  · -- the code-least word among those of length n with value x or x'
    obtain ⟨ws, ⟨hls, hs⟩, hmin⟩ := exists_min_code (fun w => w.length = n ∧ (f w = x ∨ f w = x'))
      (by obtain ⟨⟨w, hw, hl⟩, _⟩ := hx; exact ⟨w, hl, Or.inl hw⟩)
    -- y is the value of ws, y' the other one
    have main : ∀ y y', LenF f y' n → y ≠ y' → ev y = ev y' → f ws = y →
        (∀ w, w.length = n → f w = y' → code ws ≤ code w) →
        ∃ w ∈ words n, bp (Canon f n w) = true ∧ bp (Canon (fun u => ev (f u)) n w) = false := by
      intro y y' hy' hne' hev' hws hmin'
      obtain ⟨w2, ⟨hw2, hl2⟩, hmin2⟩ := exists_min_code (fun w => f w = y' ∧ w.length = n) hy'.1
      refine ⟨w2, hl2 ▸ mem_words w2, (bp_iff _).2 ⟨by rw [hw2]; exact hy', ?_⟩, ?_⟩
      · intro w' hl' hlt he
        have := hmin2 w' ⟨by rw [he, hw2], hl'⟩
        omega
      · cases hb : bp (Canon (fun u => ev (f u)) n w2)
        · rfl
        · obtain ⟨_, hc⟩ := (bp_iff _).1 hb
          have hle := hmin' w2 hl2 hw2
          have hne2 : code ws ≠ code w2 := fun h => by
            have := code_inj h; rw [this, hw2] at hws; exact hne' hws.symm
          exact absurd (show ev (f ws) = ev (f w2) by rw [hws, hw2, hev'])
            (hc ws hls (by omega))
    rcases hs with hs | hs
    · exact main x x' hx' hne hev hs (fun w hl hw => hmin w ⟨hl, Or.inr hw⟩)
    · exact main x' x hx (fun h => hne h.symm) hev.symm hs (fun w hl hw => hmin w ⟨hl, Or.inl hw⟩)

end

end Dev
