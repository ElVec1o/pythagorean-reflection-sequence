/-
BodartQ35.lean  --  Mathlib-free (Lean core v4.13.0).

Word length in Bodart's group G_I = central extension of C2 wr Z by <z>,
generating set S' = {a, t, t^-1, z}.  Source: private/q35/q35.tex, Theorem A.

Model.  An element is the normal form
    (prod_{i in A, increasing} a_i) * z^bit * t^pos,       a_i = t^i a t^-i,
stored as `Elt` = (strictly increasing list `lamps` = A, `pos` = p, `bit`).
Right multiplication by the generators (`step`):
    * t, t^-1 : pos +- 1;   * z : flip bit;
    * a : toggle lamp `pos`, and flip bit by the parity of
          #{ i in A : i > pos, I (i - pos) }
      (moving a_pos left past a_i, i > pos, costs z^{chi(i-pos)}).
Only the values of I at positive integers are ever used, so I : Int -> Bool is
arbitrary here (the paper's I = -I, 0 notin I is the case where this is G_I; the
relations of the presentation are checked in the section `act`/`rel_*` below).

Word length is the true minimum over all words in {a,t,t^-1,z}: `IsWordLength`.
-/

namespace BodartQ35

/-! ## Data -/

inductive Gen where
  | a | t | ti | z
  deriving DecidableEq, Repr

structure Elt where
  lamps : List Int
  pos : Int
  bit : Bool
  deriving DecidableEq, Repr

/-- strictly increasing list of integers (= a finite subset of Z, canonically) -/
def Sorted (A : List Int) : Prop := List.Pairwise (fun x y : Int => x < y) A

def toggle (p : Int) : List Int → List Int
  | [] => [p]
  | x :: xs => if p < x then p :: x :: xs else if p = x then xs else x :: toggle p xs

def ind : Bool → Nat
  | true => 1
  | false => 0

/-- sum of `f` over the list -/
def ssum (f : Int → Nat) : List Int → Nat
  | [] => 0
  | x :: xs => f x + ssum f xs

/-- c_R(i) = #{ j in A : j > i, j - i in I }  (as a natural number) -/
def CR (I : Int → Bool) (A : List Int) (i : Int) : Nat :=
  ssum (fun j => ind (decide (i < j) && I (j - i))) A

/-- c_L(i) = #{ j in A : j < i, i - j in I } -/
def CL (I : Int → Bool) (A : List Int) (i : Int) : Nat :=
  ssum (fun j => ind (decide (j < i) && I (i - j))) A

/-- e(A) = #{ (i,j) : i,j in A, i < j, j - i in I }  (= #{{i,j} ⊂ A : i - j ∈ I} for I = -I) -/
def E (I : Int → Bool) (A : List Int) : Nat := ssum (fun i => CR I A i) A

def par (n : Nat) : Bool := n % 2 == 1

def one : Elt := ⟨[], 0, false⟩

/-- right multiplication by a generator -/
def step (I : Int → Bool) (g : Elt) : Gen → Elt
  | .a => ⟨toggle g.pos g.lamps, g.pos, xor g.bit (par (CR I g.lamps g.pos))⟩
  | .t => ⟨g.lamps, g.pos + 1, g.bit⟩
  | .ti => ⟨g.lamps, g.pos - 1, g.bit⟩
  | .z => ⟨g.lamps, g.pos, !g.bit⟩

/-- value of a word read left to right: s1 s2 ... sk -/
def eval (I : Int → Bool) (w : List Gen) : Elt := w.foldl (step I) one

/-- the true word length: some word of length n represents g, and none shorter does -/
def IsWordLength (I : Int → Bool) (g : Elt) (n : Nat) : Prop :=
  (∃ w : List Gen, w.length = n ∧ eval I w = g) ∧ ∀ w : List Gen, eval I w = g → n ≤ w.length

/-- max(A ∪ {0}) -/
def hA : List Int → Int
  | [] => 0
  | x :: xs => max x (hA xs)

/-- min(A ∪ {0}) -/
def lA : List Int → Int
  | [] => 0
  | x :: xs => min x (lA xs)

def absI (p : Int) : Int := max p (-p)

/-- lamplighter length  l(A,p) = |A| + 2(R' - L') - |p|,
    R' = max(A ∪ {0,p}) = max (hA A) p,  L' = min(A ∪ {0,p}) = min (lA A) p -/
def ell (A : List Int) (p : Int) : Int :=
  (A.length : Int) + 2 * (max (hA A) p - min (lA A) p) - absI p

/-- Definition (rigid), q35.tex Def. 2, with λ = min(0,p), ρ = max(0,p). -/
def Rigid (I : Int → Bool) (A : List Int) (p : Int) : Prop :=
  (∀ i ∈ A, i ≤ min 0 p → CL I A i % 2 = 0) ∧
  (∀ i ∈ A, max 0 p ≤ i → CR I A i % 2 = 0) ∧
  (p = 0 → E I A % 2 = 0)

/-- the bit of the short lift of a rigid (A,p) -/
def beta (I : Int → Bool) (A : List Int) (p : Int) : Bool :=
  if p < 0 then par (E I A) else false

/-! ## Elementary lemmas -/

theorem par_add (m n : Nat) : par (m + n) = xor (par m) (par n) := by
  unfold par
  have hm : m % 2 = 0 ∨ m % 2 = 1 := by omega
  have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hm with hm | hm <;> rcases hn with hn | hn
  · have h : (m + n) % 2 = 0 := by omega
    simp [hm, hn, h]
  · have h : (m + n) % 2 = 1 := by omega
    simp [hm, hn, h]
  · have h : (m + n) % 2 = 1 := by omega
    simp [hm, hn, h]
  · have h : (m + n) % 2 = 0 := by omega
    simp [hm, hn, h]

theorem par_congr {m n : Nat} (h : m % 2 = n % 2) : par m = par n := by
  simp [par, h]

theorem par_even {n : Nat} (h : n % 2 = 0) : par n = false := by
  simp [par, h]

theorem par_odd {n : Nat} (h : n % 2 = 1) : par n = true := by
  simp [par, h]

theorem ind_false {c : Prop} [Decidable c] (h : ¬ c) (b : Bool) : ind (decide c && b) = 0 := by
  simp [h, ind]

theorem sorted_cons {x : Int} {xs : List Int} :
    Sorted (x :: xs) ↔ (∀ y ∈ xs, x < y) ∧ Sorted xs := List.pairwise_cons

theorem toggle_cons (p x : Int) (xs : List Int) :
    toggle p (x :: xs) = if p < x then p :: x :: xs else if p = x then xs else x :: toggle p xs := rfl

theorem mem_toggle_sub {p y : Int} : ∀ {A : List Int}, y ∈ toggle p A → y = p ∨ y ∈ A
  | [], h => by simp [toggle] at h; exact Or.inl h
  | x :: xs, h => by
    rw [toggle_cons] at h
    by_cases h1 : p < x
    · rw [if_pos h1] at h
      simp at h
      rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (by simp [h])
      · exact Or.inr (by simp [h])
    · rw [if_neg h1] at h
      by_cases h2 : p = x
      · rw [if_pos h2] at h
        exact Or.inr (List.mem_cons_of_mem _ h)
      · rw [if_neg h2] at h
        simp at h
        rcases h with h | h
        · exact Or.inr (by simp [h])
        · rcases mem_toggle_sub h with h' | h'
          · exact Or.inl h'
          · exact Or.inr (List.mem_cons_of_mem _ h')

theorem mem_toggle_of_ne {p y : Int} (hy : y ≠ p) : ∀ (A : List Int), y ∈ toggle p A ↔ y ∈ A
  | [] => by simp [toggle, hy]
  | x :: xs => by
    rw [toggle_cons]
    by_cases h1 : p < x
    · rw [if_pos h1]; simp [hy]
    · rw [if_neg h1]
      by_cases h2 : p = x
      · rw [if_pos h2]; subst h2; simp [hy]
      · rw [if_neg h2]; simp [mem_toggle_of_ne hy xs]

theorem sorted_toggle (p : Int) : ∀ {A : List Int}, Sorted A → Sorted (toggle p A)
  | [], _ => by simp [toggle, Sorted]
  | x :: xs, h => by
    rw [sorted_cons] at h
    rw [toggle_cons]
    by_cases h1 : p < x
    · rw [if_pos h1, sorted_cons]
      refine ⟨?_, sorted_cons.2 h⟩
      intro y hy
      simp at hy
      rcases hy with hy | hy
      · omega
      · have := h.1 y hy; omega
    · rw [if_neg h1]
      by_cases h2 : p = x
      · rw [if_pos h2]; exact h.2
      · rw [if_neg h2, sorted_cons]
        refine ⟨?_, sorted_toggle p h.2⟩
        intro y hy
        rcases mem_toggle_sub hy with hy | hy
        · omega
        · exact h.1 y hy

theorem mem_toggle_self {p : Int} : ∀ {A : List Int}, Sorted A → (p ∈ toggle p A ↔ p ∉ A)
  | [], _ => by simp [toggle]
  | x :: xs, h => by
    rw [sorted_cons] at h
    rw [toggle_cons]
    by_cases h1 : p < x
    · rw [if_pos h1]
      have hn : p ∉ x :: xs := by
        intro hm; simp at hm
        rcases hm with hm | hm
        · omega
        · have := h.1 p hm; omega
      simp only [List.mem_cons, true_or, true_iff]
      exact fun hm => hn (List.mem_cons.2 hm)
    · rw [if_neg h1]
      by_cases h2 : p = x
      · rw [if_pos h2]
        subst h2
        have hn : p ∉ xs := by
          intro hm; have := h.1 p hm; omega
        simp [hn]
      · rw [if_neg h2]
        simp only [List.mem_cons, h2, false_or]
        exact mem_toggle_self h.2

theorem toggle_of_lt (p : Int) : ∀ {A : List Int}, (∀ y ∈ A, p < y) → toggle p A = p :: A
  | [], _ => rfl
  | x :: xs, h => by
    have : p < x := h x (by simp)
    rw [toggle_cons, if_pos this]

theorem toggle_toggle (p : Int) : ∀ {A : List Int}, Sorted A → toggle p (toggle p A) = A
  | [], _ => by
    show toggle p [p] = []
    rw [toggle_cons, if_neg (Int.lt_irrefl p), if_pos rfl]
  | x :: xs, h => by
    rw [sorted_cons] at h
    by_cases h1 : p < x
    · rw [toggle_cons, if_pos h1, toggle_cons, if_neg (Int.lt_irrefl p), if_pos rfl]
    · by_cases h2 : p = x
      · subst h2
        rw [toggle_cons, if_neg h1, if_pos rfl, toggle_of_lt p h.1]
      · rw [toggle_cons, if_neg h1, if_neg h2, toggle_cons, if_neg h1, if_neg h2,
          toggle_toggle p h.2]

/-! ### finite sums -/

theorem ssum_congr {f g : Int → Nat} : ∀ {A : List Int}, (∀ x ∈ A, f x = g x) → ssum f A = ssum g A
  | [], _ => rfl
  | x :: xs, h => by
    simp only [ssum]
    rw [h x (by simp), ssum_congr (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem ssum_add (f g : Int → Nat) : ∀ A : List Int,
    ssum (fun x => f x + g x) A = ssum f A + ssum g A
  | [] => rfl
  | x :: xs => by
    simp only [ssum]
    rw [ssum_add f g xs]
    omega

theorem ssum_eq_zero {f : Int → Nat} : ∀ {A : List Int}, (∀ x ∈ A, f x = 0) → ssum f A = 0
  | [], _ => rfl
  | x :: xs, h => by
    simp only [ssum]
    rw [h x (by simp), ssum_eq_zero (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem ssum_even {f : Int → Nat} : ∀ {A : List Int}, (∀ x ∈ A, f x % 2 = 0) → ssum f A % 2 = 0
  | [], _ => rfl
  | x :: xs, h => by
    simp only [ssum]
    have h1 := h x (by simp)
    have h2 := ssum_even (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem exists_of_ssum_ne_zero {f : Int → Nat} : ∀ {A : List Int}, ssum f A ≠ 0 → ∃ x ∈ A, f x ≠ 0
  | [], h => absurd rfl h
  | x :: xs, h => by
    by_cases hx : f x = 0
    · simp only [ssum, hx, Nat.zero_add] at h
      obtain ⟨y, hy, hfy⟩ := exists_of_ssum_ne_zero h
      exact ⟨y, List.mem_cons_of_mem _ hy, hfy⟩
    · exact ⟨x, by simp, hx⟩

theorem ssum_swap (F : Int → Int → Nat) : ∀ A B : List Int,
    ssum (fun i => ssum (fun j => F i j) B) A = ssum (fun j => ssum (fun i => F i j) A) B
  | [], B => by
    simp only [ssum]
    exact (ssum_eq_zero (fun _ _ => rfl)).symm
  | x :: xs, B => by
    simp only [ssum]
    rw [ssum_swap F xs B]
    exact (ssum_add (fun j => F x j) (fun j => ssum (fun i => F i j) xs) B).symm

theorem ssum_one : ∀ A : List Int, ssum (fun _ => 1) A = A.length
  | [] => rfl
  | x :: xs => by simp only [ssum, List.length_cons, ssum_one xs]; omega

theorem ssum_toggle (f : Int → Nat) (p : Int) : ∀ {A : List Int}, Sorted A →
    (p ∈ A → ssum f A = f p + ssum f (toggle p A)) ∧
    (p ∉ A → ssum f (toggle p A) = f p + ssum f A)
  | [], _ => by
    refine ⟨fun h => by simp at h, fun _ => ?_⟩
    show f p + 0 = f p + 0; rfl
  | x :: xs, h => by
    rw [sorted_cons] at h
    have ih := ssum_toggle f p h.2
    rw [toggle_cons]
    by_cases h1 : p < x
    · have hn : p ∉ x :: xs := by
        intro hm; simp at hm
        rcases hm with hm | hm
        · omega
        · have := h.1 p hm; omega
      rw [if_pos h1]
      exact ⟨fun hm => absurd hm hn, fun _ => rfl⟩
    · rw [if_neg h1]
      by_cases h2 : p = x
      · rw [if_pos h2]
        subst h2
        refine ⟨fun _ => rfl, fun hm => absurd (by simp) hm⟩
      · rw [if_neg h2]
        have hiff : p ∈ x :: xs ↔ p ∈ xs := by simp [h2]
        refine ⟨fun hm => ?_, fun hm => ?_⟩
        · have := ih.1 (hiff.1 hm)
          simp only [ssum]; omega
        · have := ih.2 (fun h' => hm (hiff.2 h'))
          simp only [ssum]; omega

theorem E_eq_sumCL (I : Int → Bool) (A : List Int) : E I A = ssum (fun i => CL I A i) A := by
  unfold E CR CL
  exact ssum_swap (fun i j => ind (decide (i < j) && I (j - i))) A A

/-- adding a new lamp p to A' -/
theorem E_toggle (I : Int → Bool) {A' : List Int} {p : Int} (hs : Sorted A') (hp : p ∉ A') :
    E I (toggle p A') = E I A' + CL I (toggle p A') p + CR I (toggle p A') p := by
  have hsum : ∀ f, ssum f (toggle p A') = f p + ssum f A' := fun f => (ssum_toggle f p hs).2 hp
  have h1 : E I (toggle p A') = CR I (toggle p A') p + ssum (fun i => CR I (toggle p A') i) A' := by
    unfold E; exact hsum _
  have h2 : ∀ i, CR I (toggle p A') i = ind (decide (i < p) && I (p - i)) + CR I A' i := by
    intro i; unfold CR; exact hsum _
  have h3 : ssum (fun i => CR I (toggle p A') i) A' = CL I A' p + E I A' := by
    rw [ssum_congr (fun i _ => h2 i)]
    exact ssum_add _ _ A'
  have h4 : CL I (toggle p A') p = CL I A' p := by
    have := hsum (fun j => ind (decide (j < p) && I (p - j)))
    unfold CL; rw [this, ind_false (Int.lt_irrefl p)]; omega
  omega

/-! ### hA, lA, ell -/

theorem hA_nonneg : ∀ A : List Int, 0 ≤ hA A
  | [] => Int.le_refl 0
  | x :: xs => by have := hA_nonneg xs; simp only [hA]; omega

theorem lA_nonpos : ∀ A : List Int, lA A ≤ 0
  | [] => Int.le_refl 0
  | x :: xs => by have := lA_nonpos xs; simp only [lA]; omega

theorem le_hA {y : Int} : ∀ {A : List Int}, y ∈ A → y ≤ hA A
  | [], h => by simp at h
  | x :: xs, h => by
    simp only [hA]
    simp at h
    rcases h with h | h
    · omega
    · have := le_hA h; omega

theorem lA_le {y : Int} : ∀ {A : List Int}, y ∈ A → lA A ≤ y
  | [], h => by simp at h
  | x :: xs, h => by
    simp only [lA]
    simp at h
    rcases h with h | h
    · omega
    · have := lA_le h; omega

theorem hA_cases : ∀ A : List Int, hA A = 0 ∨ hA A ∈ A
  | [] => Or.inl rfl
  | x :: xs => by
    simp only [hA]
    rcases hA_cases xs with h | h
    · by_cases hx : 0 ≤ x
      · exact Or.inr (by have : max x (hA xs) = x := by omega
                         rw [this]; simp)
      · exact Or.inl (by omega)
    · by_cases hx : hA xs ≤ x
      · exact Or.inr (by have : max x (hA xs) = x := by omega
                         rw [this]; simp)
      · exact Or.inr (by have : max x (hA xs) = hA xs := by omega
                         rw [this]; exact List.mem_cons_of_mem _ h)

theorem lA_cases : ∀ A : List Int, lA A = 0 ∨ lA A ∈ A
  | [] => Or.inl rfl
  | x :: xs => by
    simp only [lA]
    rcases lA_cases xs with h | h
    · by_cases hx : x ≤ 0
      · exact Or.inr (by have : min x (lA xs) = x := by omega
                         rw [this]; simp)
      · exact Or.inl (by omega)
    · by_cases hx : x ≤ lA xs
      · exact Or.inr (by have : min x (lA xs) = x := by omega
                         rw [this]; simp)
      · exact Or.inr (by have : min x (lA xs) = lA xs := by omega
                         rw [this]; exact List.mem_cons_of_mem _ h)

theorem hA_le {c : Int} (hc : 0 ≤ c) {A : List Int} (h : ∀ y ∈ A, y ≤ c) : hA A ≤ c := by
  rcases hA_cases A with h0 | h0
  · omega
  · exact h _ h0

theorem le_lA {c : Int} (hc : c ≤ 0) {A : List Int} (h : ∀ y ∈ A, c ≤ y) : c ≤ lA A := by
  rcases lA_cases A with h0 | h0
  · omega
  · exact h _ h0

theorem hA_toggle (A : List Int) (p : Int) : max (hA (toggle p A)) p = max (hA A) p := by
  have h1 : hA (toggle p A) ≤ max (hA A) p := by
    apply hA_le (by have := hA_nonneg A; omega)
    intro y hy
    rcases mem_toggle_sub hy with hy | hy
    · omega
    · have := le_hA hy; omega
  have h2 : hA A ≤ max (hA (toggle p A)) p := by
    apply hA_le (by have := hA_nonneg (toggle p A); omega)
    intro y hy
    by_cases hyp : y = p
    · omega
    · have := le_hA ((mem_toggle_of_ne hyp A).2 hy); omega
  omega

theorem lA_toggle (A : List Int) (p : Int) : min (lA (toggle p A)) p = min (lA A) p := by
  have h1 : min (lA A) p ≤ lA (toggle p A) := by
    apply le_lA (by have := lA_nonpos A; omega)
    intro y hy
    rcases mem_toggle_sub hy with hy | hy
    · omega
    · have := lA_le hy; omega
  have h2 : min (lA (toggle p A)) p ≤ lA A := by
    apply le_lA (by have := lA_nonpos (toggle p A); omega)
    intro y hy
    by_cases hyp : y = p
    · omega
    · have := lA_le ((mem_toggle_of_ne hyp A).2 hy); omega
  omega

theorem length_toggle {A : List Int} {p : Int} (hs : Sorted A) :
    (p ∈ A → A.length = (toggle p A).length + 1) ∧ (p ∉ A → (toggle p A).length = A.length + 1) := by
  have h := ssum_toggle (fun _ => 1) p hs
  simp only [ssum_one] at h
  exact ⟨fun hp => by have := h.1 hp; omega, fun hp => by have := h.2 hp; omega⟩

theorem ell_toggle_mem {A : List Int} {p : Int} (hs : Sorted A) (hp : p ∈ A) :
    ell (toggle p A) p + 1 = ell A p := by
  have h1 := (length_toggle hs).1 hp
  have h2 := hA_toggle A p
  have h3 := lA_toggle A p
  unfold ell; omega

theorem ell_toggle_nmem {A : List Int} {p : Int} (hs : Sorted A) (hp : p ∉ A) :
    ell (toggle p A) p = ell A p + 1 := by
  have h1 := (length_toggle hs).2 hp
  have h2 := hA_toggle A p
  have h3 := lA_toggle A p
  unfold ell; omega

theorem ell_ge (A : List Int) (p : Int) : (A.length : Int) + absI p ≤ ell A p := by
  have := hA_nonneg A; have := lA_nonpos A
  unfold ell absI; omega

/-! ## Words -/

def evalR (I : Int → Bool) : List Gen → Elt
  | [] => one
  | x :: u => step I (evalR I u) x

theorem foldl_step (I : Int → Bool) : ∀ (w : List Gen) (u : List Gen),
    w.foldl (step I) (evalR I u) = evalR I (w.reverse ++ u)
  | [], u => rfl
  | x :: w, u => by
    simp only [List.foldl, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact foldl_step I w (x :: u)

theorem eval_eq (I : Int → Bool) (w : List Gen) : eval I w = evalR I w.reverse := by
  have := foldl_step I w []
  simp only [List.append_nil] at this
  exact this

/-- the lamplighter lower bound, as an invariant along any word -/
theorem lower (I : Int → Bool) : ∀ u : List Gen,
    Sorted (evalR I u).lamps ∧ ∃ m M : Int, m ≤ 0 ∧ 0 ≤ M ∧ m ≤ (evalR I u).pos ∧
      (evalR I u).pos ≤ M ∧ (∀ i ∈ (evalR I u).lamps, m ≤ i ∧ i ≤ M) ∧
      ((evalR I u).lamps.length : Int) + 2 * (M - m) - absI (evalR I u).pos ≤ u.length
  | [] => ⟨List.Pairwise.nil, 0, 0, Int.le_refl 0, Int.le_refl 0, Int.le_refl 0, Int.le_refl 0,
      by intro i hi; simp [evalR, one] at hi, by simp only [evalR, one, absI, List.length_nil]; omega⟩
  | x :: u => by
    obtain ⟨hs, m, M, hm, hM, hmp, hpM, hin, hlen⟩ := lower I u
    simp only [evalR, List.length_cons]
    generalize evalR I u = g at hs hmp hpM hin hlen
    cases x with
    | a =>
      refine ⟨sorted_toggle _ hs, m, M, hm, hM, hmp, hpM, ?_, ?_⟩
      · intro i hi
        rcases mem_toggle_sub hi with hi | hi
        · omega
        · exact hin i hi
      · have : (toggle g.pos g.lamps).length ≤ g.lamps.length + 1 := by
          by_cases hp : g.pos ∈ g.lamps
          · have := (length_toggle hs).1 hp; omega
          · have := (length_toggle hs).2 hp; omega
        show ((toggle g.pos g.lamps).length : Int) + 2 * (M - m) - absI g.pos ≤ ((u.length + 1 : Nat) : Int)
        omega
    | t =>
      refine ⟨hs, m, max M (g.pos + 1), hm, by omega, by show m ≤ g.pos + 1; omega,
        by show g.pos + 1 ≤ max M (g.pos + 1); omega, ?_, ?_⟩
      · intro i hi; have := hin i hi; omega
      · show (g.lamps.length : Int) + 2 * (max M (g.pos + 1) - m) - absI (g.pos + 1) ≤ ((u.length + 1 : Nat) : Int)
        unfold absI at hlen ⊢; omega
    | ti =>
      refine ⟨hs, min m (g.pos - 1), M, by omega, hM, by show min m (g.pos - 1) ≤ g.pos - 1; omega,
        by show g.pos - 1 ≤ M; omega, ?_, ?_⟩
      · intro i hi; have := hin i hi; omega
      · show (g.lamps.length : Int) + 2 * (M - min m (g.pos - 1)) - absI (g.pos - 1) ≤ ((u.length + 1 : Nat) : Int)
        unfold absI at hlen ⊢; omega
    | z =>
      refine ⟨hs, m, M, hm, hM, hmp, hpM, hin, ?_⟩
      show (g.lamps.length : Int) + 2 * (M - m) - absI g.pos ≤ ((u.length + 1 : Nat) : Int)
      omega

theorem ell_le_length (I : Int → Bool) (u : List Gen) :
    ell (evalR I u).lamps (evalR I u).pos ≤ u.length := by
  obtain ⟨_, m, M, hm, hM, hmp, hpM, hin, hlen⟩ := lower I u
  have h1 : hA (evalR I u).lamps ≤ M := hA_le hM (fun y hy => (hin y hy).2)
  have h2 : m ≤ lA (evalR I u).lamps := le_lA hm (fun y hy => (hin y hy).1)
  unfold ell; omega

theorem ell_step (I : Int → Bool) {g : Elt} (hs : Sorted g.lamps) (x : Gen) :
    ell (step I g x).lamps (step I g x).pos ≤ ell g.lamps g.pos + 1 := by
  have h0 := hA_nonneg g.lamps
  have h1 := lA_nonpos g.lamps
  cases x with
  | a =>
    show ell (toggle g.pos g.lamps) g.pos ≤ ell g.lamps g.pos + 1
    by_cases hp : g.pos ∈ g.lamps
    · have := ell_toggle_mem hs hp; omega
    · have := ell_toggle_nmem hs hp; omega
  | t => show ell g.lamps (g.pos + 1) ≤ ell g.lamps g.pos + 1; unfold ell absI; omega
  | ti => show ell g.lamps (g.pos - 1) ≤ ell g.lamps g.pos + 1; unfold ell absI; omega
  | z => show ell g.lamps g.pos ≤ ell g.lamps g.pos + 1; omega

theorem step_bit (I : Int → Bool) (A : List Int) (p : Int) (b : Bool) (x : Gen) :
    step I ⟨A, p, b⟩ x = ⟨(step I ⟨A, p, false⟩ x).lamps, (step I ⟨A, p, false⟩ x).pos,
      xor b (step I ⟨A, p, false⟩ x).bit⟩ := by
  cases x <;> cases b <;> simp [step]

/-! ## Local analysis of geodesic predecessors -/

/-- last letter `t`, coming from position q -/
theorem back_t (I : Int → Bool) {A : List Int} {q : Int}
    (hg : ell A (q + 1) = ell A q + 1) (hR : Rigid I A (q + 1)) :
    Rigid I A q ∧ beta I A q = beta I A (q + 1) := by
  have h0 := hA_nonneg A; have h1 := lA_nonpos A
  obtain ⟨r1, r2, r3⟩ := hR
  by_cases hq : 0 ≤ q
  · have hh : hA A ≤ q := by unfold ell absI at hg; omega
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro i hi hle; exact r1 i hi (by omega)
    · intro i hi hle
      have hi' : i ≤ hA A := le_hA hi
      have hz : CR I A i = 0 := ssum_eq_zero (fun j hj => by
        have := le_hA hj; exact ind_false (by omega) _)
      omega
    · intro _
      rw [E_eq_sumCL]
      exact ssum_even (fun i hi => r1 i hi (by have := le_hA hi; omega))
    · simp [beta, show ¬ q < 0 by omega, show ¬ q + 1 < 0 by omega]
  · refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro i hi hle; exact r1 i hi (by omega)
    · intro i hi hle; exact r2 i hi (by omega)
    · intro h; omega
    · by_cases hq1 : q + 1 = 0
      · have := par_even (r3 hq1)
        simp [beta, show q < 0 by omega, show ¬ q + 1 < 0 by omega, this]
      · simp [beta, show q < 0 by omega, show q + 1 < 0 by omega]

/-- last letter `t⁻¹`, coming from position q -/
theorem back_ti (I : Int → Bool) {A : List Int} {q : Int}
    (hg : ell A (q - 1) = ell A q + 1) (hR : Rigid I A (q - 1)) :
    Rigid I A q ∧ beta I A q = beta I A (q - 1) := by
  have h0 := hA_nonneg A; have h1 := lA_nonpos A
  obtain ⟨r1, r2, r3⟩ := hR
  by_cases hq : 0 < q
  · refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro i hi hle; exact r1 i hi (by omega)
    · intro i hi hle; exact r2 i hi (by omega)
    · intro h; omega
    · simp [beta, show ¬ q < 0 by omega, show ¬ q - 1 < 0 by omega]
  · have hl : q ≤ lA A := by unfold ell absI at hg; omega
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro i hi hle
      have hi' : lA A ≤ i := lA_le hi
      have hz : CL I A i = 0 := ssum_eq_zero (fun j hj => by
        have := lA_le hj; exact ind_false (by omega) _)
      omega
    · intro i hi hle; exact r2 i hi (by omega)
    · intro _
      exact ssum_even (fun i hi => r2 i hi (by have := lA_le hi; omega))
    · by_cases hq0 : q = 0
      · have hE : E I A % 2 = 0 :=
          ssum_even (fun i hi => r2 i hi (by have := lA_le hi; omega))
        have := par_even hE
        simp [beta, show ¬ q < 0 by omega, show q - 1 < 0 by omega, this]
      · simp [beta, show q < 0 by omega, show q - 1 < 0 by omega]

/-- last letter `a` at position p, which must switch lamp p on -/
theorem back_a (I : Int → Bool) {A' : List Int} {p : Int} (hs : Sorted A')
    (hg : ell (toggle p A') p = ell A' p + 1) (hR : Rigid I (toggle p A') p) :
    Rigid I A' p ∧ xor (beta I A' p) (par (CR I A' p)) = beta I (toggle p A') p := by
  have hp : p ∉ A' := by
    intro hp; have := ell_toggle_mem hs hp; omega
  have hsum : ∀ f, ssum f (toggle p A') = f p + ssum f A' := fun f => (ssum_toggle f p hs).2 hp
  have hCL : ∀ i, CL I (toggle p A') i = ind (decide (p < i) && I (i - p)) + CL I A' i := by
    intro i; unfold CL; exact hsum _
  have hCR : ∀ i, CR I (toggle p A') i = ind (decide (i < p) && I (p - i)) + CR I A' i := by
    intro i; unfold CR; exact hsum _
  have hmem : ∀ i, i ∈ A' → i ∈ toggle p A' := fun i hi =>
    (mem_toggle_of_ne (p := p) (y := i) (fun h => hp (h ▸ hi)) A').2 hi
  have hpm : p ∈ toggle p A' := (mem_toggle_self hs).2 hp
  have hE := E_toggle I hs hp
  have hCRp : CR I (toggle p A') p = CR I A' p := by
    rw [hCR p, ind_false (Int.lt_irrefl p)]; omega
  obtain ⟨r1, r2, r3⟩ := hR
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i hi hle
    have := r1 i (hmem i hi) hle
    rw [hCL i, ind_false (show ¬ p < i by omega)] at this; omega
  · intro i hi hle
    have := r2 i (hmem i hi) hle
    rw [hCR i, ind_false (show ¬ i < p by omega)] at this; omega
  · intro h0
    have e1 := r1 p hpm (by omega)
    have e2 := r2 p hpm (by omega)
    have e3 := r3 h0
    omega
  · by_cases hneg : p < 0
    · have e1 := r1 p hpm (by omega)
      simp only [beta, if_pos hneg]
      rw [← par_add]
      apply par_congr
      omega
    · have e2 := r2 p hpm (by omega)
      simp only [beta, if_neg hneg]
      rw [par_even (by omega : CR I A' p % 2 = 0)]
      rfl

theorem back (I : Int → Bool) {A' : List Int} {p' : Int} (hs : Sorted A') (x : Gen) (b' : Bool)
    (hg : ell (step I ⟨A', p', b'⟩ x).lamps (step I ⟨A', p', b'⟩ x).pos = ell A' p' + 1)
    (hR : Rigid I (step I ⟨A', p', b'⟩ x).lamps (step I ⟨A', p', b'⟩ x).pos) :
    Rigid I A' p' ∧ (b' = beta I A' p' →
      (step I ⟨A', p', b'⟩ x).bit = beta I (step I ⟨A', p', b'⟩ x).lamps (step I ⟨A', p', b'⟩ x).pos) := by
  cases x with
  | a =>
    have := back_a I hs hg hR
    exact ⟨this.1, fun h => by show xor b' (par (CR I A' p')) = _; rw [h]; exact this.2⟩
  | t =>
    have := back_t I hg hR
    exact ⟨this.1, fun h => h.trans this.2⟩
  | ti =>
    have := back_ti I hg hR
    exact ⟨this.1, fun h => h.trans this.2⟩
  | z =>
    have : ell A' p' = ell A' p' + 1 := hg
    omega

/-! ## Geodesic predecessors -/

/-- (A',p') followed by the letter x gives (A,p) (up to the bit), one step longer -/
def IsPred (I : Int → Bool) (A : List Int) (p : Int) (A' : List Int) (p' : Int) (x : Gen) : Prop :=
  Sorted A' ∧ (step I ⟨A', p', false⟩ x).lamps = A ∧ (step I ⟨A', p', false⟩ x).pos = p ∧
    ell A' p' + 1 = ell A p

theorem pred_a (I : Int → Bool) {A : List Int} {p : Int} (hs : Sorted A) (hp : p ∈ A) :
    IsPred I A p (toggle p A) p .a :=
  ⟨sorted_toggle p hs, toggle_toggle p hs, rfl, ell_toggle_mem hs hp⟩

theorem pred_t_pos (I : Int → Bool) {A : List Int} {p : Int} (hs : Sorted A)
    (h1 : 0 < p) (h2 : hA A < p) : IsPred I A p A (p - 1) .t := by
  have := hA_nonneg A; have := lA_nonpos A
  refine ⟨hs, rfl, by show p - 1 + 1 = p; omega, ?_⟩
  unfold ell absI; omega

theorem pred_t_neg (I : Int → Bool) {A : List Int} {p : Int} (hs : Sorted A)
    (h1 : p ≤ 0) (h2 : lA A < p) : IsPred I A p A (p - 1) .t := by
  have := hA_nonneg A; have := lA_nonpos A
  refine ⟨hs, rfl, by show p - 1 + 1 = p; omega, ?_⟩
  unfold ell absI; omega

theorem pred_ti_pos (I : Int → Bool) {A : List Int} {p : Int} (hs : Sorted A)
    (h1 : 0 ≤ p) (h2 : p < hA A) : IsPred I A p A (p + 1) .ti := by
  have := hA_nonneg A; have := lA_nonpos A
  refine ⟨hs, rfl, by show p + 1 - 1 = p; omega, ?_⟩
  unfold ell absI; omega

theorem pred_ti_neg (I : Int → Bool) {A : List Int} {p : Int} (hs : Sorted A)
    (h1 : p < 0) (h2 : p < lA A) : IsPred I A p A (p + 1) .ti := by
  have := hA_nonneg A; have := lA_nonpos A
  refine ⟨hs, rfl, by show p + 1 - 1 = p; omega, ?_⟩
  unfold ell absI; omega

theorem hA_pos_of_mem {A : List Int} {y : Int} (hy : y ∈ A) (h : 0 < y) : 0 < hA A := by
  have := le_hA hy; omega

theorem lA_neg_of_mem {A : List Int} {y : Int} (hy : y ∈ A) (h : y < 0) : lA A < 0 := by
  have := lA_le hy; omega

theorem exists_pred (I : Int → Bool) {A : List Int} {p : Int} (hs : Sorted A)
    (hne : ¬ (A = [] ∧ p = 0)) : ∃ A' p' x, IsPred I A p A' p' x := by
  have h0 := hA_nonneg A; have h1 := lA_nonpos A
  by_cases hp : p ∈ A
  · exact ⟨_, _, _, pred_a I hs hp⟩
  by_cases hpos : 0 < p
  · by_cases hh : p < hA A
    · exact ⟨_, _, _, pred_ti_pos I hs (by omega) hh⟩
    · have : hA A < p := by
        rcases hA_cases A with h | h
        · omega
        · have : hA A ≠ p := fun e => hp (e ▸ h)
          omega
      exact ⟨_, _, _, pred_t_pos I hs hpos this⟩
  by_cases hneg : p < 0
  · by_cases hl : lA A < p
    · exact ⟨_, _, _, pred_t_neg I hs (by omega) hl⟩
    · have : p < lA A := by
        rcases lA_cases A with h | h
        · omega
        · have : lA A ≠ p := fun e => hp (e ▸ h)
          omega
      exact ⟨_, _, _, pred_ti_neg I hs hneg this⟩
  have hp0 : p = 0 := by omega
  subst hp0
  cases A with
  | nil => exact absurd ⟨rfl, rfl⟩ hne
  | cons y ys =>
    have hy : y ∈ y :: ys := by simp
    have hy0 : y ≠ 0 := fun e => hp (e ▸ hy)
    by_cases hy1 : 0 < y
    · exact ⟨_, _, _, pred_ti_pos I hs (Int.le_refl 0) (hA_pos_of_mem hy hy1)⟩
    · exact ⟨_, _, _, pred_t_neg I hs (Int.le_refl 0) (lA_neg_of_mem hy (by omega))⟩

/-- facts about removing a lamp p ∈ A -/
theorem rm_facts (I : Int → Bool) {A : List Int} {p : Int} (hs : Sorted A) (hp : p ∈ A) :
    (∀ i, CL I A i = ind (decide (p < i) && I (i - p)) + CL I (toggle p A) i) ∧
    (∀ i, CR I A i = ind (decide (i < p) && I (p - i)) + CR I (toggle p A) i) ∧
    (∀ i, i ∈ A → i ≠ p → i ∈ toggle p A) ∧
    CR I (toggle p A) p = CR I A p ∧
    E I A = E I (toggle p A) + CL I A p + CR I A p := by
  have hsum : ∀ f, ssum f A = f p + ssum f (toggle p A) := fun f => (ssum_toggle f p hs).1 hp
  have hCR : ∀ i, CR I A i = ind (decide (i < p) && I (p - i)) + CR I (toggle p A) i := by
    intro i; unfold CR; exact hsum _
  refine ⟨?_, hCR, ?_, ?_, ?_⟩
  · intro i; unfold CL; exact hsum _
  · intro i hi hne; exact (mem_toggle_of_ne hne A).2 hi
  · rw [hCR p, ind_false (Int.lt_irrefl p)]; omega
  · have hs' := sorted_toggle p hs
    have hp' : p ∉ toggle p A := fun h => ((mem_toggle_self hs).1 h) hp
    have := E_toggle I hs' hp'
    rw [toggle_toggle p hs] at this
    exact this

theorem a_bit (I : Int → Bool) {A : List Int} {p : Int} (hs : Sorted A) (hp : p ∈ A) (c : Bool) :
    (step I ⟨toggle p A, p, c⟩ .a).bit = xor c (par (CR I A p)) := by
  show xor c (par (CR I (toggle p A) p)) = _
  rw [(rm_facts I hs hp).2.2.2.1]

/-- a non-rigid (A,p) has a non-rigid geodesic predecessor, or two geodesic
    predecessors whose short lifts lead to different bits -/
theorem nonrigid_pred (I : Int → Bool) {A : List Int} {p : Int} (hs : Sorted A)
    (hnr : ¬ Rigid I A p) :
    (∃ A' p' x, IsPred I A p A' p' x ∧ ¬ Rigid I A' p') ∨
    (∃ A1 p1 x1 A2 p2 x2, IsPred I A p A1 p1 x1 ∧ IsPred I A p A2 p2 x2 ∧
      (step I ⟨A1, p1, beta I A1 p1⟩ x1).bit ≠ (step I ⟨A2, p2, beta I A2 p2⟩ x2).bit) := by
  have h0 := hA_nonneg A; have h1 := lA_nonpos A
  by_cases hpos : 0 < p
  · by_cases hh : p < hA A
    · -- predecessor (A, p+1) via t⁻¹
      by_cases hr : Rigid I A (p + 1)
      · -- then the failure is at i = p
        have hpA : p ∈ A ∧ CR I A p % 2 = 1 := by
          apply Classical.byContradiction
          intro hc
          apply hnr
          refine ⟨fun i hi hle => hr.1 i hi (by omega), fun i hi hle => ?_, fun h => by omega⟩
          by_cases hip : i = p
          · subst hip
            have : ¬ CR I A i % 2 = 1 := fun h' => hc ⟨hi, h'⟩
            omega
          · exact hr.2.1 i hi (by omega)
        refine Or.inr ⟨A, p + 1, .ti, toggle p A, p, .a, pred_ti_pos I hs (by omega) hh,
          pred_a I hs hpA.1, ?_⟩
        rw [a_bit I hs hpA.1, par_odd hpA.2]
        simp [step, beta, show ¬ p + 1 < 0 by omega, show ¬ p < 0 by omega]
      · exact Or.inl ⟨_, _, _, pred_ti_pos I hs (by omega) hh, hr⟩
    · by_cases hp : p ∈ A
      · refine Or.inl ⟨_, _, _, pred_a I hs hp, fun hr => hnr ?_⟩
        obtain ⟨f1, _, f3, _, _⟩ := rm_facts I hs hp
        refine ⟨fun i hi hle => ?_, fun i hi hle => ?_, fun h => by omega⟩
        · have := hr.1 i (f3 i hi (by omega)) hle
          rw [f1 i, ind_false (show ¬ p < i by omega)]; omega
        · have hi' := le_hA hi
          have hz : CR I A i = 0 := ssum_eq_zero (fun j hj => by
            have := le_hA hj; exact ind_false (by omega) _)
          omega
      · have hlt : hA A < p := by
          rcases hA_cases A with h | h
          · omega
          · have : hA A ≠ p := fun e => hp (e ▸ h)
            omega
        refine Or.inl ⟨_, _, _, pred_t_pos I hs hpos hlt, fun hr => hnr ?_⟩
        refine ⟨fun i hi hle => hr.1 i hi (by omega), fun i hi hle => ?_, fun h => by omega⟩
        have := le_hA hi; omega
  by_cases hneg : p < 0
  · by_cases hl : lA A < p
    · by_cases hr : Rigid I A (p - 1)
      · have hpA : p ∈ A ∧ CL I A p % 2 = 1 := by
          apply Classical.byContradiction
          intro hc
          apply hnr
          refine ⟨fun i hi hle => ?_, fun i hi hle => hr.2.1 i hi (by omega), fun h => by omega⟩
          by_cases hip : i = p
          · subst hip
            have : ¬ CL I A i % 2 = 1 := fun h' => hc ⟨hi, h'⟩
            omega
          · exact hr.1 i hi (by omega)
        obtain ⟨_, _, _, _, fE⟩ := rm_facts I hs hpA.1
        refine Or.inr ⟨A, p - 1, .t, toggle p A, p, .a, pred_t_neg I hs (by omega) hl,
          pred_a I hs hpA.1, ?_⟩
        rw [a_bit I hs hpA.1]
        show beta I A (p - 1) ≠ xor (beta I (toggle p A) p) (par (CR I A p))
        simp only [beta, if_pos hneg, if_pos (show p - 1 < 0 by omega)]
        rw [← par_add]
        intro h
        have h' : E I A % 2 = (E I (toggle p A) + CR I A p) % 2 := by
          unfold par at h
          have a1 : E I A % 2 = 0 ∨ E I A % 2 = 1 := by omega
          have a2 : (E I (toggle p A) + CR I A p) % 2 = 0 ∨ (E I (toggle p A) + CR I A p) % 2 = 1 := by omega
          rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2 <;> simp [a1, a2] at h <;> omega
        omega
      · exact Or.inl ⟨_, _, _, pred_t_neg I hs (by omega) hl, hr⟩
    · by_cases hp : p ∈ A
      · refine Or.inl ⟨_, _, _, pred_a I hs hp, fun hr => hnr ?_⟩
        obtain ⟨_, f2, f3, _, _⟩ := rm_facts I hs hp
        refine ⟨fun i hi hle => ?_, fun i hi hle => ?_, fun h => by omega⟩
        · have hi' := lA_le hi
          have hz : CL I A i = 0 := ssum_eq_zero (fun j hj => by
            have := lA_le hj; exact ind_false (by omega) _)
          omega
        · have := hr.2.1 i (f3 i hi (by omega)) hle
          rw [f2 i, ind_false (show ¬ i < p by omega)]; omega
      · have hlt : p < lA A := by
          rcases lA_cases A with h | h
          · omega
          · have : lA A ≠ p := fun e => hp (e ▸ h)
            omega
        refine Or.inl ⟨_, _, _, pred_ti_neg I hs hneg hlt, fun hr => hnr ?_⟩
        refine ⟨fun i hi hle => ?_, fun i hi hle => hr.2.1 i hi (by omega), fun h => by omega⟩
        have := lA_le hi; omega
  -- p = 0
  have hp0 : p = 0 := by omega
  subst hp0
  by_cases h0A : (0 : Int) ∈ A
  · obtain ⟨f1, f2, f3, _, fE⟩ := rm_facts I hs h0A
    by_cases hc : CR I A 0 % 2 = 1
    · have : CR I A 0 ≠ 0 := by omega
      obtain ⟨j, hj, hj'⟩ := exists_of_ssum_ne_zero this
      have hj0 : 0 < j := by
        apply Classical.byContradiction; intro hn
        exact hj' (ind_false (by omega) _)
      refine Or.inr ⟨A, 0 + 1, .ti, toggle 0 A, 0, .a,
        pred_ti_pos I hs (Int.le_refl 0) (hA_pos_of_mem hj hj0), pred_a I hs h0A, ?_⟩
      rw [a_bit I hs h0A, par_odd hc]
      simp [step, beta]
    · by_cases hr' : Rigid I (toggle 0 A) 0
      · have hcl : CL I A 0 % 2 = 1 := by
          apply Classical.byContradiction; intro hn
          apply hnr
          refine ⟨fun i hi hle => ?_, fun i hi hle => ?_, fun _ => ?_⟩
          · by_cases hi0 : i = 0
            · subst hi0; omega
            · have := hr'.1 i (f3 i hi hi0) hle
              rw [f1 i, ind_false (show ¬ (0:Int) < i by omega)]; omega
          · by_cases hi0 : i = 0
            · subst hi0; omega
            · have := hr'.2.1 i (f3 i hi hi0) hle
              rw [f2 i, ind_false (show ¬ i < (0:Int) by omega)]; omega
          · have := hr'.2.2 rfl; omega
        have : CL I A 0 ≠ 0 := by omega
        obtain ⟨j, hj, hj'⟩ := exists_of_ssum_ne_zero this
        have hj0 : j < 0 := by
          apply Classical.byContradiction; intro hn
          exact hj' (ind_false (by omega) _)
        refine Or.inr ⟨A, 0 - 1, .t, toggle 0 A, 0, .a,
          pred_t_neg I hs (Int.le_refl 0) (lA_neg_of_mem hj hj0), pred_a I hs h0A, ?_⟩
        rw [a_bit I hs h0A, par_even (by omega : CR I A 0 % 2 = 0)]
        have hE : E I A % 2 = 1 := by have := hr'.2.2 rfl; omega
        simp [step, beta, par_odd hE]
      · exact Or.inl ⟨_, _, _, pred_a I hs h0A, hr'⟩
  · -- 0 ∉ A
    by_cases hposA : 0 < hA A
    · by_cases hnegA : lA A < 0
      · by_cases hr : Rigid I A (0 + 1)
        · have hE : E I A % 2 = 1 := by
            apply Classical.byContradiction; intro hn
            apply hnr
            refine ⟨fun i hi hle => hr.1 i hi (by omega), fun i hi hle => ?_, fun _ => by omega⟩
            have : i ≠ 0 := fun e => h0A (e ▸ hi)
            exact hr.2.1 i hi (by omega)
          refine Or.inr ⟨A, 0 + 1, .ti, A, 0 - 1, .t, pred_ti_pos I hs (Int.le_refl 0) hposA,
            pred_t_neg I hs (Int.le_refl 0) hnegA, ?_⟩
          simp [step, beta, par_odd hE]
        · exact Or.inl ⟨_, _, _, pred_ti_pos I hs (Int.le_refl 0) hposA, hr⟩
      · refine Or.inl ⟨_, _, _, pred_ti_pos I hs (Int.le_refl 0) hposA, fun hr => hnr ?_⟩
        have hall : ∀ i ∈ A, 0 < i := by
          intro i hi
          have := lA_le hi
          have : i ≠ 0 := fun e => h0A (e ▸ hi)
          omega
        have r2 : ∀ i ∈ A, max 0 0 ≤ i → CR I A i % 2 = 0 :=
          fun i hi _ => hr.2.1 i hi (by have := hall i hi; omega)
        refine ⟨fun i hi hle => by have := hall i hi; omega, r2, fun _ => ?_⟩
        exact ssum_even (fun i hi => r2 i hi (by have := hall i hi; omega))
    · by_cases hnegA : lA A < 0
      · refine Or.inl ⟨_, _, _, pred_t_neg I hs (Int.le_refl 0) hnegA, fun hr => hnr ?_⟩
        have hall : ∀ i ∈ A, i < 0 := by
          intro i hi
          have := le_hA hi
          have : i ≠ 0 := fun e => h0A (e ▸ hi)
          omega
        have r1 : ∀ i ∈ A, i ≤ min 0 0 → CL I A i % 2 = 0 :=
          fun i hi _ => hr.1 i hi (by have := hall i hi; omega)
        refine ⟨r1, fun i hi hle => by have := hall i hi; omega, fun _ => ?_⟩
        rw [E_eq_sumCL]
        exact ssum_even (fun i hi => r1 i hi (by have := hall i hi; omega))
      · exfalso
        apply hnr
        have hemp : ∀ i ∈ A, False := by
          intro i hi
          have := le_hA hi; have := lA_le hi
          have : i ≠ 0 := fun e => h0A (e ▸ hi)
          omega
        exact ⟨fun i hi _ => (hemp i hi).elim, fun i hi _ => (hemp i hi).elim,
          fun _ => by
            have : A = [] := by
              cases A with
              | nil => rfl
              | cons y ys => exact (hemp y (by simp)).elim
            subst this; rfl⟩

/-! ## The realised bits of geodesic words -/

/-- some word of length exactly l(A,p) represents (A,p,b) -/
def Real (I : Int → Bool) (A : List Int) (p : Int) (b : Bool) : Prop :=
  ∃ u : List Gen, (u.length : Int) = ell A p ∧ evalR I u = ⟨A, p, b⟩

theorem step_pred (I : Int → Bool) {A A' : List Int} {p p' : Int} {x : Gen}
    (h : IsPred I A p A' p' x) (c : Bool) :
    step I ⟨A', p', c⟩ x = ⟨A, p, (step I ⟨A', p', c⟩ x).bit⟩ := by
  obtain ⟨_, hl, hp, _⟩ := h
  have := step_bit I A' p' c x
  rw [this]; simp only [hl, hp]

theorem real_of_pred (I : Int → Bool) {A A' : List Int} {p p' : Int} {x : Gen}
    (h : IsPred I A p A' p' x) {c : Bool} (hc : Real I A' p' c) :
    Real I A p (step I ⟨A', p', c⟩ x).bit := by
  obtain ⟨u, hu, he⟩ := hc
  refine ⟨x :: u, ?_, ?_⟩
  · have := h.2.2.2
    simp only [List.length_cons]; omega
  · show step I (evalR I u) x = _
    rw [he, step_pred I h c]

theorem real_iff (I : Int → Bool) : ∀ n : Nat, ∀ (A : List Int) (p : Int), Sorted A →
    ell A p = n → ∀ b, (Real I A p b ↔ (b = beta I A p ∨ ¬ Rigid I A p)) := by
  intro n
  induction n with
  | zero =>
    intro A p hs hl b
    have hge := ell_ge A p
    have hlen : A.length = 0 := by unfold absI at hge; omega
    have hA0 : A = [] := List.eq_nil_of_length_eq_zero hlen
    have hp0 : p = 0 := by unfold absI at hge; omega
    subst hA0; subst hp0
    have hb : beta I [] 0 = false := rfl
    constructor
    · rintro ⟨u, hu, he⟩
      cases u with
      | nil =>
        left
        have : (⟨[], 0, false⟩ : Elt) = ⟨[], 0, b⟩ := he
        cases this; rfl
      | cons x u => simp only [List.length_cons] at hu; omega
    · intro h
      have hR : Rigid I [] 0 := ⟨fun i hi => by simp at hi, fun i hi => by simp at hi, fun _ => rfl⟩
      rcases h with h | h
      · subst h; exact ⟨[], by simp [hl], rfl⟩
      · exact absurd hR h
  | succ n ih =>
    intro A p hs hl b
    constructor
    · rintro ⟨u, hu, he⟩
      cases u with
      | nil => simp only [List.length_nil] at hu; omega
      | cons x u =>
        have hsg := (lower I u).1
        have hle := ell_le_length I u
        have hst := ell_step I hsg x
        have he' : step I (evalR I u) x = ⟨A, p, b⟩ := he
        rw [he'] at hst
        simp only [List.length_cons] at hu
        generalize hg : evalR I u = g at hsg hle hst he'
        obtain ⟨A', p', b'⟩ := g
        have hl' : ell A' p' = (n : Int) := by
          simp only at hle hst; omega
        have hreal : Real I A' p' b' := ⟨u, by simp only at hle; omega, hg⟩
        have hih := (ih A' p' hsg hl' b').1 hreal
        by_cases hR : Rigid I A p
        · left
          have hgeo : ell (step I ⟨A', p', b'⟩ x).lamps (step I ⟨A', p', b'⟩ x).pos = ell A' p' + 1 := by
            rw [he']; simp only; omega
          have hR' : Rigid I (step I ⟨A', p', b'⟩ x).lamps (step I ⟨A', p', b'⟩ x).pos := by
            rw [he']; exact hR
          have hb := back I hsg x b' hgeo hR'
          have hb' : b' = beta I A' p' := by
            rcases hih with h | h
            · exact h
            · exact absurd hb.1 h
          have := hb.2 hb'
          rw [he'] at this
          exact this
        · exact Or.inr hR
    · intro h
      by_cases hR : Rigid I A p
      · have hbeta : b = beta I A p := by
          rcases h with h | h
          · exact h
          · exact absurd hR h
        have hne : ¬ (A = [] ∧ p = 0) := by
          rintro ⟨h1, h2⟩; subst h1; subst h2
          have : ell [] 0 = 0 := rfl
          omega
        obtain ⟨A', p', x, hP⟩ := exists_pred I hs hne
        have hl' : ell A' p' = (n : Int) := by have := hP.2.2.2; omega
        have hr' := (ih A' p' hP.1 hl' (beta I A' p')).2 (Or.inl rfl)
        have hreal := real_of_pred I hP hr'
        have hsp := step_pred I hP (beta I A' p')
        have hgeo : ell (step I ⟨A', p', beta I A' p'⟩ x).lamps (step I ⟨A', p', beta I A' p'⟩ x).pos
            = ell A' p' + 1 := by rw [hsp]; simp only; have := hP.2.2.2; omega
        have hR' : Rigid I (step I ⟨A', p', beta I A' p'⟩ x).lamps
            (step I ⟨A', p', beta I A' p'⟩ x).pos := by rw [hsp]; exact hR
        have hbit := (back I hP.1 x _ hgeo hR').2 rfl
        rw [hsp] at hbit
        simp only at hbit
        rw [hbit] at hreal
        rw [hbeta]; exact hreal
      · rcases nonrigid_pred I hs hR with ⟨A', p', x, hP, hnr⟩ | ⟨A1, p1, x1, A2, p2, x2, hP1, hP2, hdiff⟩
        · have hl' : ell A' p' = (n : Int) := by have := hP.2.2.2; omega
          let d := (step I ⟨A', p', false⟩ x).bit
          have hr' := (ih A' p' hP.1 hl' (xor b d)).2 (Or.inr hnr)
          have hreal := real_of_pred I hP hr'
          have hbit : (step I ⟨A', p', xor b d⟩ x).bit = b := by
            rw [step_bit]; show xor (xor b d) d = b
            cases b <;> cases d <;> rfl
          rw [hbit] at hreal; exact hreal
        · have hl1 : ell A1 p1 = (n : Int) := by have := hP1.2.2.2; omega
          have hl2 : ell A2 p2 = (n : Int) := by have := hP2.2.2.2; omega
          have r1 := real_of_pred I hP1 ((ih A1 p1 hP1.1 hl1 _).2 (Or.inl rfl))
          have r2 := real_of_pred I hP2 ((ih A2 p2 hP2.1 hl2 _).2 (Or.inl rfl))
          revert hdiff r1 r2
          generalize (step I ⟨A1, p1, beta I A1 p1⟩ x1).bit = c1
          generalize (step I ⟨A2, p2, beta I A2 p2⟩ x2).bit = c2
          intro hdiff r1 r2
          cases b <;> cases c1 <;> cases c2 <;> first | exact r1 | exact r2 | exact absurd rfl hdiff

/-! ## Theorem A -/

theorem ell_nonneg (A : List Int) (p : Int) : 0 ≤ ell A p := by
  have := ell_ge A p; unfold absI at this; omega

theorem eval_lower (I : Int → Bool) {A : List Int} {p : Int} {b : Bool} (w : List Gen)
    (hw : eval I w = ⟨A, p, b⟩) : ell A p ≤ w.length := by
  rw [eval_eq] at hw
  have := ell_le_length I w.reverse
  rw [hw, List.length_reverse] at this
  exact this

theorem real_word (I : Int → Bool) {A : List Int} {p : Int} {b : Bool} (h : Real I A p b) :
    ∃ w : List Gen, (w.length : Int) = ell A p ∧ eval I w = ⟨A, p, b⟩ := by
  obtain ⟨u, hu, he⟩ := h
  refine ⟨u.reverse, by rw [List.length_reverse]; exact hu, ?_⟩
  rw [eval_eq, List.reverse_reverse]; exact he

theorem word_real (I : Int → Bool) {A : List Int} {p : Int} {b : Bool} (w : List Gen)
    (hl : (w.length : Int) = ell A p) (hw : eval I w = ⟨A, p, b⟩) : Real I A p b := by
  refine ⟨w.reverse, by rw [List.length_reverse]; exact hl, ?_⟩
  rw [← eval_eq]; exact hw

/-- **Theorem A** (q35.tex), explicit form.  For a finite A ⊂ Z (strictly increasing list),
    p ∈ Z, with l = l(A,p):
    * if (A,p) is rigid, the lift with bit `beta` has word length l and the other lift l+1;
    * if (A,p) is not rigid, both lifts have word length l. -/
theorem theoremA (I : Int → Bool) (A : List Int) (p : Int) (hs : Sorted A) :
    (Rigid I A p →
      IsWordLength I ⟨A, p, beta I A p⟩ (ell A p).toNat ∧
      IsWordLength I ⟨A, p, !beta I A p⟩ ((ell A p).toNat + 1)) ∧
    (¬ Rigid I A p → ∀ ε : Bool, IsWordLength I ⟨A, p, ε⟩ (ell A p).toNat) := by
  have hnn := ell_nonneg A p
  have hn : ell A p = (((ell A p).toNat : Nat) : Int) := by omega
  have key := real_iff I (ell A p).toNat A p hs hn
  constructor
  · intro hR
    have r0 := (key (beta I A p)).2 (Or.inl rfl)
    obtain ⟨w, hwl, hwe⟩ := real_word I r0
    refine ⟨⟨⟨w, by omega, hwe⟩, fun w' hw' => ?_⟩, ⟨⟨w ++ [.z], ?_, ?_⟩, fun w' hw' => ?_⟩⟩
    · have := eval_lower I w' hw'; omega
    · simp only [List.length_append, List.length_singleton]; omega
    · show List.foldl (step I) one (w ++ [Gen.z]) = _
      rw [List.foldl_append]
      show step I (eval I w) Gen.z = _
      rw [hwe]; rfl
    · have h1 := eval_lower I w' hw'
      apply Classical.byContradiction
      intro hlt
      have heq : (w'.length : Int) = ell A p := by omega
      have := (key (!beta I A p)).1 (word_real I w' heq hw')
      rcases this with h | h
      · cases hb : beta I A p <;> rw [hb] at h <;> exact absurd h (by decide)
      · exact h hR
  · intro hnR ε
    have r := (key ε).2 (Or.inr hnR)
    obtain ⟨w, hwl, hwe⟩ := real_word I r
    exact ⟨⟨w, by omega, hwe⟩, fun w' hw' => by have := eval_lower I w' hw'; omega⟩

/-- **Theorem A**, as stated in q35.tex: the two lifts (A,p,0), (A,p,1) have lengths
    {l, l+1} if (A,p) is rigid and {l, l} otherwise. -/
theorem theoremA_paper (I : Int → Bool) (A : List Int) (p : Int) (hs : Sorted A) :
    (Rigid I A p → ∃ ε : Bool, IsWordLength I ⟨A, p, ε⟩ (ell A p).toNat ∧
        IsWordLength I ⟨A, p, !ε⟩ ((ell A p).toNat + 1)) ∧
    (¬ Rigid I A p → IsWordLength I ⟨A, p, false⟩ (ell A p).toNat ∧
        IsWordLength I ⟨A, p, true⟩ (ell A p).toNat) := by
  have h := theoremA I A p hs
  exact ⟨fun hR => ⟨_, h.1 hR⟩, fun hnR => ⟨h.2 hnR false, h.2 hnR true⟩⟩

/-- word length is unique (sanity: `IsWordLength` is a function of g) -/
theorem isWordLength_unique (I : Int → Bool) {g : Elt} {m n : Nat}
    (hm : IsWordLength I g m) (hn : IsWordLength I g n) : m = n := by
  obtain ⟨⟨w1, h1, e1⟩, l1⟩ := hm
  obtain ⟨⟨w2, h2, e2⟩, l2⟩ := hn
  have := l1 w2 e2; have := l2 w1 e1; omega

/-! ## The defining relations of G_I hold in the model

`act g w` = g · w.  For sorted lamp sets the generators satisfy
a² = z² = [a,z] = [t,z] = 1, t t⁻¹ = t⁻¹ t = 1, and [a, t^h a t^-h] = z^{χ(h)}:
for h > 0 the bit flips by I h, for h = -k < 0 it flips by I k (= χ(h) when I = -I).
So the generators act on `Elt` through G_I.  (That this action is free on the orbit
of `one`, i.e. that normal forms are unique, is Bodart's Prop. 1.1 and is not
re-proved here; Theorem A is a statement about the model.) -/

def act (I : Int → Bool) (g : Elt) (w : List Gen) : Elt := w.foldl (step I) g

theorem act_append (I : Int → Bool) (g : Elt) (w1 w2 : List Gen) :
    act I g (w1 ++ w2) = act I (act I g w1) w2 := List.foldl_append _ _ _ _

theorem act_one (I : Int → Bool) (g : Elt) (x : Gen) : act I g [x] = step I g x := rfl

theorem act_tpow (I : Int → Bool) : ∀ (h : Nat) (g : Elt),
    act I g (List.replicate h .t) = ⟨g.lamps, g.pos + h, g.bit⟩
  | 0, g => by simp [act]
  | h + 1, g => by
    rw [List.replicate_succ]
    show act I (step I g .t) (List.replicate h .t) = _
    rw [act_tpow I h]
    simp only [step, Elt.mk.injEq, true_and, and_true]
    omega

theorem act_tipow (I : Int → Bool) : ∀ (h : Nat) (g : Elt),
    act I g (List.replicate h .ti) = ⟨g.lamps, g.pos - h, g.bit⟩
  | 0, g => by simp [act]
  | h + 1, g => by
    rw [List.replicate_succ]
    show act I (step I g .ti) (List.replicate h .ti) = _
    rw [act_tipow I h]
    simp only [step, Elt.mk.injEq, true_and, and_true]
    omega

theorem sorted_ext : ∀ {A B : List Int}, Sorted A → Sorted B → (∀ x, x ∈ A ↔ x ∈ B) → A = B
  | [], [], _, _, _ => rfl
  | [], y :: ys, _, _, h => absurd ((h y).2 (by simp)) (by simp)
  | x :: xs, [], _, _, h => absurd ((h x).1 (by simp)) (by simp)
  | x :: xs, y :: ys, hA, hB, h => by
    rw [sorted_cons] at hA hB
    have h1 := (h x).1 (by simp)
    have h2 := (h y).2 (by simp)
    simp only [List.mem_cons] at h1 h2
    have hxy : x = y := by
      rcases h1 with h1 | h1
      · exact h1
      · rcases h2 with h2 | h2
        · exact h2.symm
        · have := hB.1 x h1; have := hA.1 y h2; omega
    subst hxy
    have : xs = ys := by
      apply sorted_ext hA.2 hB.2
      intro z
      constructor
      · intro hz
        have := (h z).1 (List.mem_cons_of_mem _ hz)
        simp only [List.mem_cons] at this
        rcases this with e | e
        · have := hA.1 z hz; omega
        · exact e
      · intro hz
        have := (h z).2 (List.mem_cons_of_mem _ hz)
        simp only [List.mem_cons] at this
        rcases this with e | e
        · have := hB.1 z hz; omega
        · exact e
    rw [this]

theorem toggle_comm {A : List Int} (hs : Sorted A) (p q : Int) :
    toggle q (toggle p A) = toggle p (toggle q A) := by
  have hp := sorted_toggle p hs
  have hq := sorted_toggle q hs
  apply sorted_ext (sorted_toggle q hp) (sorted_toggle p hq)
  intro z
  by_cases hzp : z = p <;> by_cases hzq : z = q
  · subst hzp; subst hzq; exact Iff.rfl
  · subst hzp
    rw [mem_toggle_of_ne hzq, mem_toggle_self hs, mem_toggle_self hq, mem_toggle_of_ne hzq]
  · subst hzq
    rw [mem_toggle_self hp, mem_toggle_of_ne hzp, mem_toggle_of_ne hzp, mem_toggle_self hs]
  · rw [mem_toggle_of_ne hzq, mem_toggle_of_ne hzp, mem_toggle_of_ne hzp, mem_toggle_of_ne hzq]

theorem CR_toggle_mod (I : Int → Bool) {B : List Int} (hs : Sorted B) (q i : Int) :
    CR I (toggle q B) i % 2 = (CR I B i + ind (decide (i < q) && I (q - i))) % 2 := by
  have h := ssum_toggle (fun j => ind (decide (i < j) && I (j - i))) q hs
  by_cases hq : q ∈ B
  · have := h.1 hq
    simp only at this
    have hle : ind (decide (i < q) && I (q - i)) ≤ 1 := by
      cases (decide (i < q) && I (q - i)) <;> simp [ind]
    unfold CR; omega
  · have := h.2 hq
    simp only at this
    unfold CR; omega

theorem par_ind (c : Bool) : par (ind c) = c := by cases c <;> rfl

theorem rel_aa (I : Int → Bool) {A : List Int} (hs : Sorted A) (p : Int) (b : Bool) :
    act I ⟨A, p, b⟩ [.a, .a] = ⟨A, p, b⟩ := by
  show step I (step I ⟨A, p, b⟩ .a) .a = _
  simp only [step, Elt.mk.injEq, true_and]
  refine ⟨toggle_toggle p hs, ?_⟩
  have := CR_toggle_mod I hs p p
  rw [ind_false (Int.lt_irrefl p), Nat.add_zero] at this
  rw [par_congr this]
  cases b <;> cases par (CR I A p) <;> rfl

theorem rel_tti (I : Int → Bool) (g : Elt) : act I g [.t, .ti] = g := by
  show (⟨g.lamps, g.pos + 1 - 1, g.bit⟩ : Elt) = g
  rw [Int.add_sub_cancel]

theorem rel_tit (I : Int → Bool) (g : Elt) : act I g [.ti, .t] = g := by
  show (⟨g.lamps, g.pos - 1 + 1, g.bit⟩ : Elt) = g
  rw [Int.sub_add_cancel]

theorem rel_zz (I : Int → Bool) (g : Elt) : act I g [.z, .z] = g := by
  show (⟨g.lamps, g.pos, !!g.bit⟩ : Elt) = g
  rw [Bool.not_not]

theorem rel_az (I : Int → Bool) (g : Elt) : act I g [.a, .z] = act I g [.z, .a] := by
  show step I (step I g .a) .z = step I (step I g .z) .a
  simp only [step, Elt.mk.injEq, true_and]
  cases g.bit <;> cases par (CR I g.lamps g.pos) <;> rfl

theorem rel_tz (I : Int → Bool) (g : Elt) : act I g [.t, .z] = act I g [.z, .t] := rfl

/-- [a, t^h a t^-h] = z^{χ(h)} for h > 0 -/
theorem rel_comm_pos (I : Int → Bool) {A : List Int} (hs : Sorted A) (p : Int) (b : Bool)
    (h : Nat) (hh : 0 < h) :
    act I ⟨A, p, b⟩ ([.a] ++ List.replicate h .t ++ [.a] ++ List.replicate h .ti ++
      [.a] ++ List.replicate h .t ++ [.a] ++ List.replicate h .ti) = ⟨A, p, xor b (I h)⟩ := by
  simp only [act_append, act_one, act_tpow, act_tipow, step, Int.add_sub_cancel]
  have hq : p < p + h := by omega
  have s1 := sorted_toggle p hs
  have s2 := sorted_toggle (p + h) s1
  have s3 := sorted_toggle p s2
  simp only [Elt.mk.injEq, true_and]
  constructor
  · rw [toggle_comm s2 p, toggle_toggle (p + h) s1, toggle_toggle p hs]
  · have c2 := CR_toggle_mod I hs p (p + h)
    have c3 := CR_toggle_mod I s1 (p + h) p
    have c3' := CR_toggle_mod I hs p p
    have c4 := CR_toggle_mod I s2 p (p + h)
    have c4' := CR_toggle_mod I s1 (p + h) (p + h)
    rw [ind_false (show ¬ p + h < p by omega)] at c2 c4
    rw [ind_false (Int.lt_irrefl p)] at c3'
    rw [ind_false (Int.lt_irrefl (p + h))] at c4'
    have hI : (decide (p < p + h) && I (p + ↑h - p)) = I h := by
      have : p + (h : Int) - p = h := by omega
      simp [this, hq]
    rw [hI] at c3
    have : xor (xor (xor (xor b (par (CR I A p))) (par (CR I (toggle p A) (p + h))))
        (par (CR I (toggle (p + h) (toggle p A)) p)))
        (par (CR I (toggle p (toggle (p + h) (toggle p A))) (p + h)))
        = xor b (par (CR I A p + CR I (toggle p A) (p + h) + CR I (toggle (p + h) (toggle p A)) p
            + CR I (toggle p (toggle (p + h) (toggle p A))) (p + h))) := by
      simp only [par_add]; cases b <;> simp [Bool.xor_assoc]
    rw [this, ← par_ind (I h)]
    congr 1
    apply par_congr
    omega

/-- [a, t^-k a t^k] = z^{χ(-k)} = z^{I k} for k > 0 (using I = -I) -/
theorem rel_comm_neg (I : Int → Bool) {A : List Int} (hs : Sorted A) (p : Int) (b : Bool)
    (k : Nat) (hk : 0 < k) :
    act I ⟨A, p, b⟩ ([.a] ++ List.replicate k .ti ++ [.a] ++ List.replicate k .t ++
      [.a] ++ List.replicate k .ti ++ [.a] ++ List.replicate k .t) = ⟨A, p, xor b (I k)⟩ := by
  simp only [act_append, act_one, act_tpow, act_tipow, step, Int.sub_add_cancel]
  have hq : p - k < p := by omega
  have s1 := sorted_toggle p hs
  have s2 := sorted_toggle (p - k) s1
  simp only [Elt.mk.injEq, true_and]
  constructor
  · rw [toggle_comm s2 p, toggle_toggle (p - k) s1, toggle_toggle p hs]
  · have c2 := CR_toggle_mod I hs p (p - k)
    have c3 := CR_toggle_mod I s1 (p - k) p
    have c3' := CR_toggle_mod I hs p p
    have c4 := CR_toggle_mod I s2 p (p - k)
    have c4' := CR_toggle_mod I s1 (p - k) (p - k)
    have c4'' := CR_toggle_mod I hs p (p - k)
    rw [ind_false (show ¬ p < p - k by omega)] at c3
    rw [ind_false (Int.lt_irrefl p)] at c3'
    rw [ind_false (Int.lt_irrefl (p - k))] at c4'
    have hI : (decide (p - k < p) && I (p - (p - ↑k))) = I k := by
      have : p - (p - (k : Int)) = k := by omega
      simp [this, hq]
    rw [hI] at c2 c4 c4''
    have : xor (xor (xor (xor b (par (CR I A p))) (par (CR I (toggle p A) (p - k))))
        (par (CR I (toggle (p - k) (toggle p A)) p)))
        (par (CR I (toggle p (toggle (p - k) (toggle p A))) (p - k)))
        = xor b (par (CR I A p + CR I (toggle p A) (p - k) + CR I (toggle (p - k) (toggle p A)) p
            + CR I (toggle p (toggle (p - k) (toggle p A))) (p - k))) := by
      simp only [par_add]; cases b <;> simp [Bool.xor_assoc]
    rw [this, ← par_ind (I k)]
    congr 1
    apply par_congr
    omega

/-! ## Finite-state recognisability of rigid sets (q35.tex, Theorem B step (i))

A finite B ⊂ Z≥0 is encoded by a bit word b_0 b_1 ... b_m (b_i = [i ∈ B]); trailing
zeros are allowed.  B is *rigid* if #{j ∈ B : j > i, j - i ∈ I} is even for all i ∈ B.
For I eventually periodic on the positive integers (I(d+P) = I d for d > K, P ≥ 1),
the deterministic automaton below, with the finite state type
`(Fin (K+P) → Bool) × Bool` (2^(K+P+1) states) and transition `delta` depending only on
I, K, P, reads the word from b_m down to b_0 and accepts exactly the rigid sets.
State component j < K+P stores the parity of #{j' ∈ B already read : I(j' - i + j)},
where i is the next position to be read; the tail j ≥ K is P-periodic in j, which is
why K+P components suffice.  (This differs in bookkeeping from the (u,v) state of the
paper but recognises the same language.)  The converse (Prop. 6) and the rationality
of the growth series are NOT formalised here. -/

def posList : Int → List Bool → List Int
  | _, [] => []
  | k, b :: w => if b then k :: posList (k + 1) w else posList (k + 1) w

/-- the finite set {i : b_i = 1} ⊂ Z≥0 of the word b_0 b_1 ... -/
def toSet (w : List Bool) : List Int := posList 0 w

/-- q35.tex §3: B is rigid if #{j ∈ B : j > i, j - i ∈ I} is even for every i ∈ B -/
def RigidSet (I : Int → Bool) (B : List Int) : Prop := ∀ i ∈ B, CR I B i % 2 = 0

def wsum (f : Nat → Nat) : List Bool → Nat
  | [] => 0
  | b :: w => (if b then f 0 else 0) + wsum (fun m => f (m + 1)) w

abbrev State (K P : Nat) : Type := (Fin (K + P) → Bool) × Bool

def initState (K P : Nat) : State K P := (fun _ => false, true)

def delta (I : Int → Bool) (K P : Nat) (hP : 0 < P) (s : State K P) (b : Bool) : State K P :=
  (fun j => xor (b && I ((j.val : Int) + 1))
      (if h : j.val + 1 < K + P then s.1 ⟨j.val + 1, h⟩ else s.1 ⟨K, by omega⟩),
   s.2 && !(b && s.1 ⟨0, by omega⟩))

/-- run on b_0 ... b_m, reading b_m first -/
def runDFA (I : Int → Bool) (K P : Nat) (hP : 0 < P) (w : List Bool) : State K P :=
  w.foldr (fun b s => delta I K P hP s b) (initState K P)

theorem wsum_congr {f g : Nat → Nat} (h : ∀ m, f m = g m) (w : List Bool) : wsum f w = wsum g w := by
  have : f = g := funext h
  rw [this]

theorem posList_ge : ∀ (w : List Bool) (k : Int), ∀ i ∈ posList k w, k ≤ i
  | [], _, i, hi => by simp [posList] at hi
  | b :: w, k, i, hi => by
    simp only [posList] at hi
    split at hi
    · simp only [List.mem_cons] at hi
      rcases hi with hi | hi
      · omega
      · have := posList_ge w (k + 1) i hi; omega
    · have := posList_ge w (k + 1) i hi; omega

theorem ssum_posList (g : Int → Nat) : ∀ (w : List Bool) (k : Int),
    ssum g (posList k w) = wsum (fun m => g (k + m)) w
  | [], _ => rfl
  | b :: w, k => by
    have ih := ssum_posList g w (k + 1)
    have hc : wsum (fun m => g (k + 1 + (m : Int))) w = wsum (fun m => g (k + ((m + 1 : Nat) : Int))) w :=
      wsum_congr (fun m => by congr 1; omega) w
    have h0 : g (k + ((0 : Nat) : Int)) = g k := by congr 1; omega
    cases b
    · show ssum g (posList (k + 1) w) = 0 + wsum (fun m => g (k + ((m + 1 : Nat) : Int))) w
      rw [ih, hc]; omega
    · show g k + ssum g (posList (k + 1) w) = g (k + ((0 : Nat) : Int)) + wsum (fun m => g (k + ((m + 1 : Nat) : Int))) w
      rw [ih, hc, h0]

/-- the parity vector stored by the automaton -/
def Sf (I : Int → Bool) (w : List Bool) (j : Nat) : Bool :=
  par (wsum (fun m => ind (I ((m : Int) + 1 + j))) w)

theorem Sf_cons (I : Int → Bool) (b : Bool) (w : List Bool) (j : Nat) :
    Sf I (b :: w) j = xor (b && I ((j : Int) + 1)) (Sf I w (j + 1)) := by
  unfold Sf
  have hc : wsum (fun m => ind (I (((m + 1 : Nat) : Int) + 1 + j))) w
      = wsum (fun m => ind (I ((m : Int) + 1 + ((j + 1 : Nat) : Int)))) w :=
    wsum_congr (fun m => by congr 2; omega) w
  have h0 : I (((0 : Nat) : Int) + 1 + j) = I ((j : Int) + 1) := by congr 1; omega
  cases b
  · show par (0 + wsum _ w) = xor false _
    rw [Nat.zero_add, hc]; simp
  · show par (ind (I (((0 : Nat) : Int) + 1 + j)) + wsum _ w) = _
    rw [par_add, par_ind, hc, h0]; simp

theorem Sf_periodic (I : Int → Bool) (K P : Nat) (hper : ∀ d : Int, (K : Int) < d → I (d + P) = I d)
    (w : List Bool) (j : Nat) (hj : K ≤ j) : Sf I w (j + P) = Sf I w j := by
  unfold Sf
  congr 1
  apply wsum_congr
  intro m
  have := hper ((m : Int) + 1 + j) (by omega)
  have e : ((m : Int) + 1 + ((j + P : Nat) : Int)) = (m : Int) + 1 + j + P := by omega
  rw [e, this]

theorem rigid_cons (I : Int → Bool) (b : Bool) (w : List Bool) (k : Int) :
    RigidSet I (posList k (b :: w)) ↔ ((b && Sf I w 0) = false ∧ RigidSet I (posList (k + 1) w)) := by
  have hge := posList_ge w (k + 1)
  have hCR : CR I (posList (k + 1) w) k = wsum (fun m => ind (I ((m : Int) + 1 + ((0 : Nat) : Int)))) w := by
    unfold CR
    rw [ssum_posList]
    apply wsum_congr
    intro m
    have e1 : decide (k < k + 1 + (m : Int)) = true := by simp; omega
    have e2 : k + 1 + (m : Int) - k = (m : Int) + 1 + ((0 : Nat) : Int) := by omega
    rw [e1, e2]; rfl
  cases b
  · show RigidSet I (posList (k + 1) w) ↔ (false = false ∧ _)
    simp
  · show RigidSet I (k :: posList (k + 1) w) ↔ (Sf I w 0 = false ∧ _)
    constructor
    · intro h
      refine ⟨?_, fun i hi => ?_⟩
      · have := h k (by simp)
        show par _ = false
        have e : CR I (k :: posList (k + 1) w) k = CR I (posList (k + 1) w) k := by
          show ind (decide (k < k) && I (k - k)) + CR I (posList (k + 1) w) k = _
          rw [ind_false (Int.lt_irrefl k), Nat.zero_add]
        rw [e, hCR] at this
        exact par_even this
      · have := h i (List.mem_cons_of_mem _ hi)
        have hik := hge i hi
        have e : CR I (k :: posList (k + 1) w) i = CR I (posList (k + 1) w) i := by
          show ind (decide (i < k) && I (k - i)) + CR I (posList (k + 1) w) i = _
          rw [ind_false (show ¬ i < k by omega), Nat.zero_add]
        rw [e] at this; exact this
    · rintro ⟨h1, h2⟩ i hi
      simp only [List.mem_cons] at hi
      rcases hi with hi | hi
      · subst hi
        have e : CR I (i :: posList (i + 1) w) i = CR I (posList (i + 1) w) i := by
          show ind (decide (i < i) && I (i - i)) + CR I (posList (i + 1) w) i = _
          rw [ind_false (Int.lt_irrefl i), Nat.zero_add]
        rw [e, hCR]
        have : par (wsum (fun m => ind (I ((m : Int) + 1 + ((0 : Nat) : Int)))) w) = false := h1
        unfold par at this
        have hh : wsum (fun m => ind (I ((m : Int) + 1 + ((0 : Nat) : Int)))) w % 2 = 0 ∨
            wsum (fun m => ind (I ((m : Int) + 1 + ((0 : Nat) : Int)))) w % 2 = 1 := by omega
        rcases hh with hh | hh
        · exact hh
        · rw [hh] at this; exact absurd this (by decide)
      · have hik := hge i hi
        have e : CR I (k :: posList (k + 1) w) i = CR I (posList (k + 1) w) i := by
          show ind (decide (i < k) && I (k - i)) + CR I (posList (k + 1) w) i = _
          rw [ind_false (show ¬ i < k by omega), Nat.zero_add]
        rw [e]; exact h2 i hi

theorem runDFA_spec (I : Int → Bool) (K P : Nat) (hP : 0 < P)
    (hper : ∀ d : Int, (K : Int) < d → I (d + P) = I d) : ∀ w : List Bool,
    (runDFA I K P hP w).1 = (fun j => Sf I w j.val) ∧
    ∀ k : Int, ((runDFA I K P hP w).2 = true ↔ RigidSet I (posList k w))
  | [] => ⟨funext fun _ => rfl, fun k => by
      simp only [runDFA, List.foldr, initState, true_iff]
      intro i hi; simp [posList] at hi⟩
  | b :: w => by
    obtain ⟨ih1, ih2⟩ := runDFA_spec I K P hP hper w
    have hrun : runDFA I K P hP (b :: w) = delta I K P hP (runDFA I K P hP w) b := rfl
    rw [hrun]
    constructor
    · funext j
      simp only [delta, ih1]
      rw [Sf_cons]
      congr 1
      split
      · rfl
      · rename_i hj
        have : j.val + 1 = K + P := by have := j.isLt; omega
        show Sf I w K = Sf I w (j.val + 1)
        rw [this, Sf_periodic I K P hper w K (Nat.le_refl K)]
    · intro k
      rw [rigid_cons, ← ih2 (k + 1)]
      simp only [delta, ih1]
      cases (runDFA I K P hP w).2 <;> cases b <;> cases Sf I w 0 <;> simp

/-- **Finite-state recognisability of rigidity** for eventually periodic I:
    the automaton with state set (Fin (K+P) → Bool) × Bool accepts the word
    b_0 ... b_m (read from b_m down to b_0) iff the set {i : b_i = 1} is rigid. -/
theorem rigid_automaton (I : Int → Bool) (K P : Nat) (hP : 0 < P)
    (hper : ∀ d : Int, (K : Int) < d → I (d + P) = I d) (w : List Bool) :
    (runDFA I K P hP w).2 = true ↔ RigidSet I (toSet w) :=
  (runDFA_spec I K P hP hper w).2 0

/-- sanity: `toSet` is a strictly increasing list, so `RigidSet` is about a genuine finite set -/
theorem toSet_sorted : ∀ (w : List Bool) (k : Int), Sorted (posList k w)
  | [], _ => List.Pairwise.nil
  | b :: w, k => by
    simp only [posList]
    split
    · rw [sorted_cons]
      exact ⟨fun y hy => by have := posList_ge w (k + 1) y hy; omega, toSet_sorted w (k + 1)⟩
    · exact toSet_sorted w (k + 1)

/-! ## Non-vacuity checks -/

/-- I = {±1}: (A,p) = ({0,1},0) is not rigid (e(A) = 1), so by Theorem A both of its
    lifts have length l = 4 (cf. q35.tex Remark after Lemma 9). -/
theorem example_nonrigid : ¬ Rigid (fun d => d == 1 || d == -1) [0, 1] 0 := by
  intro h
  have := h.2.2 rfl
  revert this
  decide

/-- I = ∅: every (A,p) is rigid. -/
theorem example_rigid_empty (A : List Int) (p : Int) : Rigid (fun _ => false) A p := by
  have hz : ∀ (B : List Int) (f : Int → Bool), (∀ j, f j = false) → ssum (fun j => ind (f j)) B = 0 :=
    fun B f hf => ssum_eq_zero (fun j _ => by rw [hf j]; rfl)
  have hCR : ∀ i, CR (fun _ => false) A i = 0 := fun i =>
    hz A (fun j => decide (i < j) && false) (fun j => Bool.and_false _)
  have hCL : ∀ i, CL (fun _ => false) A i = 0 := fun i =>
    hz A (fun j => decide (j < i) && false) (fun j => Bool.and_false _)
  refine ⟨fun i _ _ => by rw [hCL i], fun i _ _ => by rw [hCR i], fun _ => ?_⟩
  have : E (fun _ => false) A = 0 := ssum_eq_zero (fun i _ => hCR i)
  rw [this]

theorem example_ell : ell [0, 1] 0 = 4 := by decide

end BodartQ35
