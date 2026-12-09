/-
BodartDecAsm.lean  --  Mathlib-free (Lean core v4.13.0).  Imports BodartTSeries.

Proposition prop:dec of lamplighter_q35.tex, the case p ≠ 0, element by element.
Write λ = min(0,p) = lo, ρ = max(0,p) = lo + q, q = |p| ≥ 1.  For B₁, B₂ ⊂ Z_{≥0} and
M ⊂ [1, q−1] put

    asm lo q B₁ M B₂ = (lo − B₁) ∪ (lo + M) ∪ (lo + q + B₂)        (a sorted list).

Proved (`asm_*`):
  * the three pieces are recovered from the set (`decode1/2/3`), so `asm` is injective;
  * l(asm, p) = w(B₁) + |M| + q + w(B₂)                       (`ell_asm`);
  * (asm, p) is rigid  ⟺  B₁ and B₂ are rigid sets              (`rigid_asm`);
  * every sorted A is asm of its three pieces                    (`split_asm`).
For p > 0 this is the paper's B₁ = −(A ∩ (−∞,0]), M = A ∩ (0,p), B₂ = (A ∩ [p,∞)) − p; for p < 0
the same with λ = p.  (The paper's "for (1) use I = −I" is not needed: Rigid only reads I at
positive differences.)
-/
import BodartTSeries

namespace BodartDecAsm
open BodartQ35 BodartBox BodartRecur BodartSig BodartTSeries

/-! ## Sums over appended / reversed / filtered lists -/

theorem ssum_append (f : Int → Nat) (l₁ l₂ : List Int) : ssum f (l₁ ++ l₂) = ssum f l₁ + ssum f l₂ := by
  induction l₁ with
  | nil => simp [ssum]
  | cons x l ih =>
    show f x + ssum f (l ++ l₂) = (f x + ssum f l) + ssum f l₂
    rw [ih]; omega

theorem ssum_reverse (f : Int → Nat) (l : List Int) : ssum f l.reverse = ssum f l := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.reverse_cons, ssum_append, ih]; simp only [ssum]; omega

theorem ssum_filter (f : Int → Nat) (p : Int → Bool) : ∀ (l : List Int), (∀ x ∈ l, p x = false → f x = 0) →
    ssum f (l.filter p) = ssum f l
  | [], _ => rfl
  | x :: l, h => by
    rw [List.filter_cons]
    have ih := ssum_filter f p l (fun y hy => h y (List.mem_cons_of_mem _ hy))
    cases hp : p x
    · simp only [hp, Bool.false_eq_true, if_false, ssum]
      rw [ih, h x (List.mem_cons_self _ _) hp]; simp
    · simp only [hp, if_true, ssum]; rw [ih]

/-! ## Reflection -/

/-- lo − B, as an increasing list -/
def refl (lo : Int) (B : List Int) : List Int := (B.map (fun b => lo - b)).reverse

theorem mem_refl (lo : Int) (B : List Int) (x : Int) : x ∈ refl lo B ↔ lo - x ∈ B := by
  unfold refl
  rw [List.mem_reverse, List.mem_map]
  constructor
  · rintro ⟨b, hb, rfl⟩; rw [show lo - (lo - b) = b by omega]; exact hb
  · intro h; exact ⟨lo - x, h, by omega⟩

theorem sorted_refl (lo : Int) {B : List Int} (h : Sorted B) : Sorted (refl lo B) := by
  unfold refl Sorted
  rw [List.pairwise_reverse, List.pairwise_map]
  exact List.Pairwise.imp (fun h => by omega) h

theorem length_refl (lo : Int) (B : List Int) : (refl lo B).length = B.length := by
  simp [refl]

theorem ssum_refl (f : Int → Nat) (lo : Int) (B : List Int) :
    ssum f (refl lo B) = ssum (fun b => f (lo - b)) B := by
  unfold refl; rw [ssum_reverse, BodartRecur.ssum_map]

theorem sorted_map_add (c : Int) {B : List Int} (h : Sorted B) : Sorted (B.map (· + c)) := by
  unfold Sorted; rw [List.pairwise_map]; exact List.Pairwise.imp (fun h => by omega) h

theorem mem_map_add (c : Int) (B : List Int) (x : Int) : x ∈ B.map (· + c) ↔ x - c ∈ B := by
  rw [List.mem_map]
  constructor
  · rintro ⟨b, hb, rfl⟩; rw [show b + c - c = b by omega]; exact hb
  · intro h; exact ⟨x - c, h, by omega⟩

theorem ssum_map_add (f : Int → Nat) (c : Int) (B : List Int) :
    ssum f (B.map (· + c)) = ssum (fun b => f (b + c)) B := BodartRecur.ssum_map f _ B

/-! ## The assembly -/

def asm (lo : Int) (q : Nat) (B₁ M B₂ : List Int) : List Int :=
  refl lo B₁ ++ (M.map (· + lo) ++ B₂.map (· + (lo + q)))

/-- side conditions on the pieces -/
def Pieces (q : Nat) (B₁ M B₂ : List Int) : Prop :=
  Nonneg B₁ ∧ Sorted B₁ ∧ Sorted M ∧ (∀ m ∈ M, 1 ≤ m ∧ m < q) ∧ Nonneg B₂ ∧ Sorted B₂

theorem mem_asm (lo : Int) (q : Nat) (B₁ M B₂ : List Int) (x : Int) :
    x ∈ asm lo q B₁ M B₂ ↔ lo - x ∈ B₁ ∨ x - lo ∈ M ∨ x - (lo + q) ∈ B₂ := by
  unfold asm
  rw [List.mem_append, List.mem_append, mem_refl, mem_map_add, mem_map_add]

theorem sorted_asm (lo : Int) (q : Nat) (hq : 1 ≤ q) {B₁ M B₂ : List Int} (h : Pieces q B₁ M B₂) :
    Sorted (asm lo q B₁ M B₂) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  unfold asm Sorted
  rw [List.pairwise_append, List.pairwise_append]
  refine ⟨sorted_refl lo h2, ⟨sorted_map_add lo h3, sorted_map_add _ h6, ?_⟩, ?_⟩
  · intro a ha b hb
    rw [mem_map_add] at ha hb
    have := h4 _ ha; have := h5 _ hb; omega
  · intro a ha b hb
    rw [mem_refl] at ha
    have := h1 _ ha
    rw [List.mem_append, mem_map_add, mem_map_add] at hb
    rcases hb with hb | hb
    · have := h4 _ hb; omega
    · have := h5 _ hb; omega

theorem decode1 (lo : Int) (q : Nat) (hq : 1 ≤ q) {B₁ M B₂ : List Int} (h : Pieces q B₁ M B₂) (b : Int) :
    b ∈ B₁ ↔ 0 ≤ b ∧ lo - b ∈ asm lo q B₁ M B₂ := by
  obtain ⟨h1, _, _, h4, h5, _⟩ := h
  rw [mem_asm]
  constructor
  · intro hb; exact ⟨h1 b hb, Or.inl (by rw [show lo - (lo - b) = b by omega]; exact hb)⟩
  · rintro ⟨hb0, hb | hb | hb⟩
    · rw [show lo - (lo - b) = b by omega] at hb; exact hb
    · have := h4 _ hb; omega
    · have := h5 _ hb; omega

theorem decode2 (lo : Int) (q : Nat) {B₁ M B₂ : List Int} (h : Pieces q B₁ M B₂) (m : Int) :
    m ∈ M ↔ (1 ≤ m ∧ m < q) ∧ m + lo ∈ asm lo q B₁ M B₂ := by
  obtain ⟨h1, _, _, h4, h5, _⟩ := h
  rw [mem_asm]
  constructor
  · intro hm; exact ⟨h4 m hm, Or.inr (Or.inl (by rw [show m + lo - lo = m by omega]; exact hm))⟩
  · rintro ⟨hr, hm | hm | hm⟩
    · have := h1 _ hm; omega
    · rw [show m + lo - lo = m by omega] at hm; exact hm
    · have := h5 _ hm; omega

theorem decode3 (lo : Int) (q : Nat) (hq : 1 ≤ q) {B₁ M B₂ : List Int} (h : Pieces q B₁ M B₂) (c : Int) :
    c ∈ B₂ ↔ 0 ≤ c ∧ c + (lo + q) ∈ asm lo q B₁ M B₂ := by
  obtain ⟨h1, _, _, h4, h5, _⟩ := h
  rw [mem_asm]
  constructor
  · intro hc; exact ⟨h5 c hc, Or.inr (Or.inr (by rw [show c + (lo + q) - (lo + q) = c by omega]; exact hc))⟩
  · rintro ⟨hc0, hc | hc | hc⟩
    · have := h1 _ hc; omega
    · have := h4 _ hc; omega
    · rw [show c + (lo + q) - (lo + q) = c by omega] at hc; exact hc

theorem asm_inj (lo : Int) (q : Nat) (hq : 1 ≤ q) {B₁ M B₂ B₁' M' B₂' : List Int}
    (h : Pieces q B₁ M B₂) (h' : Pieces q B₁' M' B₂')
    (e : asm lo q B₁ M B₂ = asm lo q B₁' M' B₂') : B₁ = B₁' ∧ M = M' ∧ B₂ = B₂' := by
  refine ⟨sorted_ext h.2.1 h'.2.1 (fun x => ?_), sorted_ext h.2.2.1 h'.2.2.1 (fun x => ?_),
    sorted_ext h.2.2.2.2.2 h'.2.2.2.2.2 (fun x => ?_)⟩
  · rw [decode1 lo q hq h, decode1 lo q hq h', e]
  · rw [decode2 lo q h, decode2 lo q h', e]
  · rw [decode3 lo q hq h, decode3 lo q hq h', e]

/-! ## Length -/

theorem hA_eq {A : List Int} {R : Int} (h0 : 0 ≤ R) (hub : ∀ y ∈ A, y ≤ R) (hat : R = 0 ∨ R ∈ A) :
    hA A = R := by
  have := hA_le h0 hub
  rcases hat with h | h
  · have := hA_nonneg A; omega
  · have := le_hA h; omega

theorem toNat_hA (B : List Int) : ((hA B).toNat : Int) = hA B := by
  have := hA_nonneg B; omega

theorem ell_asm (lo : Int) (q : Nat) (p : Int) (hlo : min 0 p = lo) (hhi : max 0 p = lo + q)
    (hab : absI p = q) {B₁ M B₂ : List Int} (h : Pieces q B₁ M B₂) :
    ell (asm lo q B₁ M B₂) p = ((wN B₁ + M.length + q + wN B₂ : Nat) : Int) := by
  obtain ⟨h1, _, _, h4, h5, _⟩ := h
  have hB1 := hA_nonneg B₁
  have hB2 := hA_nonneg B₂
  let A := asm lo q B₁ M B₂
  -- R' = lo + q + max(B₂ ∪ {0})
  have hR : max (hA A) p = lo + q + hA B₂ := by
    have hub : ∀ y ∈ A, y ≤ lo + q + hA B₂ := by
      intro y hy
      rcases (mem_asm lo q B₁ M B₂ y).1 hy with hy | hy | hy
      · have := h1 _ hy; omega
      · have := h4 _ hy; omega
      · have := le_hA hy; omega
    have h1' : hA A ≤ lo + q + hA B₂ := hA_le (by omega) hub
    have h2' : lo + q + hA B₂ ≤ max (hA A) p := by
      rcases hA_cases B₂ with e | e
      · have := hA_nonneg A; omega
      · have hm : lo + q + hA B₂ ∈ A := (mem_asm lo q B₁ M B₂ _).2 (Or.inr (Or.inr (by
          rw [show lo + q + hA B₂ - (lo + q) = hA B₂ by omega]; exact e)))
        have := le_hA hm; omega
    omega
  have hL : min (lA A) p = lo - hA B₁ := by
    have hlb : ∀ y ∈ A, lo - hA B₁ ≤ y := by
      intro y hy
      rcases (mem_asm lo q B₁ M B₂ y).1 hy with hy | hy | hy
      · have := le_hA hy; omega
      · have := h4 _ hy; omega
      · have := h5 _ hy; omega
    have h1' : lo - hA B₁ ≤ lA A := le_lA (by omega) hlb
    have h2' : min (lA A) p ≤ lo - hA B₁ := by
      rcases hA_cases B₁ with e | e
      · have := lA_nonpos A; omega
      · have hm : lo - hA B₁ ∈ A := (mem_asm lo q B₁ M B₂ _).2 (Or.inl (by
          rw [show lo - (lo - hA B₁) = hA B₁ by omega]; exact e))
        have := lA_le hm; omega
    omega
  have hlen : (A.length : Int) = B₁.length + M.length + B₂.length := by
    show ((asm lo q B₁ M B₂).length : Int) = _
    unfold asm; simp [length_refl]; omega
  show (A.length : Int) + 2 * (max (hA A) p - min (lA A) p) - absI p = _
  rw [hR, hL, hlen, hab]
  unfold wN
  have := toNat_hA B₁; have := toNat_hA B₂
  omega


/-! ## Rigidity -/

theorem CL_asm (I : Int → Bool) (lo : Int) (q : Nat) {B₁ M B₂ : List Int} (h : Pieces q B₁ M B₂)
    (b : Int) (hb : 0 ≤ b) : CL I (asm lo q B₁ M B₂) (lo - b) = CR I B₁ b := by
  obtain ⟨_, _, _, h4, h5, _⟩ := h
  unfold CL asm
  rw [ssum_append, ssum_append, ssum_refl]
  have z1 : ssum (fun j => ind (decide (j < lo - b) && I (lo - b - j))) (M.map (· + lo)) = 0 :=
    ssum_eq_zero (fun j hj => by
      rw [mem_map_add] at hj; have := h4 _ hj
      rw [ind_false (show ¬ j < lo - b by omega)])
  have z2 : ssum (fun j => ind (decide (j < lo - b) && I (lo - b - j))) (B₂.map (· + (lo + q))) = 0 :=
    ssum_eq_zero (fun j hj => by
      rw [mem_map_add] at hj; have := h5 _ hj
      rw [ind_false (show ¬ j < lo - b by omega)])
  rw [z1, z2]; simp only [Nat.add_zero]
  unfold CR
  apply ssum_congr
  intro c _
  rw [show lo - b - (lo - c) = c - b by omega]
  congr 2
  exact decide_eq_decide.2 (by omega)

theorem CR_asm (I : Int → Bool) (lo : Int) (q : Nat) {B₁ M B₂ : List Int} (h : Pieces q B₁ M B₂)
    (c : Int) (hc : 0 ≤ c) : CR I (asm lo q B₁ M B₂) (c + (lo + q)) = CR I B₂ c := by
  obtain ⟨h1, _, _, h4, _, _⟩ := h
  unfold CR asm
  rw [ssum_append, ssum_append, ssum_refl, ssum_map_add, ssum_map_add]
  have z1 : ssum (fun b => ind (decide (c + (lo + q) < lo - b) && I (lo - b - (c + (lo + q))))) B₁ = 0 :=
    ssum_eq_zero (fun j hj => by
      have := h1 _ hj
      rw [ind_false (show ¬ c + (lo + q) < lo - j by omega)])
  have z2 : ssum (fun b => ind (decide (c + (lo + q) < b + lo) && I (b + lo - (c + (lo + q))))) M = 0 :=
    ssum_eq_zero (fun j hj => by
      have := h4 _ hj
      rw [ind_false (show ¬ c + (lo + q) < j + lo by omega)])
  rw [z1, z2]; simp only [Nat.zero_add]
  apply ssum_congr
  intro d _
  rw [show d + (lo + q) - (c + (lo + q)) = d - c by omega]
  congr 2
  exact decide_eq_decide.2 (by omega)

theorem rigid_asm (I : Int → Bool) (lo : Int) (q : Nat) (hq : 1 ≤ q) (p : Int)
    (hlo : min 0 p = lo) (hhi : max 0 p = lo + q) (hab : absI p = q)
    {B₁ M B₂ : List Int} (h : Pieces q B₁ M B₂) :
    Rigid I (asm lo q B₁ M B₂) p ↔ RigidSet I B₁ ∧ RigidSet I B₂ := by
  have h' := h
  obtain ⟨h1, _, _, h4, h5, _⟩ := h'
  unfold Rigid
  rw [hlo, hhi]
  constructor
  · rintro ⟨c1, c2, _⟩
    refine ⟨fun b hb => ?_, fun c hc => ?_⟩
    · have := c1 (lo - b) ((decode1 lo q hq h b).1 hb).2 (by have := h1 b hb; omega)
      rwa [CL_asm I lo q h b (h1 b hb)] at this
    · have := c2 (c + (lo + q)) ((decode3 lo q hq h c).1 hc).2 (by have := h5 c hc; omega)
      rwa [CR_asm I lo q h c (h5 c hc)] at this
  · rintro ⟨r1, r2⟩
    refine ⟨fun i hi hle => ?_, fun i hi hge => ?_, fun hp => ?_⟩
    · rcases (mem_asm lo q B₁ M B₂ i).1 hi with e | e | e
      · have := CL_asm I lo q h (lo - i) (by omega)
        rw [show lo - (lo - i) = i by omega] at this
        rw [this]; exact r1 _ e
      · have := h4 _ e; omega
      · have := h5 _ e; omega
    · rcases (mem_asm lo q B₁ M B₂ i).1 hi with e | e | e
      · have := h1 _ e; omega
      · have := h4 _ e; omega
      · have := CR_asm I lo q h (i - (lo + q)) (h5 _ e)
        rw [show i - (lo + q) + (lo + q) = i by omega] at this
        rw [this]; exact r2 _ e
    · subst hp; unfold absI at hab; omega

/-! ## Every sorted A splits -/

def pc1 (lo : Int) (A : List Int) : List Int := refl lo (A.filter (fun x => decide (x ≤ lo)))
def pc2 (lo : Int) (q : Nat) (A : List Int) : List Int :=
  (A.filter (fun x => decide (lo < x ∧ x < lo + q))).map (· + (-lo))
def pc3 (lo : Int) (q : Nat) (A : List Int) : List Int :=
  (A.filter (fun x => decide (lo + q ≤ x))).map (· + (-(lo + q)))

theorem sorted_filter {A : List Int} (p : Int → Bool) (h : Sorted A) : Sorted (A.filter p) :=
  List.Pairwise.sublist (List.filter_sublist A) h

theorem split_pieces (lo : Int) (q : Nat) {A : List Int} (hs : Sorted A) :
    Pieces q (pc1 lo A) (pc2 lo q A) (pc3 lo q A) := by
  refine ⟨fun x hx => ?_, sorted_refl lo (sorted_filter _ hs), sorted_map_add _ (sorted_filter _ hs),
    fun m hm => ?_, fun x hx => ?_, sorted_map_add _ (sorted_filter _ hs)⟩
  · unfold pc1 at hx; rw [mem_refl, List.mem_filter] at hx
    have := of_decide_eq_true hx.2; omega
  · unfold pc2 at hm; rw [mem_map_add, List.mem_filter] at hm
    have := of_decide_eq_true hm.2; omega
  · unfold pc3 at hx; rw [mem_map_add, List.mem_filter] at hx
    have := of_decide_eq_true hx.2; omega

theorem split_asm (lo : Int) (q : Nat) (hq : 1 ≤ q) {A : List Int} (hs : Sorted A) :
    asm lo q (pc1 lo A) (pc2 lo q A) (pc3 lo q A) = A := by
  apply sorted_ext (sorted_asm lo q hq (split_pieces lo q hs)) hs
  intro x
  rw [mem_asm]
  unfold pc1 pc2 pc3
  rw [mem_refl, mem_map_add, mem_map_add, List.mem_filter, List.mem_filter, List.mem_filter]
  rw [show lo - (lo - x) = x by omega, show x - lo - -lo = x by omega,
    show x - (lo + q) - -(lo + q) = x by omega]
  constructor
  · rintro (h | h | h)
    · exact h.1
    · exact h.1
    · exact h.1
  · intro h
    by_cases h1 : x ≤ lo
    · exact Or.inl ⟨h, decide_eq_true h1⟩
    · by_cases h2 : x < lo + q
      · exact Or.inr (Or.inl ⟨h, decide_eq_true ⟨by omega, h2⟩⟩)
      · exact Or.inr (Or.inr ⟨h, decide_eq_true (by omega)⟩)

end BodartDecAsm
