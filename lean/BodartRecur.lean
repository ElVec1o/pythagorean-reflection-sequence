/-
BodartRecur.lean  --  Mathlib-free (Lean core v4.13.0).  Imports BodartBox.

lamplighter_q35.tex, Lemma `lem:recur`:  V_0 = y and
    V_{K+1} = (1 + y/2) V_K + θ(K+1) (y/2) S_K,
where V_K(y) = Σ_{B rigid, max B = K} y^{|B|},
      S_K(y) = Σ_{B rigid, max B = K} y^{|B|} (-1)^{#{j ∈ B : j < K, j+1 ∈ I}},
      θ(d) = (-1)^{χ(d)}.
Formalised coefficientwise (multiply by 2, compare coefficients of y^{m+1}):
    2 v_{K+1,m+1} = 2 v_{K,m+1} + v_{K,m} + θ(K+1) s_{K,m},     v_{0,m} = [m = 1],
with v_{K,m} = #{B rigid : max B = K, |B| = m}  (`vc I K m`) and
     s_{K,m} = Σ_{B rigid, max B = K, |B| = m} (-1)^{#{j∈B : j<K, j+1∈I}}  (`sc I K m`).
`setsMax K` is an explicit repetition-free list of exactly the finite sets B ⊂ Z_{≥0} with
max B = K (`mem_setsMax`, `setsMax_nodup`).
-/
import BodartBox

namespace BodartRecur
open BodartQ35 BodartBox

/-! ## Enumerating the sets with maximum K -/

def shift (B : List Int) : List Int := B.map (· + 1)

/-- all B ⊂ Z_{≥0} with max B = K (as strictly increasing lists) -/
def setsMax (K : Nat) : List (List Int) := (subs (ints 0 (K + 1))).filter (fun B => decide ((K : Int) ∈ B))

theorem mem_setsMax (K : Nat) (B : List Int) :
    B ∈ setsMax K ↔ Sorted B ∧ (∀ x ∈ B, 0 ≤ x ∧ x ≤ K) ∧ (K : Int) ∈ B := by
  unfold setsMax
  rw [List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    have hsub := sublist_of_mem_subs h1
    refine ⟨List.Pairwise.sublist hsub (ints_sorted _ _), fun x hx => ?_, h2⟩
    have := (mem_ints _ _ _).1 (hsub.subset hx); omega
  · rintro ⟨h1, h2, h3⟩
    exact ⟨mem_subs_of_sublist (sublist_ints _ _ B h1 (fun x hx => by have := h2 x hx; omega)), h3⟩

theorem setsMax_nodup (K : Nat) : (setsMax K).Nodup :=
  nodup_filter _ (nodup_subs _ (sorted_nodup (ints_sorted _ _)))

theorem ints_succ_lo : ∀ (n : Nat) (lo : Int), ints (lo + 1) n = (ints lo n).map (· + 1)
  | 0, _ => rfl
  | n + 1, lo => by
    show (lo + 1) :: ints (lo + 1 + 1) n = (lo + 1) :: (ints (lo + 1) n).map (· + 1)
    rw [ints_succ_lo n (lo + 1)]

theorem subs_map (f : Int → Int) : ∀ L : List Int, subs (L.map f) = (subs L).map (List.map f)
  | [] => rfl
  | x :: xs => by
    simp only [List.map, subs, subs_map f xs, List.map_append, List.map_map]
    rfl

theorem mem_shift (K : Int) (C : List Int) : K + 1 ∈ shift C ↔ K ∈ C := by
  unfold shift
  rw [List.mem_map]
  constructor
  · rintro ⟨a, ha, h⟩
    have : a = K := by omega
    subst this; exact ha
  · intro h; exact ⟨K, h, rfl⟩

theorem setsMax_succ (K : Nat) :
    setsMax (K + 1) = (setsMax K).map shift ++ (setsMax K).map (fun C => 0 :: shift C) := by
  unfold setsMax
  have e1 : ints 0 (K + 1 + 1) = 0 :: (ints 0 (K + 1)).map (· + 1) := by
    show 0 :: ints (0 + 1) (K + 1) = _
    rw [ints_succ_lo]
  have hK : ((K + 1 : Nat) : Int) = (K : Int) + 1 := by omega
  rw [e1]
  show List.filter _ (subs ((ints 0 (K + 1)).map (· + 1)) ++
    (subs ((ints 0 (K + 1)).map (· + 1))).map (0 :: ·)) = _
  rw [subs_map, List.map_map, List.filter_append, List.filter_map, List.filter_map]
  congr 2
  · apply List.filter_congr
    intro C _
    simp only [Function.comp, hK]
    exact decide_eq_decide.2 (mem_shift (K : Int) C)
  · apply List.filter_congr
    intro C _
    simp only [Function.comp, hK]
    apply decide_eq_decide.2
    rw [List.mem_cons]
    constructor
    · rintro (h | h)
      · omega
      · exact (mem_shift (K : Int) C).1 h
    · intro h; exact Or.inr ((mem_shift (K : Int) C).2 h)

/-! ## Rigidity of shifted sets -/

theorem ssum_map (f : Int → Nat) (g : Int → Int) : ∀ B : List Int,
    ssum f (B.map g) = ssum (fun c => f (g c)) B
  | [] => rfl
  | x :: xs => by simp only [List.map, ssum]; rw [ssum_map f g xs]

theorem CR_shift (I : Int → Bool) (B : List Int) (i : Int) : CR I (shift B) (i + 1) = CR I B i := by
  unfold CR shift
  rw [ssum_map]
  apply ssum_congr
  intro c _
  have e : c + 1 - (i + 1) = c - i := by omega
  rw [e]
  by_cases h : i < c
  · rw [decide_eq_true h, decide_eq_true (show i + 1 < c + 1 by omega)]
  · rw [decide_eq_false h, decide_eq_false (show ¬ (i + 1 < c + 1) by omega)]

theorem rigid_shift (I : Int → Bool) (B : List Int) : RigidSet I (shift B) ↔ RigidSet I B := by
  constructor
  · intro h c hc
    have := h (c + 1) (List.mem_map_of_mem _ hc)
    rwa [CR_shift] at this
  · intro h j hj
    unfold shift at hj
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hj
    rw [CR_shift]; exact h c hc

/-- λ(C) = #{c ∈ C : c+1 ∈ I} -/
def lam (I : Int → Bool) (C : List Int) : Nat := ssum (fun c => ind (I (c + 1))) C

theorem rigid_zero_shift (I : Int → Bool) (C : List Int) (hC : ∀ c ∈ C, 0 ≤ c) :
    RigidSet I (0 :: shift C) ↔ RigidSet I C ∧ lam I C % 2 = 0 := by
  have h0 : CR I (0 :: shift C) 0 = lam I C := by
    show ind (decide ((0 : Int) < 0) && I (0 - 0)) + CR I (shift C) 0 = _
    rw [ind_false (Int.lt_irrefl 0), Nat.zero_add]
    unfold CR shift lam
    rw [ssum_map]
    apply ssum_congr
    intro c hc
    have := hC c hc
    rw [decide_eq_true (show (0 : Int) < c + 1 by omega), Bool.true_and, Int.sub_zero]
  have h1 : ∀ j ∈ shift C, CR I (0 :: shift C) j = CR I (shift C) j := by
    intro j hj
    unfold shift at hj
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hj
    have := hC c hc
    show ind (decide (c + 1 < 0) && I (0 - (c + 1))) + CR I (shift C) (c + 1) = _
    rw [ind_false (show ¬ (c + 1 < 0) by omega), Nat.zero_add]
  constructor
  · intro h
    refine ⟨(rigid_shift I C).1 (fun j hj => by rw [← h1 j hj]; exact h j (List.mem_cons_of_mem _ hj)), ?_⟩
    have := h 0 (List.mem_cons_self _ _)
    rwa [h0] at this
  · rintro ⟨hR, hl⟩ j hj
    rcases List.mem_cons.1 hj with rfl | hj
    · rw [h0]; exact hl
    · rw [h1 j hj]; exact (rigid_shift I C).2 hR j hj

/-! ## The counts -/

instance (I : Int → Bool) (B : List Int) : Decidable (RigidSet I B) := by
  unfold RigidSet; infer_instance

/-- v_{K,m} = #{B rigid : max B = K, |B| = m} -/
def vc (I : Int → Bool) (K m : Nat) : Nat :=
  (setsMax K).countP (fun B => decide (RigidSet I B ∧ B.length = m))

/-- #{j ∈ B : j < K, j+1 ∈ I} -/
def mu (I : Int → Bool) (K : Nat) (B : List Int) : Nat :=
  ssum (fun c => ind (decide (c < (K : Int)) && I (c + 1))) B

def sgn (n : Nat) : Int := if n % 2 = 0 then 1 else -1

def isum (f : List Int → Int) : List (List Int) → Int
  | [] => 0
  | B :: L => f B + isum f L

/-- s_{K,m} = Σ_{B rigid, max B = K, |B| = m} (-1)^{#{j∈B : j<K, j+1∈I}} -/
def sc (I : Int → Bool) (K m : Nat) : Int :=
  isum (fun B => if RigidSet I B ∧ B.length = m then sgn (mu I K B) else 0) (setsMax K)

/-- θ(d) = (-1)^{χ(d)} -/
def theta (b : Bool) : Int := if b then -1 else 1

theorem lam_eq (I : Int → Bool) (K : Nat) (C : List Int) (hC : C ∈ setsMax K) :
    lam I C = mu I K C + ind (I ((K : Int) + 1)) := by
  obtain ⟨hs, hb, hK⟩ := (mem_setsMax K C).1 hC
  have e1 := (ssum_toggle (fun c => ind (I (c + 1))) (K : Int) hs).1 hK
  have e2 := (ssum_toggle (fun c => ind (decide (c < (K : Int)) && I (c + 1))) (K : Int) hs).1 hK
  unfold lam mu
  rw [e1, e2, ind_false (Int.lt_irrefl _), Nat.zero_add]
  have e3 : ssum (fun c => ind (I (c + 1))) (toggle (K : Int) C) =
      ssum (fun c => ind (decide (c < (K : Int)) && I (c + 1))) (toggle (K : Int) C) := by
    apply ssum_congr
    intro c hc
    have hne : c ≠ (K : Int) := by
      intro e; subst e
      exact ((mem_toggle_self hs).1 hc) hK
    rcases mem_toggle_sub hc with h | h
    · exact absurd h hne
    · have := (hb c h).2
      rw [decide_eq_true (show c < (K : Int) by omega), Bool.true_and]
  rw [e3]; omega

theorem countP_isum (p : List Int → Bool) : ∀ L : List (List Int),
    (L.countP p : Int) = isum (fun B => if p B then 1 else 0) L
  | [] => rfl
  | B :: L => by
    rw [List.countP_cons]
    simp only [isum]
    have := countP_isum p L
    cases p B <;> simp <;> omega

theorem per_elem (I : Int → Bool) (K m : Nat) (C : List Int) (hC : C ∈ setsMax K) :
    2 * (if decide ((RigidSet I C ∧ lam I C % 2 = 0) ∧ C.length = m) then (1 : Int) else 0) =
      (if decide (RigidSet I C ∧ C.length = m) then 1 else 0) +
      theta (I ((K : Int) + 1)) * (if RigidSet I C ∧ C.length = m then sgn (mu I K C) else 0) := by
  have hl := lam_eq I K C hC
  by_cases hQ : RigidSet I C ∧ C.length = m
  · rw [if_pos hQ, decide_eq_true hQ]
    unfold theta sgn
    cases hI : I ((K : Int) + 1) <;> rw [hI] at hl <;> simp only [ind] at hl
    · by_cases hm : mu I K C % 2 = 0
      · rw [decide_eq_true (show (RigidSet I C ∧ lam I C % 2 = 0) ∧ C.length = m from
          ⟨⟨hQ.1, by omega⟩, hQ.2⟩), if_pos hm]; rfl
      · rw [decide_eq_false (show ¬ ((RigidSet I C ∧ lam I C % 2 = 0) ∧ C.length = m) from
          fun h => hm (by omega)), if_neg hm]; rfl
    · by_cases hm : mu I K C % 2 = 0
      · rw [decide_eq_false (show ¬ ((RigidSet I C ∧ lam I C % 2 = 0) ∧ C.length = m) from
          fun h => by omega), if_pos hm]; rfl
      · rw [decide_eq_true (show (RigidSet I C ∧ lam I C % 2 = 0) ∧ C.length = m from
          ⟨⟨hQ.1, by omega⟩, hQ.2⟩), if_neg hm]; rfl
  · rw [if_neg hQ, decide_eq_false hQ,
      decide_eq_false (show ¬ ((RigidSet I C ∧ lam I C % 2 = 0) ∧ C.length = m) from
        fun h => hQ ⟨h.1.1, h.2⟩)]
    simp

theorem half_sum (I : Int → Bool) (K m : Nat) : ∀ L : List (List Int), (∀ C ∈ L, C ∈ setsMax K) →
    2 * isum (fun C => if decide ((RigidSet I C ∧ lam I C % 2 = 0) ∧ C.length = m) then 1 else 0) L =
      isum (fun C => if decide (RigidSet I C ∧ C.length = m) then 1 else 0) L +
      theta (I ((K : Int) + 1)) *
        isum (fun B => if RigidSet I B ∧ B.length = m then sgn (mu I K B) else 0) L
  | [], _ => by simp [isum]
  | C :: L, hL => by
    have ih := half_sum I K m L (fun D hD => hL D (List.mem_cons_of_mem _ hD))
    have he := per_elem I K m C (hL C (List.mem_cons_self _ _))
    simp only [isum]
    rw [Int.mul_add (theta (I ((K : Int) + 1)))]
    omega

/-- **Lemma lem:recur**, coefficient of y^{m+1} in 2 V_{K+1}:
    2 v_{K+1,m+1} = 2 v_{K,m+1} + v_{K,m} + θ(K+1) s_{K,m}. -/
theorem recur (I : Int → Bool) (K m : Nat) :
    2 * (vc I (K + 1) (m + 1) : Int) =
      2 * (vc I K (m + 1) : Int) + vc I K m + theta (I ((K : Int) + 1)) * sc I K m := by
  have hA : (setsMax K).countP (fun B => decide (RigidSet I (shift B) ∧ (shift B).length = m + 1))
      = vc I K (m + 1) := by
    unfold vc
    apply List.countP_congr
    intro B _
    simp only [decide_eq_true_eq, rigid_shift]
    rw [show (shift B).length = B.length from List.length_map _ _]
  have hB : (setsMax K).countP
      (fun C => decide (RigidSet I (0 :: shift C) ∧ (0 :: shift C).length = m + 1)) =
      (setsMax K).countP (fun C => decide ((RigidSet I C ∧ lam I C % 2 = 0) ∧ C.length = m)) := by
    apply List.countP_congr
    intro C hC
    have hC0 : ∀ c ∈ C, 0 ≤ c := fun c hc => (((mem_setsMax K C).1 hC).2.1 c hc).1
    simp only [decide_eq_true_eq, rigid_zero_shift I C hC0, List.length_cons]
    rw [show (shift C).length = C.length from List.length_map _ _]
    constructor <;> intro h <;> exact ⟨h.1, by omega⟩
  have hv : vc I (K + 1) (m + 1) = vc I K (m + 1) +
      (setsMax K).countP (fun C => decide ((RigidSet I C ∧ lam I C % 2 = 0) ∧ C.length = m)) := by
    unfold vc
    rw [setsMax_succ, List.countP_append, List.countP_map, List.countP_map]
    rw [← hB]
    unfold vc at hA
    rw [← hA]
    rfl
  have hX : 2 * ((setsMax K).countP
      (fun C => decide ((RigidSet I C ∧ lam I C % 2 = 0) ∧ C.length = m)) : Int) =
      (vc I K m : Int) + theta (I ((K : Int) + 1)) * sc I K m := by
    unfold vc sc
    rw [countP_isum, countP_isum]
    exact half_sum I K m (setsMax K) (fun C hC => hC)
  rw [hv]
  omega

/-- **Lemma lem:recur**, V_0 = y -/
theorem recur_base (I : Int → Bool) (m : Nat) : vc I 0 m = if m = 1 then 1 else 0 := by
  have e : setsMax 0 = [[0]] := by decide
  unfold vc
  rw [e]
  have hR : RigidSet I [0] := by
    intro i hi
    simp only [List.mem_singleton] at hi
    subst hi
    show (ind (decide ((0 : Int) < 0) && I (0 - 0)) + 0) % 2 = 0
    rw [ind_false (Int.lt_irrefl 0)]
  by_cases hm : m = 1
  · subst hm; simp [hR]
  · simp [hm, Ne.symm hm]

end BodartRecur
