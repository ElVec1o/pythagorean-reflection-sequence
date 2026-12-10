/-
M3Link.lean  --  Mathlib-free (Lean core v4.13.0).  Imports M3SecPM, M3Junction, M3Bij.

Bookkeeping that ties an element g ∈ G to the configurations of M3SecPM / M3Sec0.
  * `tw w t` : travel-block weight of a word w_0..w_{t-1} (edges |w_i|, interior sites
    max(|w_{i-1}|,|w_i|)); `travelW_tw`: the element's travel block (M3Split.travelW) is
    tw of its travel word; `tw_rev`: tw is invariant under reading the word backwards;
  * `listOf`, `path_listOf`, `pathW_listOf`: a word read as (path, last deposit), and
    lem:travel's identity  pathW + (2 + 2t) = tw + 1  (the x^{-1});
  * `chain_facts`: the chains of g as valid lists, with ℓ, γ, first entry and emptiness.
-/
import M3Port.SecPM
import M3Junction
import M3Bij

namespace M3

/-! ### Nat sums -/

theorem natSum_succ_left (f : Nat → Nat) : ∀ n, natSum f (n + 1) = f 0 + natSum (fun i => f (i + 1)) n
  | 0 => by simp [natSum]
  | n + 1 => by
    rw [show natSum f (n + 1 + 1) = natSum f (n + 1) + f (n + 1) from rfl, natSum_succ_left f n]
    simp only [natSum]; omega

theorem natSum_rev (f : Nat → Nat) : ∀ n, natSum (fun i => f (n - 1 - i)) n = natSum f n
  | 0 => rfl
  | n + 1 => by
    rw [natSum_succ_left]
    have := natSum_rev f n
    rw [natSum_congr (g := fun i => f (n - 1 - i)) (fun i _ => by congr 1; omega), this]
    simp only [natSum]; rw [show n + 1 - 1 - 0 = n by omega]; omega

theorem nsum_nat (f : Int → Nat) (a : Int) : ∀ n, nsum f a n = natSum (fun i => f (a + i)) n
  | 0 => rfl
  | n + 1 => by simp only [nsum, natSum]; rw [nsum_nat f a n]

/-! ### travel-block weight of a word -/

def tw (w : Nat → Int) (t : Nat) : Nat :=
  natSum (fun i => (w i).natAbs) t + natSum (fun i => if i = 0 then 0 else max (w (i - 1)).natAbs (w i).natAbs) t

theorem travelW_tw (g : Elt) : g.travelW = tw (fun i => g.d (g.km + i)) g.t := by
  simp only [Elt.travelW, tw]
  rw [nsum_nat, nsum_nat]
  congr 1
  by_cases ht : g.t = 0
  · rw [ht]; rfl
  · rw [show g.t = (g.t - 1) + 1 by omega, natSum_succ_left]
    simp only [if_true, Nat.zero_add, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    apply natSum_congr; intro i _
    rw [show g.km + 1 + (i : Int) - 1 = g.km + ((i : Nat) : Int) by omega,
      show g.km + 1 + (i : Int) = g.km + ((i + 1 : Nat) : Int) by omega]

theorem tw_rev (w : Nat → Int) (t : Nat) : tw (fun i => w (t - 1 - i)) t = tw w t := by
  simp only [tw]
  rw [natSum_rev (fun i => (w i).natAbs)]
  congr 1
  by_cases ht : t = 0
  · subst ht; rfl
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  rw [natSum_succ_left]
  have hr := natSum_rev (fun i => if i = 0 then 0 else max (w (i - 1)).natAbs (w i).natAbs) (n + 1)
  rw [← hr, show natSum (fun i => (fun i => if i = 0 then 0 else max (w (i - 1)).natAbs (w i).natAbs) (n + 1 - 1 - i)) (n + 1)
      = natSum (fun i => (fun i => if i = 0 then 0 else max (w (i - 1)).natAbs (w i).natAbs) (n + 1 - 1 - i)) n
        + (if n + 1 - 1 - n = 0 then 0 else max (w (n + 1 - 1 - n - 1)).natAbs (w (n + 1 - 1 - n)).natAbs) from rfl]
  simp only [if_true, Nat.zero_add, Nat.add_one_ne_zero, if_false]
  rw [if_pos (by omega), Nat.add_zero]
  apply natSum_congr; intro i hi
  rw [if_neg (by omega)]
  rw [show n + 1 - 1 - (i + 1 - 1) = n - i by omega, show n + 1 - 1 - (i + 1) = n - i - 1 by omega,
    show n + 1 - 1 - i - 1 = n - i - 1 by omega, show n + 1 - 1 - i = n - i by omega, Nat.max_comm]

/-! ### a word as (path, last deposit) -/

def listOf (w : Nat → Int) : Nat → List Int
  | 0 => []
  | n + 1 => w 0 :: listOf (fun i => w (i + 1)) n

theorem mem_listOf : ∀ (n : Nat) (w : Nat → Int) (d : Int), d ∈ listOf w n → ∃ i, i < n ∧ d = w i
  | 0, _, d, h => absurd h (List.not_mem_nil)
  | n + 1, w, d, h => by
    simp only [listOf] at h
    rcases List.mem_cons.1 h with e | e
    · exact ⟨0, by omega, e⟩
    · obtain ⟨i, hi, e'⟩ := mem_listOf n _ d e; exact ⟨i + 1, by omega, e'⟩

theorem listOf_length : ∀ (n : Nat) (w : Nat → Int), (listOf w n).length = n
  | 0, _ => rfl
  | n + 1, w => by simp [listOf, listOf_length n]

theorem tw_cons (w : Nat → Int) (n : Nat) :
    tw w (n + 2) = (w 0).natAbs + max (w 0).natAbs (w 1).natAbs + tw (fun i => w (i + 1)) (n + 1) := by
  simp only [tw]
  rw [natSum_succ_left (fun i => (w i).natAbs), natSum_succ_left (fun i => if i = 0 then 0 else _),
    natSum_succ_left (fun i => if i = 0 then 0 else _)]
  rw [natSum_succ_left (fun i => if i + 1 = 0 then 0 else _)]
  simp only [if_true, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, Nat.zero_add, Nat.sub_self]
  omega

theorem nextMag_listOf (w : Nat → Int) (n : Nat) : nextMag (listOf w n) (mag (w n)) = mag (w 0) := by
  cases n <;> rfl

/-- lem:travel: pathW + (2 + 2t) = (travel edges + interior sites) + 1 -/
theorem pathW_listOf : ∀ (n : Nat) (w : Nat → Int), (∀ i, i ≤ n → w i % 2 = 1) →
    pathW (listOf w n) (mag (w n)) + (2 + 2 * mag (w n)) = tw w (n + 1) + 1
  | 0, w, h => by have := h 0 (Nat.le_refl _); simp [listOf, pathW, tw, natSum, mag]; omega
  | n + 1, w, h => by
    have ih := pathW_listOf n (fun i => w (i + 1)) (fun i hi => h (i + 1) (by omega))
    rw [tw_cons]
    simp only [listOf, pathW]
    have hn := nextMag_listOf (fun i => w (i + 1)) n
    simp only at hn ih
    rw [hn]
    have h0 := h 0 (by omega); have h1 := h 1 (by omega)
    simp only [Nat.zero_add] at ih ⊢
    simp only [tA, mag] at ih ⊢
    omega

theorem path_listOf : ∀ (n : Nat) (w : Nat → Int), (∀ i, i ≤ n → w i % 2 = 1) →
    PathP (mag (w 0)) (mag (w n)) (listOf w n)
  | 0, _, _ => ⟨fun d h => absurd h (List.not_mem_nil), fun _ => rfl, fun d r h => by simp [listOf] at h⟩
  | n + 1, w, h => by
    refine ⟨fun d hd => ?_, fun e => by simp [listOf] at e, fun d r e => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := mem_listOf _ _ d hd; exact h i (by omega)
    · simp only [listOf] at e; simp at e; rw [← e.1]

theorem firstDep_listOf {β : Type} (w : Nat → Int) (n : Nat) (f : β) :
    firstDep (listOf w n, (w n, f)) = w 0 := by
  cases n <;> rfl

/-! ### the chains of an element as lists -/

def toL_congr {c c' : Nat → Int} (h : ∀ i, 1 ≤ i → c i = c' i) : ∀ N, toL c N = toL c' N
  | 0 => rfl
  | N + 1 => by
    simp only [toL]
    rw [h 1 (by omega), toL_congr (c := shiftC c 1) (c' := shiftC c' 1) (fun i hi => by
      simp only [shiftC]; exact h (i + 1) (by omega)) N]

theorem chain_facts (c : Nat → Int) (N : Nat) (hc : IsChainLen c N) (he : ∀ i, 1 ≤ i → c i % 2 = 0) :
    Valid (toL c N) ∧ (toL c N).length = N ∧ wl (toL c N) = omegaL c N ∧ gl (toL c N) = gammaC c N ∧
    (toL c N).headD 0 = c 1 ∧ (toL c N ≠ [] ↔ 0 < N) ∧ ∀ i, 1 ≤ i → ofL (toL c N) i = c i := by
  let c' : Nat → Int := fun i => if i = 0 then 0 else c i
  have hcc : ∀ i, 1 ≤ i → c' i = c i := fun i hi => by simp only [c']; rw [if_neg (by omega)]
  have hc' : IsChainLen c' N := chainLen_congr (fun i hi => (hcc i hi).symm) hc
  have ts := toL_spec N c' hc' (fun i => by simp only [c']; split; rfl; exact he i (by omega))
  have eq : toL c N = toL c' N := toL_congr (fun i hi => (hcc i hi).symm) N
  rw [eq]
  have lb := list_bridge _ ts.1
  rw [toL_length] at lb
  have oc := omegaL_congr N (fun i hi => (ts.2 i hi).trans (hcc i hi))
  refine ⟨ts.1, toL_length _ _, lb.2.1.symm.trans oc.1, lb.2.2.symm.trans oc.2, ?_, ?_,
    fun i hi => (ts.2 i hi).trans (hcc i hi)⟩
  · cases N with
    | zero => simp [toL]; exact (hc.1 1 (by omega)).symm
    | succ N => simp [toL, c']
  · cases N with
    | zero => simp [toL]
    | succ N => simp [toL]

end M3
