import TriangleFlowMetric

/-
Graph-theoretic half (a) of the lower bound of paper 4, Theorem "Metric":
the hypothesis `hst` of `TriangleFlow.lower_bound` is discharged.

Model.  A graph is given by a type `E` of undirected edges with endpoint maps
`src tgt : E → V`.  A step is a pair `(e, true)` (traverse `e` from `src` to
`tgt`) or `(e, false)` (from `tgt` to `src`).  A walk is a list of steps with
consecutive endpoints matching.  The traversal record of an edge `e` along a
walk `w` is (number of forward steps on `e`, number of backward steps on `e`),
exactly the `TriangleFlow.Edge` of `TriangleFlowMetric`.

`st` is any natural number that is a lower bound for the size of every
admissible connector set `M` (edges outside the support of the flow such that
support + M + base vertex is connected); the least cardinality, as in the
paper, is the largest such number.  The conclusion is the lower bound
`||phi||_1 + 2 st <= length of the walk`, with no connectivity hypothesis.
Neither closedness of the walk nor finiteness of the graph is used.

No Mathlib; imports only `TriangleFlowMetric` (core Lean).
-/

namespace TriangleConnectors
open TriangleFlow

section Graph
variable {V E : Type}

/-- Start vertex of a step. -/
def stepFrom (src tgt : E → V) (s : E × Bool) : V := if s.2 then src s.1 else tgt s.1
/-- End vertex of a step. -/
def stepTo (src tgt : E → V) (s : E × Bool) : V := if s.2 then tgt s.1 else src s.1

/-- `IsWalk a b w`: the steps of `w` lead from `a` to `b`. -/
def IsWalk (src tgt : E → V) : V → V → List (E × Bool) → Prop
  | a, b, [] => a = b
  | a, b, s :: w => stepFrom src tgt s = a ∧ IsWalk src tgt (stepTo src tgt s) b w

/-- Vertices reachable from `base` using only edges satisfying `S`. -/
inductive Reach (src tgt : E → V) (S : E → Prop) (base : V) : V → Prop
  | refl : Reach src tgt S base base
  | fwd {e : E} {v : V} : S e → Reach src tgt S base v → src e = v →
      Reach src tgt S base (tgt e)
  | bwd {e : E} {v : V} : S e → Reach src tgt S base v → tgt e = v →
      Reach src tgt S base (src e)

/-- Admissible connector set for the support predicate `P`: `M` has no repeats,
lies outside the support, and the subgraph `P ∪ M` (all edges, with endpoints)
is connected to the base vertex. -/
def Valid (src tgt : E → V) (base : V) (P : E → Prop) (M : List E) : Prop :=
  M.Nodup ∧ (∀ e ∈ M, ¬ P e) ∧
    ∀ e, (P e ∨ e ∈ M) →
      Reach src tgt (fun e => P e ∨ e ∈ M) base (src e) ∧
      Reach src tgt (fun e => P e ∨ e ∈ M) base (tgt e)

/-- A walk starting at a reachable vertex, using only edges of `S`, stays in the
reachable set and so do the endpoints of all its edges. -/
theorem walk_reach (src tgt : E → V) (S : E → Prop) (base : V) :
    ∀ (w : List (E × Bool)) (a b : V), IsWalk src tgt a b w →
      (∀ s ∈ w, S s.1) → Reach src tgt S base a →
      Reach src tgt S base b ∧
      ∀ s ∈ w, Reach src tgt S base (src s.1) ∧ Reach src tgt S base (tgt s.1) := by
  intro w
  induction w with
  | nil =>
    intro a b h _ ha
    simp only [IsWalk] at h
    subst h
    exact ⟨ha, by simp⟩
  | cons s w ih =>
    intro a b h hS ha
    obtain ⟨h1, h2⟩ := h
    have hs : S s.1 := hS s (List.mem_cons_self _ _)
    have hS' : ∀ s' ∈ w, S s'.1 := fun s' hs' => hS s' (List.mem_cons_of_mem _ hs')
    obtain ⟨e, t⟩ := s
    have key : Reach src tgt S base (src e) ∧ Reach src tgt S base (tgt e) ∧
        Reach src tgt S base (stepTo src tgt (e, t)) := by
      cases t with
      | true =>
        have h1' : src e = a := by simpa [stepFrom] using h1
        simp only [stepTo]
        have h3 : Reach src tgt S base (tgt e) := Reach.fwd hs ha h1'
        exact ⟨h1' ▸ ha, h3, h3⟩
      | false =>
        have h1' : tgt e = a := by simpa [stepFrom] using h1
        simp only [stepTo]
        have h3 : Reach src tgt S base (src e) := Reach.bwd hs ha h1'
        exact ⟨h3, h1' ▸ ha, h3⟩
    obtain ⟨hb, hall⟩ := ih _ b h2 hS' key.2.2
    refine ⟨hb, ?_⟩
    intro s' hs'
    rcases List.mem_cons.mp hs' with rfl | hm
    · exact ⟨key.1, key.2.1⟩
    · exact hall s' hm

end Graph

section Counting
variable {E : Type} [DecidableEq E]

/-- Number of occurrences of the step `x` in a walk. -/
def cnt (x : E × Bool) : List (E × Bool) → Nat
  | [] => 0
  | s :: w => (if s = x then 1 else 0) + cnt x w

/-- Traversal record of edge `e` along walk `w`. -/
def recOf (w : List (E × Bool)) (e : E) : Edge := (cnt (e, true) w, cnt (e, false) w)

/-- Net flow of the walk on `e`. -/
def flow (w : List (E × Bool)) (e : E) : Int := netFlow (recOf w e)

theorem cnt_pos (x : E × Bool) : ∀ w : List (E × Bool), 0 < cnt x w ↔ x ∈ w
  | [] => by simp [cnt]
  | s :: w => by
    have ih := cnt_pos x w
    by_cases h : s = x
    · subst h; simp [cnt] <;> omega
    · have h' : ¬ x = s := fun e => h e.symm
      simp [cnt, h, h', ih]

theorem trav_pos (w : List (E × Bool)) (e : E) :
    0 < traversals (recOf w e) ↔ ∃ s ∈ w, s.1 = e := by
  constructor
  · intro h
    have h' : 0 < cnt (e, true) w + cnt (e, false) w := h
    have : 0 < cnt (e, true) w ∨ 0 < cnt (e, false) w := by omega
    rcases this with h | h
    · exact ⟨_, (cnt_pos _ w).1 h, rfl⟩
    · exact ⟨_, (cnt_pos _ w).1 h, rfl⟩
  · rintro ⟨⟨e', t⟩, hm, rfl⟩
    have := (cnt_pos _ w).2 hm
    cases t
    · show 0 < cnt (e', true) w + cnt (e', false) w
      omega
    · show 0 < cnt (e', true) w + cnt (e', false) w
      omega

theorem trav_cons (s : E × Bool) (w : List (E × Bool)) (e : E) :
    traversals (recOf (s :: w) e) = traversals (recOf w e) + (if s.1 = e then 1 else 0) := by
  obtain ⟨e0, t⟩ := s
  by_cases h : e0 = e
  · subst h
    cases t <;> simp [recOf, traversals, cnt] <;> omega
  · cases t <;> simp [recOf, traversals, cnt, h]

/-- Sum of traversals over a list of edges. -/
def tot (Es : List E) (w : List (E × Bool)) : Nat :=
  lsum (Es.map (fun e => traversals (recOf w e)))

theorem tot_cons (Es : List E) (hnd : Es.Nodup) (s : E × Bool) (w : List (E × Bool)) :
    tot Es (s :: w) = tot Es w + (if s.1 ∈ Es then 1 else 0) := by
  induction Es with
  | nil => simp [tot, lsum]
  | cons e Es ih =>
    have hne : e ∉ Es := (List.nodup_cons.mp hnd).1
    have hnd' : Es.Nodup := (List.nodup_cons.mp hnd).2
    have ih' := ih hnd'
    simp only [tot, List.map_cons, lsum] at ih' ⊢
    rw [trav_cons, ih']
    by_cases h : s.1 = e
    · have hn : s.1 ∉ Es := h ▸ hne
      rw [if_pos h, if_neg hn, if_pos (List.mem_cons.2 (Or.inl h))]
      omega
    · by_cases h2 : s.1 ∈ Es
      · rw [if_neg h, if_pos h2, if_pos (List.mem_cons.2 (Or.inr h2))]
        omega
      · have h3 : s.1 ∉ e :: Es := by
          intro hm
          rcases List.mem_cons.1 hm with h4 | h4
          · exact h h4
          · exact h2 h4
        rw [if_neg h, if_neg h2, if_neg h3]
        omega

theorem tot_eq_length (Es : List E) (hnd : Es.Nodup) :
    ∀ w : List (E × Bool), (∀ s ∈ w, s.1 ∈ Es) → tot Es w = w.length
  | [], _ => by simp [tot, recOf, cnt, traversals, lsum]; induction Es <;> simp_all [lsum]
  | s :: w, h => by
    rw [tot_cons Es hnd, tot_eq_length Es hnd w (fun s' hs' => h s' (List.mem_cons_of_mem _ hs'))]
    have := h s (List.mem_cons_self _ _)
    simp [this]

theorem connectors_eq (w : List (E × Bool)) :
    ∀ Es : List E, connectors (Es.map (recOf w)) =
      (Es.filter (fun e => isConnector (recOf w e))).length
  | [] => by simp [connectors]
  | e :: Es => by
    have ih := connectors_eq w Es
    by_cases h : isConnector (recOf w e) = true
    · simp [connectors, ih, h]; omega
    · simp [connectors, ih, h]

/-- **Connector lemma** (half (a) of the lower bound).  The connectors of a walk
from `base` -- traversed edges carrying zero net flow -- form an admissible set:
together with the support of the flow they connect all traversed edges to the
base vertex.  Hence every lower bound `st` for admissible sets is at most the
number of connectors. -/
theorem connectors_cover {V : Type} (src tgt : E → V) (base b : V)
    (w : List (E × Bool)) (hw : IsWalk src tgt base b w)
    (Es : List E) (hnd : Es.Nodup) (hcov : ∀ s ∈ w, s.1 ∈ Es) :
    Valid src tgt base (fun e => flow w e ≠ 0)
      (Es.filter (fun e => isConnector (recOf w e))) := by
  have hiff : ∀ e, (flow w e ≠ 0 ∨ e ∈ Es.filter (fun e => isConnector (recOf w e))) ↔
      ∃ s ∈ w, s.1 = e := by
    intro e
    rw [← trav_pos]
    constructor
    · rintro (h | h)
      · have h' : (cnt (e, true) w : Int) - (cnt (e, false) w : Int) ≠ 0 := h
        show 0 < cnt (e, true) w + cnt (e, false) w
        omega
      · have h2 := (List.mem_filter.mp h).2
        have := connector_two_le _ h2
        omega
    · intro hpos
      obtain ⟨s, hs, rfl⟩ := (trav_pos w e).1 hpos
      by_cases h0 : flow w s.1 = 0
      · right
        apply List.mem_filter.mpr
        refine ⟨hcov s hs, ?_⟩
        simp only [isConnector, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨h0, hpos⟩
      · left; exact h0
  refine ⟨hnd.filter _, ?_, ?_⟩
  · intro e he hP
    have h2 := (List.mem_filter.mp he).2
    have := connector_flowNorm _ h2
    have h3 : (netFlow (recOf w e)).natAbs = 0 := this
    have h4 : flow w e = 0 := by
      show netFlow (recOf w e) = 0
      omega
    exact hP h4
  · intro e he
    have hS : ∀ s ∈ w, (fun e => flow w e ≠ 0 ∨ e ∈ Es.filter (fun e => isConnector (recOf w e))) s.1 :=
      fun s hs => (hiff s.1).2 ⟨s, hs, rfl⟩
    obtain ⟨_, hall⟩ := walk_reach src tgt (fun e => flow w e ≠ 0 ∨ e ∈ Es.filter (fun e => isConnector (recOf w e))) base w base b hw hS Reach.refl
    obtain ⟨s, hs, rfl⟩ := (hiff e).1 he
    exact hall s hs

/-- **Unconditional lower bound.**  For every walk `w` from the base vertex, every
nonnegative `st` bounding all admissible connector sets from below satisfies
`||phi||_1 + 2 st <= length w`; here `Es` is any repetition-free list of edges
containing every edge `w` uses. -/
theorem lower_bound_uncond {V : Type} (src tgt : E → V) (base b : V)
    (w : List (E × Bool)) (hw : IsWalk src tgt base b w)
    (Es : List E) (hnd : Es.Nodup) (hcov : ∀ s ∈ w, s.1 ∈ Es)
    (st : Nat)
    (hst : ∀ M : List E, Valid src tgt base (fun e => flow w e ≠ 0) M → st ≤ M.length) :
    l1 (Es.map (recOf w)) + 2 * st ≤ w.length := by
  have h1 := hst _ (connectors_cover src tgt base b w hw Es hnd hcov)
  rw [← connectors_eq] at h1
  have h2 := lower_bound (Es.map (recOf w)) st h1
  have h3 : steps (Es.map (recOf w)) = w.length := by
    rw [← tot_eq_length Es hnd w hcov]
    simp [steps, tot, List.map_map, Function.comp_def]
  omega

end Counting
end TriangleConnectors

#print axioms TriangleConnectors.walk_reach
#print axioms TriangleConnectors.trav_pos
#print axioms TriangleConnectors.tot_eq_length
#print axioms TriangleConnectors.connectors_eq
#print axioms TriangleConnectors.connectors_cover
#print axioms TriangleConnectors.lower_bound_uncond
