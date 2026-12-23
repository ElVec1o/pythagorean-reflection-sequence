import HTLL19
import HTTM3

/-!
# HTTM4: the word problem of `F ≀ ℤ` on a ONE-TAPE Post-Turing machine in quadratic time

The machine of HTLL17 (`wpTM F`, 2n+5 TM2 blocks) is translated by Mathlib's `TM2to1.tr` and `TM1to0.tr`
into `wpTM0 F : TM0.Machine _ _` (each step: ONE move or ONE write of the single head).
`wordProblem_oneTape_quadratic`: on the input tape `TM0.init (TM2to1.trInit MK.inp w)` the machine halts
after exactly `m <= 3 (2n+5)(42 n + 106)` steps, with `wordTrivial w` in the output track under the head.
-/

namespace LL

open Turing HTM

instance : Inhabited ML := ⟨ML.main⟩

instance mΓfintype (F : Type) [Fintype F] : ∀ k : MK, Fintype (MΓ F k)
  | .inp => inferInstanceAs (Fintype (Bool × F))
  | .left => inferInstanceAs (Fintype (Bool × F))
  | .right => inferInstanceAs (Fintype (Bool × F))
  | .out => inferInstanceAs (Fintype Bool)

section

variable {F : Type} [Group F] [DecidableEq F] [Fintype F]

/-- the one-tape machine. -/
noncomputable abbrev wpTM0 (F : Type) [Group F] [DecidableEq F] [Fintype F] :=
  TM1to0.tr (TM2to1.tr (mProg F))

lemma default_MS : (default : MS F) = mInit F := rfl

lemma acts_mProg (l : ML) : acts (mProg F l) ≤ 3 := by
  cases l <;> simp [mProg, acts]

lemma cost_mProg (l : ML) (H : ℕ) : cost (mProg F l) H ≤ 6 * H + 15 := by
  cases l <;> simp [mProg, cost] <;> omega

lemma init_eq (w : List (Bool × F)) :
    (TM2.init MK.inp w : TM2.Cfg (MΓ F) ML (MS F)) = mkCfg F (some ML.main) (mInit F) w [] [] [] := by
  unfold TM2.init mkCfg
  congr 1
  funext k
  cases k <;> simp [mkStk, Function.update]

theorem wpTM0_supports :
    TM0.Supports (wpTM0 F)
      ↑(TM1to0.trStmts (TM2to1.tr (mProg F)) (TM2to1.trSupp (mProg F) Finset.univ)) := by
  refine TM1to0.tr_supports _ (TM2to1.tr_supports _ ?_)
  refine ⟨Finset.mem_univ _, fun q _ => ?_⟩
  cases q <;> simp [mProg, TM2.SupportsStmt]

/-- the tape alphabet of `wpTM0 F` is finite. -/
noncomputable example : Fintype (TM2to1.Γ' MK (MΓ F)) := inferInstance

/-- ONE-TAPE, quadratic time, elementary steps. -/
theorem wordProblem_oneTape_quadratic (w : List (Bool × F)) :
    ∃ (m : ℕ) (c : TM0.Cfg (TM2to1.Γ' MK (MΓ F)) (TM1to0.Λ' (TM2to1.tr (mProg F)))),
      StepsTo (TM0.step (wpTM0 F)) m (TM0.init (TM2to1.trInit MK.inp w)) c ∧
      TM0.step (wpTM0 F) c = none ∧
      c.Tape.head.2 MK.out = some (wordTrivial w) ∧
      m ≤ 3 * ((2 * w.length + 5) * (42 * w.length + 106)) := by
  have hr := run_exact w
  have hlen := runWP_len w ([], [(true, 1)])
  rw [wp_eq_wordTrivial] at hr
  generalize hk : (runWP w ([], [(true, 1)])).1.length + 1 +
      ((runWP w ([], [(true, 1)])).2.length + 1 + (1 + (w.length + 1))) = k at hr
  have hkle : k ≤ 2 * w.length + 5 := by
    have hlen' : (runWP w ([], [(true, 1)])).1.length + (runWP w ([], [(true, 1)])).2.length
        ≤ 1 + w.length := by simpa using hlen
    omega
  have hsteps : StepsTo (TM2.step (mProg F)) k (TM2.init MK.inp w)
      (mkCfg F none (mInit F) [] [] [] [wordTrivial w]) := by
    rw [init_eq]; exact hr
  have hinit : TM2to1.TrCfg (TM2.init MK.inp w : TM2.Cfg (MΓ F) ML (MS F))
      (TM1.init (TM2to1.trInit MK.inp w)) := TM2to1.trCfg_init _ _
  have hH : ∀ j, ((TM2.init MK.inp w : TM2.Cfg (MΓ F) ML (MS F)).stk j).length ≤ w.length := by
    intro j; rw [init_eq]; cases j <;> simp [mkCfg, mkStk]
  have hmono : Monotone (fun H : ℕ => 6 * H + 15) := fun a b h => by dsimp only; omega
  obtain ⟨b₂, m, hb, hm, hst⟩ := tm2_to_tm0_steps (mProg F) (fun H : ℕ => 6 * H + 15) hmono
    (fun l H => cost_mProg l H) (fun l => acts_mProg l) k hinit hH hsteps
  obtain ⟨L, hL⟩ := hb
  refine ⟨m, TM1to0.trCfg (TM2to1.tr (mProg F)) ⟨none.map TM2to1.Λ'.normal, mInit F,
    Tape.mk' ∅ (TM2to1.addBottom L)⟩, hst, rfl, ?_, ?_⟩
  · have h1 := congrArg ListBlank.head (hL MK.out)
    simp only [ListBlank.head_map, ListBlank.head_mk] at h1
    show (Tape.mk' ∅ (TM2to1.addBottom L)).head.2 MK.out = _
    rw [Tape.mk'_head, TM2to1.addBottom, ListBlank.head_cons]
    exact h1
  · calc m ≤ 3 * (k * (1 + (6 * (w.length + k * 3) + 15))) := hm
      _ ≤ 3 * ((2 * w.length + 5) * (42 * w.length + 106)) := by
        apply Nat.mul_le_mul_left
        apply Nat.mul_le_mul hkle
        omega

theorem wordProblem_oneTape_correct (w : List (Bool × F)) :
    ∃ (m : ℕ) (c : TM0.Cfg (TM2to1.Γ' MK (MΓ F)) (TM1to0.Λ' (TM2to1.tr (mProg F)))),
      StepsTo (TM0.step (wpTM0 F)) m (TM0.init (TM2to1.trInit MK.inp w)) c ∧
      TM0.step (wpTM0 F) c = none ∧
      (c.Tape.head.2 MK.out = some true ↔ (w.map gen).prod = 1) ∧
      m ≤ 3 * ((2 * w.length + 5) * (42 * w.length + 106)) := by
  obtain ⟨m, c, h1, h2, h3, h4⟩ := wordProblem_oneTape_quadratic w
  refine ⟨m, c, h1, h2, ?_, h4⟩
  rw [h3]
  simp [wordTrivial]

end

end LL

#print axioms LL.wordProblem_oneTape_quadratic
#print axioms LL.wordProblem_oneTape_correct
#print axioms LL.wpTM0_supports
#print axioms HTM.tm2_to_tm0_steps
