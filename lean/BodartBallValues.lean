/-
BodartBallValues.lean  --  Mathlib-free (Lean core v4.13.0).  Imports BodartBall.

lamplighter_q35.tex, Remark `rem:sign`, last sentence: "Exact enumeration confirms the sign
for r = 0: β_{G_∅,S'}(4) = 66 and β_{G_{±1},S'}(4) = 68."

Checked here by kernel evaluation (`decide`, no native_decide) of the explicit counts
β_L(4) = 44, r_∅(4) = 22, r_{±1}(4) = 20 over the 4608-element `box 4`, combined with
Corollary cor:ball (`BodartBall.cor_ball`).  Build time about 1.5 minutes, ~1.3 GB.
-/
import BodartBall

namespace BodartBallValues
open BodartQ35 BodartBox BodartBall

def Iempty : Int → Bool := fun _ => false
def Ipm1 : Int → Bool := fun d => d == 1 || d == -1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ballL_four : ballL 4 = 44 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_empty_four : r Iempty 4 = 22 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_pm1_four : r Ipm1 4 = 20 := by decide

/-- β_{G_∅,S'}(4) = 66 and β_{G_{±1},S'}(4) = 68 -/
theorem ball_values : ballG Iempty 4 = 66 ∧ ballG Ipm1 4 = 68 := by
  have h1 := cor_ball Iempty 4
  have h2 := cor_ball Ipm1 4
  rw [ballL_four, r_empty_four] at h1
  rw [ballL_four, r_pm1_four] at h2
  omega

end BodartBallValues
